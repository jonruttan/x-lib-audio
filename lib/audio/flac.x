; flac.x -- Flac: FLAC files read in pure x-lang.
;
; A FLAC stream (RFC 9639) is "fLaC", metadata blocks, then frames.  Each
; metadata block has a byte, its top bit set on the last block and its low
; seven bits the type, and a 24-bit big-endian length.  The first block is
; STREAMINFO: the least and most samples a block, the least and most bytes
; a frame, the rate (20 bits), the channels less one (3), the bits a sample
; less one (5), the samples a channel (36, 0 when not known) and an MD5 of
; the decoded samples.
;
; A frame is a header (a sync code, the block's size, rate, channel
; assignment and sample size, its number, a CRC-8), a subframe a channel,
; padding to a byte and a CRC-16.  A subframe is a constant, verbatim
; samples, a fixed predictor of order 0 to 4, or a linear predictor of
; order 1 to 32 with its own coefficients; a predictor's residual is Rice
; coded in partitions, each with its own parameter or an escape to plain
; bits.  A subframe may say how many low bits every sample lacks.  Two
; channels may be coded left and side, side and right, or mid and side.
;
; The CRCs are not checked; STREAMINFO's MD5 is there to check the
; samples, and (Flac samples) answers what it covers.
;
; Out of (Flac decode) comes what (Wav decode) answers: the sound as one
; channel of signed 16-bit little-endian samples, each frame the mean of
; its channels, rounded down, each sample its top 16 bits (or raised to 16
; bits); FLAC itself names no loop or root, so both are nil.  Anything else
; raises a label 'value naming what was wrong.
;
; The samples are machine words while a frame is decoded, so a sample of
; more than 30 bits, or a predictor's sum, may not fit on a 4-byte word.
(module audio/flac)

(import x/tool/compiled)
(import x/tool/word-form word-form-pure)

(import x/core/doors int& int* int+ int- int->ptr int/ int< int<< int= int>> mem-copy mem-set ptr->int ptr-ref ptr-ref-word ptr-set! ptr-set-word! str->ptr str-byte-len str-byte-sub str-make)

(def %fail (fn (_ what) (Err raise (lit value) (Str8 append "Flac: " what) ())))

(def %u8 (fn (_ p i) (int& (ptr-ref p i 1) 255)))
(def %u16 (fn (_ p i) (int+ (int<< (%u8 p i) 8) (%u8 p (int+ i 1)))))
(def %u24 (fn (_ p i) (int+ (int<< (%u8 p i) 16) (%u16 p (int+ i 1)))))

(def %at (fn (_ p off) (int->ptr (int+ (ptr->int p) off))))
(def %addr (fn (_ s) (ptr->int (str->ptr s))))

(def %span
  (fn (_ s span)
    (match
      ((null? span) (list 0 (str-byte-len s)))
      ((null? (rest span)) (list (first span) (int- (str-byte-len s) (first span))))
      (#t (list (first span) (first (rest span)))))))

; --- The kernels -------------------------------------------------------------
;
; Each is an integer form (x/tool/word-form) over machine words, run pure,
; or compiled once the compiled ones agree with pure x.  Bits are counted
; from the start of the stream at byte address P, most significant first.
; A sample buffer is machine words.

; N - I signed W-bit values from bit BIT into words I to N of OUT; R counts
; the bits left of the value V being read.  Answers the bit after them.
(def %raw-form
  (lit (fn (self p bit out i n w r v)
    (if (< i n)
      (if (< 0 r)
        (self p (+ bit 1) out i n w (- r 1)
              (+ (+ v v) (& (>> (%mem-byte-ref-at p (>> bit 3)) (- 7 (& bit 7))) 1)))
        (do (%mem-set-at! out i (if (< 0 w) (if (< v (<< 1 (- w 1))) v (- v (<< 1 w))) 0))
            (self p bit out (+ i 1) n w w 0)))
      bit))))

; N - I Rice-coded values with parameter K from bit BIT into words I to N of
; OUT: a quotient Q in unary (zeros, then a one), then K bits V, the value
; (Q << K) + V folded back to a signed one.  R is -1 while the unary is
; read, then the bits of V left.  Answers the bit after them.
(def %rice-form
  (lit (fn (self p bit out i n k q r v)
    (if (< i n)
      (if (< r 0)
        (if (= (& (>> (%mem-byte-ref-at p (>> bit 3)) (- 7 (& bit 7))) 1) 0)
          (self p (+ bit 1) out i n k (+ q 1) r v)
          (self p (+ bit 1) out i n k q k 0))
        (if (< 0 r)
          (self p (+ bit 1) out i n k q (- r 1)
                (+ (+ v v) (& (>> (%mem-byte-ref-at p (>> bit 3)) (- 7 (& bit 7))) 1)))
          (do (%mem-set-at! out i
                (if (= (& (+ (<< q k) v) 1) 0)
                  (>> (+ (<< q k) v) 1)
                  (- (- 0 (>> (+ (<< q k) v) 1)) 1)))
              (self p bit out (+ i 1) n k 0 (- 0 1) 0))))
      bit))))

; Samples I to N of S restored from their residuals: each the residual plus
; the sum of the O coefficients C times the samples before it, shifted
; down SH places.  J and ACC carry the sum.
(def %predict-form
  (lit (fn (self s c i n o sh j acc)
    (if (< i n)
      (if (< j o)
        (self s c i n o sh (+ j 1) (+ acc (* (%mem-ref-at c j) (%mem-ref-at s (- (- i 1) j)))))
        (do (%mem-set-at! s i (+ (%mem-ref-at s i) (>> acc sh)))
            (self s c (+ i 1) n o sh 0 0)))
      0))))

; Samples I to N of S raised W places, the low bits a subframe lacked.
(def %raise-form
  (lit (fn (self s i n w)
    (if (< i n)
      (do (%mem-set-at! s i (<< (%mem-ref-at s i) w))
          (self s (+ i 1) n w))
      0))))

; Samples I to N of the two channels A and B turned back into left and
; right: MODE 8 left and side, 9 side and right, 10 mid and side.
(def %stereo-form
  (lit (fn (self a b i n mode)
    (if (< i n)
      (do (match
            ((= mode 8) (%mem-set-at! b i (- (%mem-ref-at a i) (%mem-ref-at b i))))
            ((= mode 9) (%mem-set-at! a i (+ (%mem-ref-at a i) (%mem-ref-at b i))))
            (#t (do (%mem-set-at! a i (>> (+ (+ (<< (%mem-ref-at a i) 1) (& (%mem-ref-at b i) 1)) (%mem-ref-at b i)) 1))
                    (%mem-set-at! b i (- (%mem-ref-at a i) (%mem-ref-at b i))))))
          (self a b (+ i 1) n mode))
      0))))

; Frames F to N of CH channels, channel C's samples at word C x STRIDE of S,
; written to byte address O from frame AT as one channel of signed 16-bit
; little-endian samples: each sample raised UP places and lowered DOWN,
; their sum ACC times RECIP 65536ths, 65536 over CH.
(def %mono-form
  (lit (fn (self o at s stride f n c ch up down acc recip)
    (if (< f n)
      (if (< c ch)
        (self o at s stride f n (+ c 1) ch up down
              (+ acc (>> (<< (%mem-ref-at s (+ (* c stride) f)) up) down)) recip)
        (do (%mem-byte-set-at! o (+ (+ at f) (+ at f)) (*>> acc recip 16))
            (%mem-byte-set-at! o (+ (+ (+ at f) (+ at f)) 1) (>> (*>> acc recip 16) 8))
            (self o at s stride (+ f 1) n 0 ch up down 0 recip)))
      0))))

; Frames F to N of CH channels, as %mono-form reads them, written to byte
; address O from frame AT interleaved, each sample its W low bytes,
; little-endian: the bytes STREAMINFO's MD5 is of.
(def %native-form
  (lit (fn (self o at s stride f n c ch w)
    (if (< f n)
      (if (< c ch)
        (do (%mem-byte-set-at! o (* (+ (* (+ at f) ch) c) w) (%mem-ref-at s (+ (* c stride) f)))
            (if (< 1 w) (%mem-byte-set-at! o (+ (* (+ (* (+ at f) ch) c) w) 1) (>> (%mem-ref-at s (+ (* c stride) f)) 8)) 0)
            (if (< 2 w) (%mem-byte-set-at! o (+ (* (+ (* (+ at f) ch) c) w) 2) (>> (%mem-ref-at s (+ (* c stride) f)) 16)) 0)
            (if (< 3 w) (%mem-byte-set-at! o (+ (* (+ (* (+ at f) ch) c) w) 3) (>> (%mem-ref-at s (+ (* c stride) f)) 24)) 0)
            (self o at s stride f n (+ c 1) ch w))
        (self o at s stride (+ f 1) n 0 ch w))
      0))))

(def %forms (list %raw-form %rice-form %predict-form %raise-form %stereo-form %mono-form %native-form))
(def %pure (List map word-form-pure %forms))
(def %k %pure)

; --- The kernels' trial ------------------------------------------------------

(def %word (fn (_ b i) (ptr-ref-word (str->ptr b) (int* i %word-size))))
(def %words (fn (_ n) (str-make (int+ (int* n %word-size) 1))))
(def %values (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%word b i) acc)))) (int- n 1) ())))
(def %bytes-of (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%u8 (str->ptr b) i) acc)))) (int- n 1) ())))

; Every kernel of K run on bytes made from SEED, and what each wrote.
(def %trial
  (fn (_ k seed)
    (def src (str-make 256))
    ((fn (self i x) (when (int< i 256) (do (ptr-set! (str->ptr src) i (int& (int>> x 7) 255) 1) (self (int+ i 1) (int& (int+ (int* x 1103515245) seed) 2147483647)))))
     0 seed)
    (def p (%addr src))
    (def a (%words 40))
    (def b (%words 40))
    (def c (%words 4))
    (def raw-end ((List ref 0 k) p 3 (%addr a) 0 20 13 13 0))
    (def rice-end ((List ref 1 k) p 5 (%addr b) 0 20 3 0 -1 0))
    ((List ref 0 k) p 700 (%addr a) 20 40 9 9 0)
    ((List ref 1 k) p 900 (%addr b) 20 40 0 0 -1 0)
    (ptr-set-word! (str->ptr c) 0 3)
    (ptr-set-word! (str->ptr c) %word-size -3)
    (ptr-set-word! (str->ptr c) (int* 2 %word-size) 1)
    ((List ref 2 k) (%addr a) (%addr c) 3 20 3 1 0 0)
    ((List ref 3 k) (%addr b) 0 20 2)
    ((List ref 4 k) (%addr a) (%addr b) 0 10 8)
    ((List ref 4 k) (%addr a) (%addr b) 10 20 9)
    ((List ref 4 k) (%addr a) (%addr b) 20 40 10)
    (def m (str-make 81))
    ((List ref 5 k) (%addr m) 0 (%addr a) 20 0 20 0 2 2 4 0 32768)
    (def o (str-make 241))
    ((List ref 6 k) (%addr o) 0 (%addr a) 20 0 20 0 2 3)
    (list raw-end rice-end (%values a 40) (%values b 40) (%bytes-of m 40) (%bytes-of o 120))))

(def %agrees?
  (fn (_ engine) (equal? (%trial %pure 12345) (%trial engine 12345))))

(def %entry ())

; The compiled kernels, built and adopted the first time a long sound is
; read, where the toolchain has a backend and they agree.
(def %jit!
  (fn (_)
    (when (null? %entry)
      (set! %entry
        (Compiled make-on-demand (lit flac) %pure
          (fn (_)
            (import x/tool/word-form-jit)
            ((prim-ref (lit word-form) (lit jit-make)) %forms %agrees?))
          (fn (_ ks) (set! %k ks)))))
    ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %entry)))

; --- The stream --------------------------------------------------------------

; The metadata of the stream at P, LEN bytes: (RATE CHANNELS BITS FRAMES
; MIN-BLOCK MAX-BLOCK INFO FIRST), INFO where STREAMINFO's bytes start and
; FIRST the first frame's.
(def %info
  (fn (_ p len)
    (unless (if (int< 41 len) (if (int= (%u8 p 0) 102) (if (int= (%u8 p 1) 76) (if (int= (%u8 p 2) 97) (int= (%u8 p 3) 67) #f) #f) #f) #f)
      (%fail "not a FLAC stream: no fLaC header"))
    (unless (int= (int& (%u8 p 4) 127) 0) (%fail "no STREAMINFO block first"))
    (def d 8)
    (def start
      ((fn (self i)
         (when (int< len (int+ i 4)) (%fail "the stream ends early"))
         ((fn (_ next)
            (when (int< len next) (%fail "the stream ends early"))
            (if (int= (int& (%u8 p i) 128) 0) (self next) next))
          (int+ (int+ i 4) (%u24 p (int+ i 1)))))
       4))
    (def rate (int+ (int+ (int<< (%u8 p (int+ d 10)) 12) (int<< (%u8 p (int+ d 11)) 4)) (int>> (%u8 p (int+ d 12)) 4)))
    (def channels (int+ (int& (int>> (%u8 p (int+ d 12)) 1) 7) 1))
    (def bits (int+ (int+ (int<< (int& (%u8 p (int+ d 12)) 1) 4) (int>> (%u8 p (int+ d 13)) 4)) 1))
    (def frames (int+ (int<< (int& (%u8 p (int+ d 13)) 15) 32)
                      (int+ (int<< (%u16 p (int+ d 14)) 16) (%u16 p (int+ d 16)))))
    (when (int< bits 4) (%fail "bits a sample below 4"))
    (when (int= rate 0) (%fail "a rate of 0"))
    (list rate channels bits frames (%u16 p d) (%u16 p (int+ d 2)) d start)))

; The bit at B of the stream at P, and the N bits from B as a whole number.
(def %bit (fn (_ p b) (int& (int>> (%u8 p (int>> b 3)) (int- 7 (int& b 7))) 1)))
(def %bits
  (fn (_ p b n)
    ((fn (self k v) (if (int= k n) v (self (int+ k 1) (int+ (int+ v v) (%bit p (int+ b k)))))) 0 0)))

; A cursor: the bit a frame is read from, in a word.
(def %pos (fn (_ cur) (ptr-ref-word (str->ptr cur) 0)))
(def %pos! (fn (_ cur b) (ptr-set-word! (str->ptr cur) 0 b)))
(def %take (fn (_ p cur n) ((fn (_ b) (%pos! cur (int+ b n)) (%bits p b n)) (%pos cur))))

; The fixed predictors' coefficients, order 0 to 4.
(def %fixed
  (lit (() (1) (2 -1) (3 -3 1) (4 -6 4 -1))))

; The residual, read at the cursor, into words O to N at address S.
(def %residual!
  (fn (_ p cur s o n)
    (def method (%take p cur 2))
    (when (int< 1 method) (%fail "a residual coding method other than 0 or 1"))
    (def pbits (if (int= method 0) 4 5))
    (def escape (if (int= method 0) 15 31))
    (def order (%take p cur 4))
    (def each (int>> n order))
    (when (if (int< each o) #t (not (int= (int<< each order) n))) (%fail "a residual partition that does not fit the block"))
    ((fn (self part at)
       (when (int< part (int<< 1 order))
         (def end (int+ at (if (int= part 0) (int- each o) each)))
         (def k (%take p cur pbits))
         (if (int= k escape)
           ((fn (_ w) (%pos! cur ((List ref 0 %k) (ptr->int p) (%pos cur) s at end w w 0)))
            (%take p cur 5))
           (%pos! cur ((List ref 1 %k) (ptr->int p) (%pos cur) s at end k 0 -1 0)))
         (self (int+ part 1) end)))
     0 o)))

; The subframe at the cursor, N samples of WIDTH bits, into the words at
; address S, with C the address of 32 words for its coefficients.
(def %subframe!
  (fn (_ p cur s c n width)
    (when (int= (%take p cur 1) 1) (%fail "a subframe whose first bit is set"))
    (def type (%take p cur 6))
    (def wasted
      (if (int= (%take p cur 1) 0)
        0
        ((fn (self k) (if (int= (%take p cur 1) 1) k (self (int+ k 1)))) 1)))
    (def w (int- width wasted))
    (def raw! (fn (_ at end) (%pos! cur ((List ref 0 %k) (ptr->int p) (%pos cur) s at end w w 0))))
    (def predict!
      (fn (_ coefs o sh)
        ((fn (self l j) (when (pair? l) (do (ptr-set-word! (int->ptr c) (int* j %word-size) (first l)) (self (rest l) (int+ j 1))))) coefs 0)
        ((List ref 2 %k) s c o n o sh 0 0)))
    (match
      ((int= type 0)
        (do (mem-set (int->ptr s) 0 (int* n %word-size))
            (raw! 0 1)
            (predict! (list 1) 1 0)))
      ((int= type 1) (raw! 0 n))
      ((if (int< 7 type) (int< type 13) #f)
        ((fn (_ o)
           (when (int< n o) (%fail "a block shorter than its predictor"))
           (raw! 0 o)
           (%residual! p cur s o n)
           (predict! (List ref o %fixed) o 0))
         (int- type 8)))
      ((int< 31 type)
        ((fn (_ o)
           (when (int< n o) (%fail "a block shorter than its predictor"))
           (raw! 0 o)
           (def precision (int+ (%take p cur 4) 1))
           (when (int= precision 16) (%fail "a coefficient precision of 16"))
           (def sh ((fn (_ v) (if (int< v 16) v (int- v 32))) (%take p cur 5)))
           (when (int< sh 0) (%fail "a negative coefficient shift"))
           (%pos! cur ((List ref 0 %k) (ptr->int p) (%pos cur) c 0 o precision precision 0))
           (%residual! p cur s o n)
           ((List ref 2 %k) s c o n o sh 0 0))
         (int- type 31)))
      (#t (%fail "a reserved subframe type")))
    (unless (int= wasted 0) ((List ref 3 %k) s 0 n wasted))))

; The block size, from its header code K at the cursor.
(def %block-size
  (fn (_ p cur k)
    (match
      ((int= k 0) (%fail "a reserved block size"))
      ((int= k 1) 192)
      ((int< k 6) (int<< 576 (int- k 2)))
      ((int= k 6) (int+ (%take p cur 8) 1))
      ((int= k 7) (int+ (%take p cur 16) 1))
      (#t (int<< 256 (int- k 8))))))

; The bits a sample a frame header's code K names; INFO's when K is 0.
(def %sample-size
  (fn (_ k bits)
    (match
      ((int= k 0) bits) ((int= k 1) 8) ((int= k 2) 12) ((int= k 4) 16)
      ((int= k 5) 20) ((int= k 6) 24) ((int= k 7) 32)
      (#t (%fail "a reserved sample size")))))

; The frame at byte AT of the stream at P, INFO its metadata, into the
; words at address S, a block of STREAMINFO's largest a channel, with C the
; address of the coefficients and CUR the cursor: (N . NEXT), N its frames
; and NEXT the byte after it.
(def %frame!
  (fn (_ p at info s c cur)
    (unless (if (int= (%u8 p at) 255) (int= (int& (%u8 p (int+ at 1)) 254) 248) #f)
      (%fail "a frame with no sync code"))
    (def channels (List ref 1 info))
    (def max (List ref 5 info))
    (def assign (int>> (%u8 p (int+ at 3)) 4))
    (def width (%sample-size (int& (int>> (%u8 p (int+ at 3)) 1) 7) (List ref 2 info)))
    (unless (int= width (List ref 2 info)) (%fail "a frame whose bits a sample are not STREAMINFO's"))
    (def coded (%u8 p (int+ at 4)))
    (def number-bytes
      (if (int< coded 128) 1
        ((fn (self k) (if (int= (int& coded (int>> 128 k)) 0) k (self (int+ k 1)))) 1)))
    (%pos! cur (int<< (int+ (int+ at 4) number-bytes) 3))
    (def n (%block-size p cur (int>> (%u8 p (int+ at 2)) 4)))
    ((fn (_ k) (match ((int= k 12) (%take p cur 8)) ((int= k 13) (%take p cur 16)) ((int= k 14) (%take p cur 16)) ((int= k 15) (%fail "a reserved rate")) (#t 0)))
     (int& (%u8 p (int+ at 2)) 15))
    (%take p cur 8)
    (when (int< max n) (%fail "a block larger than STREAMINFO's largest"))
    (def stereo (if (int< 7 assign) assign 0))
    (when (int< 10 assign) (%fail "a reserved channel assignment"))
    (unless (int= (if (int= stereo 0) (int+ assign 1) 2) channels) (%fail "a frame whose channels are not STREAMINFO's"))
    ((fn (self ch)
       (when (int< ch channels)
         (def side (match ((int= stereo 8) (int= ch 1)) ((int= stereo 9) (int= ch 0)) ((int= stereo 10) (int= ch 1)) (#t #f)))
         (%subframe! p cur (int+ s (int* (int* ch max) %word-size)) c n (if side (int+ width 1) width))
         (self (int+ ch 1))))
     0)
    (unless (int= stereo 0)
      ((List ref 4 %k) s (int+ s (int* max %word-size)) 0 n stereo))
    (pair n (int+ (int>> (int+ (%pos cur) 7) 3) 2))))

; A buffer of BYTES bytes holding the first KEEP bytes of OLD.
(def %grown
  (fn (_ old keep bytes)
    ((fn (_ new) (do (when (int< 0 keep) (mem-copy (str->ptr new) (str->ptr old) keep)) new))
     (str-make (int+ bytes 1)))))

; The stream at P, LEN bytes, decoded: (INFO FRAMES PCM NATIVE), PCM one
; channel of signed 16-bit samples and NATIVE, when NATIVE? is true, every
; channel interleaved at its own width, as (Flac samples) answers.
(def %run
  (fn (_ p len native?)
    (def info (%info p len))
    (def channels (List ref 1 info))
    (def bits (List ref 2 info))
    (def total (List ref 3 info))
    (def max (List ref 5 info))
    (when (int< max 16) (%fail "a largest block below 16 samples"))
    (def width (int>> (int+ bits 7) 3))
    (def s (%words (int* channels max)))
    (def c (%words 32))
    (def cur (str-make 9))
    (def up (if (int< bits 16) (int- 16 bits) 0))
    (def down (if (int< bits 16) 0 (int- bits 16)))
    (def cap (if (int< 0 total) total 65536))
    (when (if (int= total 0) #t (int< 4095 total)) (guard (_ ()) (%jit!)))
    ((fn (self at done mono native cap)
       (if (if (int< 0 total) (not (int< done total)) (int< (int- len 2) at))
         (list info done mono native)
         (do (when (int< (int- len 2) at) (%fail "the stream ends early"))
             ((fn (_ fr)
                (def n (first fr))
                (when (int< len (rest fr)) (%fail "the stream ends early"))
                (def room (if (int< cap (int+ done n)) (if (int< (int+ done n) (int* 2 cap)) (int* 2 cap) (int+ done n)) cap))
                (def m (if (int= room cap) mono (%grown mono (int* 2 done) (int* 2 room))))
                (def o (if native? (if (int= room cap) native (%grown native (int* (int* done channels) width) (int* (int* room channels) width))) ()))
                ((List ref 5 %k) (%addr m) done (%addr s) max 0 n 0 channels up down 0 (int/ 65536 channels))
                (when native? ((List ref 6 %k) (%addr o) done (%addr s) max 0 n 0 channels width))
                (self (rest fr) (int+ done n) m o room))
              (%frame! p at info (%addr s) (%addr c) cur)))))
     (List ref 7 info) 0
     (str-make (int+ (int* 2 cap) 1))
     (if native? (str-make (int+ (int* (int* cap channels) width) 1)) ())
     cap)))

(def-class Flac ()
  (doc "FLAC streams read in pure x-lang (RFC 9639): any channels, 4 to 32 bits a sample, every subframe and residual coding, as one channel of signed 16-bit samples for x/audio/mixer, as (Wav decode) answers."
    (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"664c614380000022001000100000000000000ac440f00000001000000000000000000000000000000000fff86908000f000012340000\")) (Flac format (first r) 0 (List ref 2 r)))" "(44100 1 16 16)")
    (see decode))
  (static
    (method format (self (param s STRING "Bytes holding a FLAC stream")
                         . (param span INTEGER "START, then LENGTH: which bytes of s; default all of s"))
      (doc "The stream's frames a second, channels, bits a sample and frames a channel, from STREAMINFO, without reading the frames; frames is 0 when the stream does not say. Give LENGTH for a stream held in a buffer: s's own length is measured to its first NUL, and a FLAC stream has many. Raises a label 'value when the bytes are not a FLAC stream."
        (returns LIST "(RATE CHANNELS BITS FRAMES)")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"664c614380000022001000100000000000000ac440f00000001000000000000000000000000000000000fff86908000f000012340000\")) (Flac format (first r) 0 (List ref 2 r)))" "(44100 1 16 16)"))
      (def sp (%span s span))
      (def info (%info (%at (str->ptr s) (first sp)) (first (rest sp))))
      (list (List ref 0 info) (List ref 1 info) (List ref 2 info) (List ref 3 info)))
    (method decode (self (param s STRING "Bytes holding a FLAC stream")
                         . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "The sound as one channel: each frame the mean of its channels, rounded down, each sample its top 16 bits, or raised to 16 bits when it has fewer, signed, little-endian, the form (Mixer sample!) takes. FLAC names no loop or root note, so both are nil. Raises a label 'value naming what is wrong with a stream that is not FLAC, ends early, or uses a reserved code."
        (returns LIST "(RATE FRAMES PCM LOOP ROOT): PCM a buffer of FRAMES x 2 bytes; LOOP and ROOT nil")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"664c614380000022001000100000000000000ac440f00000001000000000000000000000000000000000fff86908000f000012340000\")) (def d (Flac decode (first r) 0 (List ref 2 r))) (list (first d) (List ref 1 d) (Bytes hex (list (List ref 2 d) 0 4))))" "(44100 16 \"34123412\")"))
      (def sp (%span s span))
      (def r (%run (%at (str->ptr s) (first sp)) (first (rest sp)) #f))
      (list (List ref 0 (first r)) (List ref 1 r) (List ref 2 r) () ()))
    (method samples (self (param s STRING "Bytes holding a FLAC stream")
                          . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "Every channel's samples as they were coded, interleaved, each signed and little-endian in as many bytes as its bits need: the bytes STREAMINFO's MD5 is of, so (Md5 hex-n PCM (* FRAMES CHANNELS BYTES)) is (Flac md5 s) when the stream decodes as it was made."
        (returns LIST "(FRAMES PCM): PCM a buffer of FRAMES x CHANNELS samples"))
      (def sp (%span s span))
      (def r (%run (%at (str->ptr s) (first sp)) (first (rest sp)) #t))
      (list (List ref 1 r) (List ref 3 r)))
    (method md5 (self (param s STRING "Bytes holding a FLAC stream")
                      . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "STREAMINFO's MD5 of the stream's samples, as 32 lowercase hex characters; all zeros when the encoder did not make one."
        (returns STRING "32 hex characters"))
      (def sp (%span s span))
      (def p (%at (str->ptr s) (first sp)))
      (def info (%info p (first (rest sp))))
      ((fn (self i acc)
         (if (int< i 0) acc
           (self (int- i 1)
                 ((fn (_ b) (Str8 append (%hex-digit (int>> b 4)) (%hex-digit (int& b 15)) acc))
                  (%u8 p (int+ (int+ (List ref 6 info) 18) i))))))
       15 ""))))

(def %hex-digit (fn (_ d) (str-byte-sub "0123456789abcdef" d 1)))

(doc (provide audio/flac Flac)
  (example "(do (import x/codec/bytes) (let ((r (Bytes of-hex \"664c614380000022001000100000000000000ac440f00000001000000000000000000000000000000000fff86908000f000012340000\"))) (Flac format (first r) 0 (List ref 2 r))))" "(44100 1 16 16)")
  "FLAC streams read in pure x-lang: (Flac decode s) answers the sound as one channel of signed 16-bit samples, as (Wav decode) does, (Flac format s) its rate, channels, bits and frames, (Flac samples s) every channel as it was coded, and (Flac md5 s) STREAMINFO's MD5 of those.")
