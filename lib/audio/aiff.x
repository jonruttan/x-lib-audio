; aiff.x -- Aiff: AIFF and AIFF-C files read and written in pure x-lang.
;
; An AIFF file is an IFF file: "FORM", its size, "AIFF" or "AIFC", then
; chunks, each a four-byte id, a 32-bit big-endian size and that many
; bytes, padded to an even length (Apple, Audio Interchange File Format
; 1.3, 1989; AIFF-C, draft of 1991).  The "COMM" chunk gives the channels,
; the frames, the bits a sample and the frames a second as an 80-bit IEEE
; extended number; in AIFF-C it then names the compression.  The "SSND"
; chunk holds, after an offset, the frames, each a sample for every
; channel in turn.  A sample of N bits takes N/8 bytes, rounded up, its
; bits at the top.
;
; The compressions read are NONE and twos, signed big-endian integers;
; sowt, signed little-endian integers; and fl32 and fl64 (either case),
; big-endian IEEE singles and doubles, full scale -1 to 1.
;
; The "INST" chunk names the MIDI note the sound is at and its sustain
; loop by two markers, which the "MARK" chunk places: a marker sits before
; the frame it names, so the loop's end is the frame past its last.
;
; Out comes what (Wav decode) answers: the sound as one channel of signed
; 16-bit little-endian samples, each frame the mean of its channels,
; rounded down; an integer sample its top 16 bits, a floating-point one
; times 32768, held to -32768 to 32767, a NaN 0.  Anything else raises a
; label 'value naming what was wrong.
;
; Written, a sound in that form becomes a file of one channel: an AIFF file
; of 16-bit integers, or an AIFF-C file of singles; its loop and root note
; go in the MARK and INST chunks.
(module audio/aiff)

(import x/tool/compiled)
(import x/tool/word-form word-form-pure)

(import x/core/doors char->int int& int* int+ int- int->ptr int/ int< int<< int= int>> ptr->int ptr-ref ptr-set! str->ptr str-byte-len str-byte-ref str-make)

(def %fail (fn (_ what) (Err raise (lit value) (Str8 append "Aiff: " what) ())))

(def %u8 (fn (_ p i) (int& (ptr-ref p i 1) 255)))
(def %u16 (fn (_ p i) (int+ (int<< (%u8 p i) 8) (%u8 p (int+ i 1)))))
(def %u32 (fn (_ p i) (int+ (int<< (%u16 p i) 16) (%u16 p (int+ i 2)))))
(def %s16 (fn (_ p i) ((fn (_ v) (if (int< v 32768) v (int- v 65536))) (%u16 p i))))

(def %at (fn (_ p off) (int->ptr (int+ (ptr->int p) off))))
(def %addr (fn (_ s) (ptr->int (str->ptr s))))

(def %span
  (fn (_ s span)
    (match
      ((null? span) (list 0 (str-byte-len s)))
      ((null? (rest span)) (list (first span) (int- (str-byte-len s) (first span))))
      (#t (list (first span) (first (rest span)))))))

; The four bytes at I spell ID.
(def %id?
  (fn (_ p i id)
    ((fn (self k)
       (match ((int= k 4) #t)
              ((int= (%u8 p (int+ i k)) (char->int (str-byte-ref id k))) (self (int+ k 1)))
              (#t #f)))
     0)))

; The chunks of the file at P, LEN bytes: ((AT OFFSET SIZE) ...), AT where
; its id is, OFFSET where its bytes start; and whether it is AIFF-C.
(def %chunks
  (fn (_ p len)
    (unless (if (int< 11 len) (if (%id? p 0 "FORM") (if (%id? p 8 "AIFF") #t (%id? p 8 "AIFC")) #f) #f)
      (%fail "not an AIFF file: no FORM AIFF or AIFC header"))
    (pair (%id? p 8 "AIFC")
      ((fn (self i acc)
         (if (int< len (int+ i 8))
           acc
           ((fn (_ size)
              (when (int< len (int+ (int+ i 8) size)) (%fail "the file ends early"))
              (self (int+ (int+ i 8) (int+ size (int& size 1)))
                    (pair (list i (int+ i 8) size) acc)))
            (%u32 p (int+ i 4)))))
       12 ()))))

; The first chunk of CHUNKS, of the file at P, whose id is ID.
(def %chunk
  (fn (_ p chunks id)
    (List find (fn (_ c) (%id? p (first c) id)) (List reverse chunks))))

; The 80-bit extended number at I, a rate, as a whole number: its top 30
; bits of mantissa shifted to the exponent.
(def %rate
  (fn (_ p i)
    (def e (int- (int& (%u16 p i) 32767) 16383))
    (when (int< e 0) (%fail "a rate below one frame a second"))
    (when (int< 29 e) (%fail "a rate of 2^30 frames a second or more"))
    (int>> (int+ (int+ (int<< (%u8 p (int+ i 2)) 22) (int<< (%u8 p (int+ i 3)) 14))
                 (int+ (int<< (%u8 p (int+ i 4)) 6) (int>> (%u8 p (int+ i 5)) 2)))
           (int- 29 e))))

; How the samples are kept, from an AIFF-C compression id at I: 'be or 'le
; integers, or 'float.
(def %compression
  (fn (_ p i)
    (match
      ((%id? p i "NONE") (lit be))
      ((%id? p i "twos") (lit be))
      ((%id? p i "sowt") (lit le))
      ((%id? p i "fl32") (lit float))
      ((%id? p i "FL32") (lit float))
      ((%id? p i "fl64") (lit float))
      ((%id? p i "FL64") (lit float))
      (#t (%fail "a compression other than NONE, twos, sowt, fl32 or fl64")))))

; The format of the file at P, LEN bytes: (RATE CHANNELS BITS FRAMES DATA
; KIND CHUNKS), DATA the offset of its frames, KIND 'be, 'le or 'float.
(def %format
  (fn (_ p len)
    (def cs (%chunks p len))
    (def chunks (rest cs))
    (def comm (%chunk p chunks "COMM"))
    (def ssnd (%chunk p chunks "SSND"))
    (when (null? comm) (%fail "no COMM chunk"))
    (when (null? ssnd) (%fail "no SSND chunk"))
    (def c (List ref 1 comm))
    (when (int< (List ref 2 comm) (if (first cs) 22 18)) (%fail "a COMM chunk too short"))
    (def channels (%u16 p c))
    (def frames (%u32 p (int+ c 2)))
    (def bits (%u16 p (int+ c 6)))
    (def rate (%rate p (int+ c 8)))
    (def kind (if (first cs) (%compression p (int+ c 18)) (lit be)))
    (when (int= channels 0) (%fail "no channels"))
    (if (eq? kind (lit float))
      (unless (if (int= bits 32) #t (int= bits 64)) (%fail "floating-point bits a sample other than 32 or 64"))
      (when (if (int< bits 1) #t (int< 32 bits)) (%fail "bits a sample other than 1 to 32")))
    (def width (int>> (int+ bits 7) 3))
    (def s (List ref 1 ssnd))
    (when (int< (List ref 2 ssnd) 8) (%fail "an SSND chunk too short"))
    (def data (int+ (int+ s 8) (%u32 p s)))
    (when (int< (int+ s (List ref 2 ssnd)) (int+ data (int* frames (int* channels width))))
      (%fail "the file ends early"))
    (list rate channels bits frames data kind chunks)))

; --- Integer frames, as a kernel -------------------------------------------
;
; Frames F to N written to byte address O as one channel of signed 16-bit
; little-endian samples, read from byte address P at byte AT: each frame
; CH samples of W bytes, their top byte at HI and the next at LO, or, LO
; -1, one byte; their sum ACC, from channel C, times RECIP 65536ths, 65536
; over CH, is the frame.  An integer form (x/tool/word-form), run pure, or
; compiled once it agrees.
(def %int-form
  (lit (fn (self o p f n c ch w hi lo acc at recip)
    (if (< f n)
      (if (< c ch)
        (self o p f n (+ c 1) ch w hi lo
              (+ acc (- (+ (<< (%mem-byte-ref-at p (+ at hi)) 8)
                           (if (< lo 0) 0 (%mem-byte-ref-at p (+ at lo))))
                        (<< (& (%mem-byte-ref-at p (+ at hi)) 128) 9)))
              (+ at w) recip)
        (do (%mem-byte-set-at! o (+ f f) (*>> acc recip 16))
            (%mem-byte-set-at! o (+ (+ f f) 1) (>> (*>> acc recip 16) 8))
            (self o p (+ f 1) n 0 ch w hi lo 0 at recip)))
      0))))

(def %int-pure (word-form-pure %int-form))
(def %k-int %int-pure)

; Bytes from SEED, 256 of them.
(def %trial-bytes
  (fn (_ seed)
    (def src (str-make 256))
    ((fn (self i x) (when (int< i 256) (do (ptr-set! (str->ptr src) i (int& (int>> x 7) 255) 1) (self (int+ i 1) (int& (int+ (int* x 1103515245) seed) 2147483647)))))
     0 seed)
    src))

; The frames a kernel writes into OUT, FRAMES of them, as a list of their
; bytes' values.
(def %written
  (fn (_ out frames)
    ((fn (self i acc) (if (int< i (int* 2 frames)) (self (int+ i 1) (pair (int& (ptr-ref (str->ptr out) i 1) 255) acc)) acc)) 0 ())))

; The integer kernel K on trial bytes: CH channels of W bytes, big-endian
; when BE? is 1.
(def %int-trial
  (fn (_ k ch w be)
    (def src (%trial-bytes 12345))
    (def frames (int/ 256 (int* ch w)))
    (def out (str-make (int+ (int* 2 frames) 1)))
    (k (%addr out) (%addr src) 0 frames 0 ch w (if (int= be 1) 0 (int- w 1))
       (match ((int= w 1) -1) ((int= be 1) 1) (#t (int- w 2))) 0 0 (int/ 65536 ch))
    (%written out frames)))

(def %int-agrees?
  (fn (_ engine)
    (List all? (fn (_ t) (equal? (%int-trial %int-pure (first t) (List ref 1 t) (List ref 2 t))
                                 (%int-trial (first engine) (first t) (List ref 1 t) (List ref 2 t))))
               (list (list 2 1 1) (list 2 1 0) (list 1 2 1) (list 1 2 0) (list 3 3 1) (list 2 4 0)))))

(def %int-entry ())

; The compiled integer kernel, built and adopted the first time a long
; sound is read, where the toolchain has a backend and it agrees.
(def %int-jit!
  (fn (_)
    (when (null? %int-entry)
      (set! %int-entry
        (Compiled make-on-demand (lit aiff) (list %int-pure)
          (fn (_)
            (import x/tool/word-form-jit)
            ((prim-ref (lit word-form) (lit jit-make)) (list %int-form) %int-agrees?))
          (fn (_ ks) (set! %k-int (first ks))))))
    ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %int-entry)))

; --- Floating-point frames, as a kernel ------------------------------------
;
; As the integer kernel, for big-endian singles (W 4) or doubles (W 8):
; each sample's bytes are turned around into the scratch bytes at S, then
; read.  C counts the frame's steps: below CH it adds a sample to ACC (the
; first is ACC), at CH ACC becomes the mean times 32768, at CH + 1 that
; rounded down and held to -32768 to 32767, a NaN 0, and at CH + 2 it is
; written.  Made on the first floating-point file, so reading integer PCM
; loads no float stubs.
(def %float-form
  (lit (fn (self o p s f n c ch w acc at)
    (if (< f n)
      (match
        ((< c ch)
          (self o p s f n (+ c 1) ch w
                (if (= w 4)
                  (do (%mem-byte-set-at! s 0 (%mem-byte-ref-at p (+ at 3)))
                      (%mem-byte-set-at! s 1 (%mem-byte-ref-at p (+ at 2)))
                      (%mem-byte-set-at! s 2 (%mem-byte-ref-at p (+ at 1)))
                      (%mem-byte-set-at! s 3 (%mem-byte-ref-at p at))
                      (if (= c 0) (f32-ref s 0) (f+ acc (f32-ref s 0))))
                  (do (%mem-byte-set-at! s 0 (%mem-byte-ref-at p (+ at 7)))
                      (%mem-byte-set-at! s 1 (%mem-byte-ref-at p (+ at 6)))
                      (%mem-byte-set-at! s 2 (%mem-byte-ref-at p (+ at 5)))
                      (%mem-byte-set-at! s 3 (%mem-byte-ref-at p (+ at 4)))
                      (%mem-byte-set-at! s 4 (%mem-byte-ref-at p (+ at 3)))
                      (%mem-byte-set-at! s 5 (%mem-byte-ref-at p (+ at 2)))
                      (%mem-byte-set-at! s 6 (%mem-byte-ref-at p (+ at 1)))
                      (%mem-byte-set-at! s 7 (%mem-byte-ref-at p at))
                      (if (= c 0) (f-ref s 0) (f+ acc (f-ref s 0)))))
                (+ at w)))
        ((= c ch)
          (self o p s f n (+ c 1) ch w (f* acc (f/ (i->f 32768) (i->f ch))) at))
        ((= c (+ ch 1))
          (self o p s f n (+ c 1) ch w
                (match
                  ((f= acc acc)
                    (match
                      ((f< acc (i->f (- 0 32768))) (- 0 32768))
                      ((f< (i->f 32767) acc) 32767)
                      ((f< acc (i->f (f->i acc))) (- (f->i acc) 1))
                      (#t (f->i acc))))
                  (#t 0))
                at))
        (#t
          (do (%mem-byte-set-at! o (+ f f) acc)
              (%mem-byte-set-at! o (+ (+ f f) 1) (>> acc 8))
              (self o p s (+ f 1) n 0 ch w acc at))))
      0))))

(def %float-pure ())
(def %k-float ())

; Bytes from SEED for the float trial: big-endian singles (W 4) or doubles
; (W 8) of either sign, 1/8 to 2 for singles and 1/32768 to 2 for
; doubles, so some frames are held at full scale.
(def %float-trial-bytes
  (fn (_ w seed)
    (def src (%trial-bytes seed))
    ((fn (self i)
       (when (int< i 256)
         (do (ptr-set! (str->ptr src) i
                       (int+ (int& (%u8 (str->ptr src) i) 128) (if (int= w 4) (int+ 62 (int& (%u8 (str->ptr src) (int+ i 1)) 1)) 63))
                       1)
             (self (int+ i w)))))
     0)
    src))

(def %float-trial
  (fn (_ k ch w)
    (def src (%float-trial-bytes w 12345))
    (def frames (int/ 256 (int* ch w)))
    (def out (str-make (int+ (int* 2 frames) 1)))
    (k (%addr out) (%addr src) (%addr (str-make 16)) 0 frames 0 ch w 0 0)
    (%written out frames)))

(def %float-agrees?
  (fn (_ engine)
    (List all? (fn (_ t) (equal? (%float-trial %float-pure (first t) (List ref 1 t)) (%float-trial (first engine) (first t) (List ref 1 t))))
               (list (list 1 4) (list 2 4) (list 3 4) (list 1 8) (list 2 8)))))

(def %float-entry ())

; The float kernel: pure on the first floating-point file, compiled the
; first time a long one is read, where the toolchain has a backend and it
; agrees.
(def %float-ready!
  (fn (_ frames)
    (when (null? %float-pure)
      (set! %float-pure (word-form-pure %float-form))
      (set! %k-float %float-pure))
    (when (int< 4095 frames)
      (guard (_ ())
        (when (null? %float-entry)
          (set! %float-entry
            (Compiled make-on-demand (lit aiff-float) (list %float-pure)
              (fn (_)
                (import x/tool/word-form-jit)
                ((prim-ref (lit word-form) (lit jit-make)) (list %float-form) %float-agrees?))
              (fn (_ ks) (set! %k-float (first ks))))))
        ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %float-entry)))))

; The sound at P, as %format F describes it, as one channel of signed
; 16-bit samples.
(def %mono
  (fn (_ p f)
    (def channels (List ref 1 f))
    (def frames (List ref 3 f))
    (def width (int>> (int+ (List ref 2 f) 7) 3))
    (def kind (List ref 5 f))
    (def out (str-make (int+ (int* frames 2) 1)))
    (def from (int+ (ptr->int p) (List ref 4 f)))
    (if (eq? kind (lit float))
      (do (%float-ready! frames)
          (%k-float (%addr out) from (%addr (str-make 16)) 0 frames 0 channels width 0 0))
      (do (when (int< 4095 frames) (guard (_ ()) (%int-jit!)))
          (%k-int (%addr out) from 0 frames 0 channels width
                  (if (eq? kind (lit be)) 0 (int- width 1))
                  (match ((int= width 1) -1) ((eq? kind (lit be)) 1) (#t (int- width 2)))
                  0 0 (int/ 65536 channels))))
    out))

; The markers of the MARK chunk among CHUNKS of the file at P: ((ID .
; POSITION) ...).
(def %markers
  (fn (_ p chunks)
    (def c (%chunk p chunks "MARK"))
    (if (if (null? c) #t (int< (List ref 2 c) 2))
      ()
      ((fn (self k i end acc)
         (if (if (int< 0 k) (not (int< end (int+ i 7))) #f)
           ((fn (_ name)
              (self (int- k 1) (int+ (int+ i 6) (int+ name (int- 2 (int& name 1))))
                    end (pair (pair (%s16 p i) (%u32 p (int+ i 2))) acc)))
            (%u8 p (int+ i 6)))
           acc))
       (%u16 p (List ref 1 c)) (int+ (List ref 1 c) 2) (int+ (List ref 1 c) (List ref 2 c)) ()))))

; The sustain loop and root of the INST chunk among CHUNKS of the file at
; P, within FRAMES: ((START END) ROOT), each nil when the file names none.
(def %instrument
  (fn (_ p chunks frames)
    (def c (%chunk p chunks "INST"))
    (if (if (null? c) #t (int< (List ref 2 c) 20))
      (list () ())
      ((fn (_ i)
         (def marks (%markers p chunks))
         (def at (fn (_ id) ((fn (_ e) (if (null? e) () (rest e))) (Assoc entry id marks))))
         (def start (at (%s16 p (int+ i 10))))
         (def end (at (%s16 p (int+ i 12))))
         (list (if (if (int= (%s16 p (int+ i 8)) 0) #f (if (null? start) #f (not (null? end))))
                 (if (if (int< start end) (not (int< frames end)) #f) (list start end) ())
                 ())
               ((fn (_ note) (if (int< note 128) note ())) (%u8 p i))))
       (List ref 1 c)))))

; --- Writing ---------------------------------------------------------------
;
; A file is written as the reader reads one: "FORM", the size of what
; follows, then "AIFF" for 16-bit integers or "AIFC" for floating point.
; An AIFF-C file starts with the FVER chunk, whose timestamp, 0xA2805140,
; names the draft of 1991, and its COMM chunk names fl32 with an empty name.  A loop
; goes in a MARK chunk of two markers, 1 at its start and 2 at its end, and
; the INST chunk names them as its forward sustain loop; the INST chunk
; also carries the root note.  The SSND chunk comes last, its offset and
; block size 0.

; N as W bytes, big-endian, at byte AT of P.
(def %put!
  (fn (_ p at n w)
    ((fn (self i v) (when (int< 0 i) (do (ptr-set! p (int+ at (int- i 1)) (int& v 255) 1) (self (int- i 1) (int>> v 8)))))
     w n)))

; The four bytes of ID at byte AT of P.
(def %put-id!
  (fn (_ p at id)
    ((fn (self k) (when (int< k 4) (do (ptr-set! p (int+ at k) (char->int (str-byte-ref id k)) 1) (self (int+ k 1)))))
     0)))

; RATE, 1 to 2^30 - 1, as the 80-bit extended number at byte AT of P: the
; exponent E of its top bit, biased by 16383, then a 64-bit mantissa whose
; top bit is that one.  M is the rate shifted so that bit is bit 30, which
; any word holds; the mantissa's first four bytes are M shifted one more,
; the rest 0.
(def %put-rate!
  (fn (_ p at rate)
    (def e ((fn (self k) (if (int< rate (int<< 1 (int+ k 1))) k (self (int+ k 1)))) 0))
    (def m (int<< rate (int- 30 e)))
    (%put! p at (int+ 16383 e) 2)
    (ptr-set! p (int+ at 2) (int>> m 23) 1)
    (ptr-set! p (int+ at 3) (int& (int>> m 15) 255) 1)
    (ptr-set! p (int+ at 4) (int& (int>> m 7) 255) 1)
    (ptr-set! p (int+ at 5) (int& (int<< m 1) 255) 1)
    (%put! p (int+ at 6) 0 4)))

; Frames F to N of one channel of signed 16-bit little-endian samples at
; byte address P, written to byte address O big-endian.
(def %swap-form
  (lit (fn (self o p f n)
    (if (< f n)
      (do (%mem-byte-set-at! o (+ f f) (%mem-byte-ref-at p (+ (+ f f) 1)))
          (%mem-byte-set-at! o (+ (+ f f) 1) (%mem-byte-ref-at p (+ f f)))
          (self o p (+ f 1) n))
      0))))

; As the swap form, each sample over 32768 as a big-endian single: exact,
; so reading the file back gives the samples written.  The single is put
; at the scratch bytes at S, then turned around into O.
(def %single-form
  (lit (fn (self o p s f n)
    (if (< f n)
      (do (f32-set! s 0 (f/ (i->f (- (+ (%mem-byte-ref-at p (+ f f)) (<< (%mem-byte-ref-at p (+ (+ f f) 1)) 8))
                                     (<< (& (%mem-byte-ref-at p (+ (+ f f) 1)) 128) 9)))
                            (i->f 32768)))
          (%mem-byte-set-at! o (<< f 2) (%mem-byte-ref-at s 3))
          (%mem-byte-set-at! o (+ (<< f 2) 1) (%mem-byte-ref-at s 2))
          (%mem-byte-set-at! o (+ (<< f 2) 2) (%mem-byte-ref-at s 1))
          (%mem-byte-set-at! o (+ (<< f 2) 3) (%mem-byte-ref-at s 0))
          (self o p s (+ f 1) n))
      0))))

(def %swap-pure (word-form-pure %swap-form))
(def %k-swap %swap-pure)
(def %single-pure ())
(def %k-single ())

; The encode kernel K on 32 frames of trial bytes, floating point when
; SINGLE?: the bytes it writes, as a list of their values.
(def %encode-trial
  (fn (_ k single?)
    (def src (%trial-bytes 54321))
    (def out (str-make 129))
    (if single? (k (%addr out) (%addr src) (%addr (str-make 16)) 0 32) (k (%addr out) (%addr src) 0 32))
    ((fn (self i acc) (if (int< i (if single? 128 64)) (self (int+ i 1) (pair (int& (ptr-ref (str->ptr out) i 1) 255) acc)) acc)) 0 ())))

(def %swap-agrees? (fn (_ engine) (equal? (%encode-trial %swap-pure #f) (%encode-trial (first engine) #f))))
(def %single-agrees? (fn (_ engine) (equal? (%encode-trial %single-pure #t) (%encode-trial (first engine) #t))))

(def %swap-entry ())
(def %single-entry ())

; The encode kernel for SINGLE? or 16-bit samples: the float one made pure
; on the first floating-point file written; either compiled the first
; time a long sound is written, where the toolchain has a backend and it
; agrees.
(def %encode-ready!
  (fn (_ single? frames)
    (when (if single? (null? %single-pure) #f)
      (set! %single-pure (word-form-pure %single-form))
      (set! %k-single %single-pure))
    (when (int< 4095 frames)
      (guard (_ ())
        (if single?
          (when (null? %single-entry)
            (set! %single-entry
              (Compiled make-on-demand (lit aiff-single) (list %single-pure)
                (fn (_)
                  (import x/tool/word-form-jit)
                  ((prim-ref (lit word-form) (lit jit-make)) (list %single-form) %single-agrees?))
                (fn (_ ks) (set! %k-single (first ks))))))
          (when (null? %swap-entry)
            (set! %swap-entry
              (Compiled make-on-demand (lit aiff-swap) (list %swap-pure)
                (fn (_)
                  (import x/tool/word-form-jit)
                  ((prim-ref (lit word-form) (lit jit-make)) (list %swap-form) %swap-agrees?))
                (fn (_ ks) (set! %k-swap (first ks)))))))
        ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!)))
         (if single? %single-entry %swap-entry))))))

; The MARK chunk at byte AT of P: markers 1 and 2 at LOOP's start and end,
; each with an empty name.
(def %put-mark!
  (fn (_ p at loop)
    (%put-id! p at "MARK")
    (%put! p (int+ at 4) 18 4)
    (%put! p (int+ at 8) 2 2)
    (%put! p (int+ at 10) 1 2)
    (%put! p (int+ at 12) (first loop) 4)
    (%put! p (int+ at 16) 0 2)
    (%put! p (int+ at 18) 2 2)
    (%put! p (int+ at 20) (first (rest loop)) 4)
    (%put! p (int+ at 24) 0 2)))

; The INST chunk at byte AT of P: the root note, 60 (C4) when ROOT is nil,
; as the chunk has no way to name none; every note and velocity; no
; detune or gain; and, when there is a LOOP, markers 1 to 2 as its forward
; sustain loop.  There is no release loop.
(def %put-inst!
  (fn (_ p at loop root)
    (%put-id! p at "INST")
    (%put! p (int+ at 4) 20 4)
    (ptr-set! p (int+ at 8) (if (null? root) 60 root) 1)
    (ptr-set! p (int+ at 9) 0 1)
    (ptr-set! p (int+ at 10) 0 1)
    (ptr-set! p (int+ at 11) 127 1)
    (ptr-set! p (int+ at 12) 1 1)
    (ptr-set! p (int+ at 13) 127 1)
    (%put! p (int+ at 14) 0 2)
    (%put! p (int+ at 16) (if (null? loop) 0 1) 2)
    (%put! p (int+ at 18) (if (null? loop) 0 1) 2)
    (%put! p (int+ at 20) (if (null? loop) 0 2) 2)
    (%put! p (int+ at 22) 0 6)))

; The file for FRAMES frames at RATE of the 16-bit PCM in buffer PCM, with
; LOOP and ROOT, its samples singles when SINGLE?: (BUF 0 LEN).
(def %encode
  (fn (_ rate frames pcm loop root single?)
    (def width (if single? 4 2))
    (def c (if single? 24 12))
    (def mark (int+ c (if single? 32 26)))
    (def inst (int+ mark (if (null? loop) 0 26)))
    (def ssnd (int+ inst (if (if (null? loop) (null? root) #f) 0 28)))
    (def size (int* frames width))
    (def len (int+ (int+ ssnd 16) size))
    (def buf (str-make (int+ len 1)))
    (def p (str->ptr buf))
    (%put-id! p 0 "FORM")
    (%put! p 4 (int- len 8) 4)
    (%put-id! p 8 (if single? "AIFC" "AIFF"))
    (when single?
      (%put-id! p 12 "FVER")
      (%put! p 16 4 4)
      (%put! p 20 41600 2)
      (%put! p 22 20800 2))
    (%put-id! p c "COMM")
    (%put! p (int+ c 4) (if single? 24 18) 4)
    (%put! p (int+ c 8) 1 2)
    (%put! p (int+ c 10) frames 4)
    (%put! p (int+ c 14) (int* width 8) 2)
    (%put-rate! p (int+ c 16) rate)
    (when single?
      (%put-id! p (int+ c 26) "fl32")
      (%put! p (int+ c 30) 0 2))
    (unless (null? loop) (%put-mark! p mark loop))
    (unless (int= inst ssnd) (%put-inst! p inst loop root))
    (%put-id! p ssnd "SSND")
    (%put! p (int+ ssnd 4) (int+ size 8) 4)
    (%put! p (int+ ssnd 8) 0 8)
    (%encode-ready! single? frames)
    (if single?
      (%k-single (int+ (ptr->int p) (int+ ssnd 16)) (%addr pcm) (%addr (str-make 16)) 0 frames)
      (%k-swap (int+ (ptr->int p) (int+ ssnd 16)) (%addr pcm) 0 frames))
    (list buf 0 len)))

(def-class Aiff ()
  (doc "AIFF and AIFF-C files read in pure x-lang: integer PCM of 1 to 32 bits, big- or little-endian (sowt), and floating point at 32 or 64 bits, any channels, with the sustain loop and root note, read as one channel of signed 16-bit samples for x/audio/mixer, as (Wav decode) answers; that form written back as an AIFF file of 16-bit integers or an AIFF-C file of 32-bit floating point."
    (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff\")) (Aiff format (first r) 0 (List ref 2 r)))" "(44100 1 16 2)")
    (see decode))
  (static
    (method format (self (param s STRING "Bytes holding an AIFF or AIFF-C file")
                         . (param span INTEGER "START, then LENGTH: which bytes of s; default all of s"))
      (doc "The file's frames a second, rounded down, channels, bits a sample and frames, from its COMM chunk, without reading the frames. Give LENGTH for a file held in a buffer: s's own length is measured to its first NUL, and an AIFF file has many. Raises a label 'value when the bytes are not an AIFF file this reads."
        (returns LIST "(RATE CHANNELS BITS FRAMES)")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff\")) (Aiff format (first r) 0 (List ref 2 r)))" "(44100 1 16 2)"))
      (def sp (%span s span))
      (def f (%format (%at (str->ptr s) (first sp)) (first (rest sp))))
      (list (List ref 0 f) (List ref 1 f) (List ref 2 f) (List ref 3 f)))
    (method decode (self (param s STRING "Bytes holding an AIFF or AIFF-C file")
                         . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "The sound as one channel: each frame the mean of its channels, rounded down; an integer sample its top 16 bits, a floating-point one times 32768 held to -32768 to 32767 (a NaN 0), signed, little-endian, the form (Mixer sample!) takes. With it, the INST chunk's sustain loop, END past its last frame, and its base note (60 is C4), each nil when the file has none. Raises a label 'value naming what is wrong with a file that is not AIFF, ends early, or holds samples of another kind."
        (returns LIST "(RATE FRAMES PCM LOOP ROOT): PCM a buffer of FRAMES x 2 bytes; LOOP (START END) or nil; ROOT a MIDI note or nil")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff\")) (def d (Aiff decode (first r) 0 (List ref 2 r))) (list (first d) (List ref 1 d) (Bytes hex (list (List ref 2 d) 0 4))))" "(44100 2 \"0040ff7f\")"))
      (def sp (%span s span))
      (def p (%at (str->ptr s) (first sp)))
      (def f (%format p (first (rest sp))))
      (def inst (%instrument p (List ref 6 f) (List ref 3 f)))
      (list (first f) (List ref 3 f) (%mono p f) (first inst) (List ref 1 inst)))
    (method encode (self (param rate INTEGER "Frames a second")
                         (param frames INTEGER "How many frames")
                         (param pcm STRING "A buffer of FRAMES x 2 bytes: one channel of signed 16-bit little-endian samples")
                         (param loop LIST "(START END), END past the loop's last frame, or nil")
                         (param root ANY "The MIDI note the sound is at, 0 to 127, or nil")
                         . (param opts SYMBOL "float: write an AIFF-C file of 32-bit floating-point samples (fl32); default an AIFF file of 16-bit integers"))
      (doc "A file holding the sound decode answers, as (Wav encode) writes one: one channel, an AIFF file of 16-bit big-endian integers, or with float an AIFF-C file of 32-bit floating point (fl32), each sample over 32768. A loop goes in the INST chunk as its sustain loop, with the root note, 60 when only a loop is given. Decoding the file answers the same rate, frames, samples, loop and root. Raises a label 'value for a rate below 1 or of 2^30 or more, a loop outside the frames, a root outside 0 to 127, or an option other than float."
        (returns LIST "The file's bytes, a region (BUF 0 LEN)")
        (example "(do (import x/codec/bytes) (Bytes hex (Aiff encode 44100 2 (first (Bytes of-hex \"0040ff7f\")) () ())))" "\"464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff\""))
      (when (int< rate 1) (%fail "a rate below 1"))
      (unless (int< rate 1073741824) (%fail "a rate of 2^30 frames a second or more"))
      (when (int< frames 0) (%fail "frames below 0"))
      (unless (null? loop)
        (unless (if (int< -1 (first loop)) (if (int< (first loop) (first (rest loop))) (not (int< frames (first (rest loop)))) #f) #f)
          (%fail "a loop outside the frames")))
      (unless (null? root)
        (unless (if (int< -1 root) (int< root 128) #f) (%fail "a root note outside 0 to 127")))
      (def single? (match ((null? opts) #f) ((eq? (first opts) (lit float)) #t) (#t (%fail "an option other than float"))))
      (%encode rate frames pcm loop root single?))))

(doc (provide audio/aiff Aiff)
  (example "(do (import x/codec/bytes) (let ((r (Bytes of-hex \"464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff\"))) (Aiff format (first r) 0 (List ref 2 r))))" "(44100 1 16 2)")
  "AIFF and AIFF-C files read and written in pure x-lang: (Aiff decode s) answers the sound as one channel of signed 16-bit samples, with the sustain loop and root note, as (Wav decode) does, (Aiff format s) its rate, channels, bits and frames, and (Aiff encode) writes a sound in that form as a file.")
