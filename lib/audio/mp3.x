; mp3.x -- Mp3: MPEG-1 Layer III files read and written in pure x-lang.
;
; An MP3 file is frames (ISO/IEC 11172-3), each a 32-bit header (a sync of
; eleven ones, the version and layer, a CRC flag, the bit rate, the rate,
; a padding byte, the channel mode and its extension), a CRC when the flag
; says so, the side information (17 bytes for one channel, 32 for two),
; and main data.  A frame holds two granules of 576 frames a channel.  The
; main data of a granule may start in an earlier frame (the bit
; reservoir): the side information names how many bytes back.  An ID3v2
; tag before the first frame and anything after the last are skipped.
;
; A granule's channel is scalefactors, then Huffman-coded values in pairs
; (the big values, in up to three regions each with its own table) and in
; fours (count1), requantized as |v|^(4/3) times a power of two the
; global gain, subblock gains and scalefactors name; middle/side and
; intensity stereo; short blocks reordered; alias reduction between
; subbands; an inverse MDCT a subband, long (18 lines) or three short (6
; lines), windowed by the block type and overlapped with the last
; granule's; and the polyphase filterbank, 32 subbands to 32 samples.
; Bits are read from each byte's most significant bit.
;
; A first frame that holds a Xing or Info header instead of audio is not
; decoded; its LAME tag, when one follows, names the encoder delay and
; padding, and the sound is cut to them past the decoder's own 529 frames.
; An ID3v2 tag's TXXX frames LOOPSTART, LOOPLENGTH and ROOT name a loop and
; a root note.  Writing is in its own section below.
; MPEG-2 and 2.5 (the half and quarter rates), Layers I and II, and free
; format are refused.  CRCs are not checked.
;
; The Huffman trees, the synthesis window and the scalefactor bands are
; the standard's tables as PDMP3 holds them (Krister Lagerstrom's public
; domain decoder, <https://github.com/technosaurus/PDMP3>): a tree cell is
; 0x00XY for the pair X, Y, else two jumps, the one a 0 bit takes in the
; high byte and the one a 1 bit takes in the low; a jump of 250 or more
; lands on a cell whose own jump for the same bit is taken too.
;
; Out of (Mp3 decode) comes what (Wav decode) answers: the sound as one
; channel of signed 16-bit little-endian samples, each frame the mean of
; its channels times 32768, rounded down and held to -32768 to 32767; MP3
; names no loop or root, so both are nil.  Anything else raises a label
; 'value naming what was wrong.
(module audio/mp3)

(import x/num/float)
(import x/tool/compiled)
(import x/tool/word-form word-form-pure)

(import x/core/doors int& int* int+ int- int->ptr int/ int< int<< int= int>> mem-set ptr->int ptr-ref ptr-ref-word ptr-set-word! str->ptr str-byte-len str-byte-ref str-make mem-copy)

(def %fail (fn (_ what) (Err raise (lit value) (Str8 append "Mp3: " what) ())))

(def %u8 (fn (_ p i) (int& (ptr-ref p i 1) 255)))

(def %at (fn (_ p off) (int->ptr (int+ (ptr->int p) off))))
(def %addr (fn (_ s) (ptr->int (str->ptr s))))

(def %span
  (fn (_ s span)
    (match
      ((null? span) (list 0 (str-byte-len s)))
      ((null? (rest span)) (list (first span) (int- (str-byte-len s) (first span))))
      (#t (list (first span) (first (rest span)))))))

(def %min (fn (_ a b) (if (int< a b) a b)))
(def %max (fn (_ a b) (if (int< a b) b a)))

; N machine words, and N doubles, as buffers; neither is cleared.
(def %words (fn (_ n) (str-make (int+ (int* n %word-size) 1))))
(def %doubles (fn (_ n) (str-make (int+ (int* n 8) 1))))
(def %word (fn (_ b i) (ptr-ref-word (str->ptr b) (int* i %word-size))))
(def %word! (fn (_ b i v) (ptr-set-word! (str->ptr b) (int* i %word-size) v)))
(def %zeroed (fn (_ b) (do (mem-set (str->ptr b) 0 (str-byte-len b)) b)))

; The integers of L in a buffer of words.
(def %wbuf
  (fn (_ l)
    ((fn (_ b) ((fn (self l i) (when (pair? l) (do (%word! b i (first l)) (self (rest l) (int+ i 1))))) l 0) b)
     (%words (%max (List length l) 1)))))

; A double's bits, as the kernels take them, and a double stored from x.
(def %bits (fn (_ x) (first (Float from x))))
(def %double!
  (if (int= %word-size 8)
    (fn (_ b i x) (ptr-set-word! (str->ptr b) (int* i 8) (%bits x)))
    (fn (_ b i x)
      ((fn (_ v)
         (ptr-set-word! (str->ptr b) (int* i 8) (Vector ref 0 v))
         (ptr-set-word! (str->ptr b) (int+ (int* i 8) 4) (Vector ref 1 v)))
       (%bits x)))))

; The doubles of L, each a Float or an integer, in a buffer.
(def %dbuf
  (fn (_ l)
    ((fn (_ b) ((fn (self l i) (when (pair? l) (do (%double! b i (first l)) (self (rest l) (int+ i 1))))) l 0) b)
     (%doubles (%max (List length l) 1)))))

; The doubles of SRC at the indices IS, in a buffer.
(def %gather
  (fn (_ src is)
    ((fn (_ b) ((fn (self l i) (when (pair? l) (do (mem-copy (%at (str->ptr b) (int* i 8)) (%at (str->ptr src) (int* (first l) 8)) 8) (self (rest l) (int+ i 1))))) is 0) b)
     (%doubles (%max (List length is) 1)))))

; --- The kernels -------------------------------------------------------------
;
; Each is an integer form (x/tool/word-form) over machine words and
; doubles, run pure, or compiled once the compiled ones agree with pure x.
; A block BLK is a buffer of words naming what a kernel reads and writes.
; Main data is read from byte address P, bit POS counted from its first
; byte's most significant bit.

; N bits from bit POS, the first the most significant, added to V.
(def %read-form
  (lit (fn (self p pos n v)
    (if (< 0 n)
      (self p (+ pos 1) (- n 1) (+ (+ v v) (& (>> (%mem-byte-ref-at p (>> pos 3)) (- 7 (& pos 7))) 1)))
      v))))

; The big values from bit POS into the words at BLK 1 (section 2.4.2.7):
; pairs to BLK 2, each region (to BLK 3, to BLK 4, the rest) with its tree
; at BLK 5, 6 or 7 (a cell of the trees at BLK 0, plus one; 0 for a table
; of zeros) and linbits at BLK 8, 9 or 10; the main data at BLK 11.
; Answers the bit after.  PH 0 starts a pair, 1 picks the tree, 2 walks it
; from cell PT, 6 takes the jump for bit K (a jump of 250 or more is
; taken again from the cell it lands on, with no bit read), 3 takes X (K
; 0) or Y (K 1) as V, 4 reads linbits (PT the sum, V the bits left), 5
; its sign.
(def %big-form
  (lit (fn (self blk pos i ph pt x y k v)
    (match
      ((= ph 0)
        (if (< i (%mem-ref-at blk 2))
          (self blk pos i 1
                (if (< i (%mem-ref-at blk 3)) (%mem-ref-at blk 5)
                  (if (< i (%mem-ref-at blk 4)) (%mem-ref-at blk 6) (%mem-ref-at blk 7)))
                0 0 0 0)
          pos))
      ((= ph 1)
        (if (= pt 0)
          (do (%mem-set-at! (%mem-ref-at blk 1) i 0)
              (%mem-set-at! (%mem-ref-at blk 1) (+ i 1) 0)
              (self blk pos (+ i 2) 0 0 0 0 0 0))
          (self blk pos i 2 (- pt 1) 0 0 0 0)))
      ((= ph 2)
        (if (= (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 8) 0)
          (self blk pos i 3 0
                (& (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 4) 15)
                (& (%mem-ref-at (%mem-ref-at blk 0) pt) 15)
                0 0)
          (self blk (+ pos 1) i 6 pt x y
                (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1)
                v)))
      ((= ph 6)
        (self blk pos i
              (if (< (if (= k 1) (& (%mem-ref-at (%mem-ref-at blk 0) pt) 255) (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 8)) 250) 2 6)
              (+ pt (if (= k 1) (& (%mem-ref-at (%mem-ref-at blk 0) pt) 255) (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 8)))
              x y k v))
      ((= ph 3)
        (if (= (if (= k 0) x y) 15)
          (if (< 0 (if (< i (%mem-ref-at blk 3)) (%mem-ref-at blk 8)
                     (if (< i (%mem-ref-at blk 4)) (%mem-ref-at blk 9) (%mem-ref-at blk 10))))
            (self blk pos i 4 0 x y k
                  (if (< i (%mem-ref-at blk 3)) (%mem-ref-at blk 8)
                    (if (< i (%mem-ref-at blk 4)) (%mem-ref-at blk 9) (%mem-ref-at blk 10))))
            (self blk pos i 5 0 x y k 15))
          (self blk pos i 5 0 x y k (if (= k 0) x y))))
      ((= ph 4)
        (if (< 0 v)
          (self blk (+ pos 1) i 4
                (+ (+ pt pt) (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1))
                x y k (- v 1))
          (self blk pos i 5 0 x y k (+ pt 15))))
      (#t
        (if (< 0 v)
          (if (= k 0)
            (self blk (+ pos 1) i 3 0
                  (if (= (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1) 1) (- 0 v) v)
                  y 1 0)
            (do (%mem-set-at! (%mem-ref-at blk 1) i x)
                (%mem-set-at! (%mem-ref-at blk 1) (+ i 1)
                  (if (= (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1) 1) (- 0 v) v))
                (self blk (+ pos 1) (+ i 2) 0 0 0 0 0 0)))
          (if (= k 0)
            (self blk pos i 3 0 0 y 1 0)
            (do (%mem-set-at! (%mem-ref-at blk 1) i x)
                (%mem-set-at! (%mem-ref-at blk 1) (+ i 1) 0)
                (self blk pos (+ i 2) 0 0 0 0 0 0)))))))))

; The count1 values from bit POS, fours to the bit at BLK 12 (section
; 2.4.2.7), the tree at BLK 13, into the words at BLK 1 from I; a four
; that runs past the end is dropped.  The words after are cleared, and
; where they start is stored at BLK 14.  Answers the bit after.  PH 0
; starts a four, 1 walks the tree, 2 takes each of the four bits of V
; with its sign (K counts them), 3 stores I, 4 clears from PT.
(def %quad-form
  (lit (fn (self blk pos i ph pt k v)
    (match
      ((= ph 0)
        (if (< (+ i 3) 576)
          (if (< pos (%mem-ref-at blk 12))
            (self blk pos i 1 (%mem-ref-at blk 13) 0 0)
            (self blk pos i 3 0 0 0))
          (self blk pos i 3 0 0 0)))
      ((= ph 1)
        (if (= (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 8) 0)
          (self blk pos i 2 0 0 (& (%mem-ref-at (%mem-ref-at blk 0) pt) 15))
          (self blk (+ pos 1) i 1
                (+ pt (if (= (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1) 1)
                        (& (%mem-ref-at (%mem-ref-at blk 0) pt) 255)
                        (>> (%mem-ref-at (%mem-ref-at blk 0) pt) 8)))
                k v)))
      ((= ph 2)
        (if (< k 4)
          (if (= (& (>> v (- 3 k)) 1) 1)
            (do (%mem-set-at! (%mem-ref-at blk 1) (+ i k)
                  (if (= (& (>> (%mem-byte-ref-at (%mem-ref-at blk 11) (>> pos 3)) (- 7 (& pos 7))) 1) 1) (- 0 1) 1))
                (self blk (+ pos 1) i 2 0 (+ k 1) v))
            (do (%mem-set-at! (%mem-ref-at blk 1) (+ i k) 0)
                (self blk pos i 2 0 (+ k 1) v)))
          (if (< (%mem-ref-at blk 12) pos)
            (self blk pos i 3 0 0 0)
            (self blk pos (+ i 4) 0 0 0 0))))
      ((= ph 3)
        (do (%mem-set-at! blk 14 i)
            (self blk pos i 4 i 0 0)))
      (#t
        (if (< pt 576)
          (do (%mem-set-at! (%mem-ref-at blk 1) pt 0)
              (self blk pos i 4 (+ pt 1) 0 0))
          pos))))))

; The words of BLK 0 requantized into the doubles at BLK 1 (section
; 2.4.3.4): each |v|^(4/3) from the table at BLK 2, with v's sign, times
; the gain of its segment, segment S ending at word S of BLK 3 with its
; gain double S of BLK 4.  END is where segment S ends.
(def %requant-form
  (lit (fn (self blk i s end)
    (if (< i 576)
      (if (= i end)
        (self blk i (+ s 1) (%mem-ref-at (%mem-ref-at blk 3) (+ s 1)))
        (do (f-set! (%mem-ref-at blk 1) i
              (if (< (%mem-ref-at (%mem-ref-at blk 0) i) 0)
                (f- (i->f 0) (f* (f-ref (%mem-ref-at blk 2) (- 0 (%mem-ref-at (%mem-ref-at blk 0) i))) (f-ref (%mem-ref-at blk 4) s)))
                (f* (f-ref (%mem-ref-at blk 2) (%mem-ref-at (%mem-ref-at blk 0) i)) (f-ref (%mem-ref-at blk 4) s))))
            (self blk (+ i 1) s end)))
      0))))

; The two channels' doubles at BLK 0 and 1 in stereo (section 2.4.3.4.9):
; segment S ending at word S of BLK 2, its mode word S of BLK 3: 0 as they
; are, 1 middle/side, M and S to (M + S) H and (M - S) H, 2 intensity, L
; to L KL and L KR with KL and KR doubles S of BLK 4 and 5.  END is where
; segment S ends; PH 0 reads the pair as A and B, 1 writes it.
(def %stereo-form
  (lit (fn (self blk i s end h ph a b)
    (if (< i 576)
      (if (= i end)
        (self blk i (+ s 1) (%mem-ref-at (%mem-ref-at blk 2) (+ s 1)) h 0 a b)
        (if (= ph 0)
          (self blk i s end h 1 (f-ref (%mem-ref-at blk 0) i) (f-ref (%mem-ref-at blk 1) i))
          (do (match
                ((= (%mem-ref-at (%mem-ref-at blk 3) s) 1)
                  (do (f-set! (%mem-ref-at blk 0) i (f* (f+ a b) h))
                      (f-set! (%mem-ref-at blk 1) i (f* (f- a b) h))))
                ((= (%mem-ref-at (%mem-ref-at blk 3) s) 2)
                  (do (f-set! (%mem-ref-at blk 0) i (f* a (f-ref (%mem-ref-at blk 4) s)))
                      (f-set! (%mem-ref-at blk 1) i (f* a (f-ref (%mem-ref-at blk 5) s)))))
                (#t 0))
              (self blk (+ i 1) s end h 0 a b))))
      0))))

; The doubles at BLK 0 copied to BLK 1 in time-frequency order (section
; 2.4.3.4.6): segment S, ending at word S of BLK 2, goes from START to
; BASE + STRIDE x (I - START) + OFFSET, words S of BLK 3, 4 and 5.  A short
; block's segment is one window's lines of one band, which interleave.
(def %reorder-form
  (lit (fn (self blk i s end start)
    (if (< i 576)
      (if (= i end)
        (self blk i (+ s 1) (%mem-ref-at (%mem-ref-at blk 2) (+ s 1)) end)
        (do (f-set! (%mem-ref-at blk 1)
              (+ (+ (%mem-ref-at (%mem-ref-at blk 3) s) (* (%mem-ref-at (%mem-ref-at blk 4) s) (- i start)))
                 (%mem-ref-at (%mem-ref-at blk 5) s))
              (f-ref (%mem-ref-at blk 0) i))
            (self blk (+ i 1) s end start)))
      0))))

; Alias reduction (section 2.4.3.4.10) across the boundaries below
; subband NB of the 576 doubles at X: the 8 butterflies at each, CS
; doubles 0 to 7 of C and CA doubles 8 to 15.  PH 0 reads the pair as A
; and B, 1 writes it.
(def %alias-form
  (lit (fn (self x c nb sb k ph a b)
    (if (< sb nb)
      (if (< k 8)
        (if (= ph 0)
          (self x c nb sb k 1 (f-ref x (- (* 18 sb) (+ k 1))) (f-ref x (+ (* 18 sb) k)))
          (do (f-set! x (- (* 18 sb) (+ k 1)) (f- (f* a (f-ref c k)) (f* b (f-ref c (+ k 8)))))
              (f-set! x (+ (* 18 sb) k) (f+ (f* b (f-ref c k)) (f* a (f-ref c (+ k 8)))))
              (self x c nb sb (+ k 1) 0 a b)))
        (self x c nb (+ sb 1) 0 0 a b))
      0))))

; The inverse MDCT of each subband's 18 doubles at BLK 0 (section
; 2.4.3.4.10), windowed, overlapped with the last granule's halves at BLK
; 1, and with every odd sample of an odd subband negated, into BLK 2, a
; subband's 18 samples after another's; the second halves replace BLK 1's.
; Subbands below BLK 7 are long blocks: 36 outputs, cos doubles at BLK 3
; (output I, line K at 18 I + K), the window row BLK 6 of the four at BLK
; 5 (row 0 for a short block's long subbands).  The others are three
; short blocks of 6 lines to 12 outputs, cos doubles at BLK 4 (6 I + K)
; and window row 2, at 6, 12 and 18 of the 36.  BLK 8 is 36 doubles of
; room.  PH 0 picks the subband's kind, 1 sums a long output in ACC, 2
; clears the room, 3 sums short outputs (window W), 4 overlaps.
(def %imdct-form
  (lit (fn (self blk sb ph i k w acc)
    (match
      ((= ph 0)
        (if (< sb 32)
          (if (< sb (%mem-ref-at blk 7))
            (self blk sb 1 0 0 0 (i->f 0))
            (self blk sb 2 0 0 0 (i->f 0)))
          0))
      ((= ph 1)
        (if (< i 36)
          (if (< k 18)
            (self blk sb 1 i (+ k 1) 0
                  (f+ acc (f* (f-ref (%mem-ref-at blk 0) (+ (* 18 sb) k)) (f-ref (%mem-ref-at blk 3) (+ (* 18 i) k)))))
            (do (f-set! (%mem-ref-at blk 8) i
                  (f* acc (f-ref (%mem-ref-at blk 5)
                                 (+ (* 36 (if (= (%mem-ref-at blk 6) 2) 0 (%mem-ref-at blk 6))) i))))
                (self blk sb 1 (+ i 1) 0 0 (i->f 0))))
          (self blk sb 4 0 0 0 acc)))
      ((= ph 2)
        (if (< i 36)
          (do (f-set! (%mem-ref-at blk 8) i (i->f 0))
              (self blk sb 2 (+ i 1) 0 0 acc))
          (self blk sb 3 0 0 0 (i->f 0))))
      ((= ph 3)
        (if (< w 3)
          (if (< i 12)
            (if (< k 6)
              (self blk sb 3 i (+ k 1) w
                    (f+ acc (f* (f-ref (%mem-ref-at blk 0) (+ (+ (* 18 sb) (* 3 k)) w)) (f-ref (%mem-ref-at blk 4) (+ (* 6 i) k)))))
              (do (f-set! (%mem-ref-at blk 8) (+ (+ 6 (* 6 w)) i)
                    (f+ (f-ref (%mem-ref-at blk 8) (+ (+ 6 (* 6 w)) i))
                        (f* acc (f-ref (%mem-ref-at blk 5) (+ 72 i)))))
                  (self blk sb 3 (+ i 1) 0 w (i->f 0))))
            (self blk sb 3 0 0 (+ w 1) (i->f 0)))
          (self blk sb 4 0 0 0 acc)))
      (#t
        (if (< i 18)
          (do (f-set! (%mem-ref-at blk 2) (+ (* 18 sb) i)
                (if (= (& (& sb i) 1) 1)
                  (f- (i->f 0) (f+ (f-ref (%mem-ref-at blk 8) i) (f-ref (%mem-ref-at blk 1) (+ (* 18 sb) i))))
                  (f+ (f-ref (%mem-ref-at blk 8) i) (f-ref (%mem-ref-at blk 1) (+ (* 18 sb) i)))))
              (f-set! (%mem-ref-at blk 1) (+ (* 18 sb) i) (f-ref (%mem-ref-at blk 8) (+ 18 i)))
              (self blk sb 4 (+ i 1) 0 0 acc))
          (self blk (+ sb 1) 0 0 0 0 acc)))))))

; The polyphase filterbank (section 2.4.3.4.10 and annex A.2): for each of
; the 18 time slots T, the 32 subband samples at BLK 0 (subband K's at 18 K
; + T) matrixed by the cos doubles at BLK 3 (64 x 32) into the 1024 doubles
; of V at BLK 1, a ring whose start OFF moves back 64 a slot, then 32
; samples, each 16 products of V and the window D at BLK 4, into BLK 5 at
; 32 T + J.  OFF is stored at word 0 of BLK 2 at the end.  PH 0 moves OFF,
; 1 fills V (I the row, K the column), 2 sums sample I (K the term).
(def %synth-form
  (lit (fn (self blk t ph i k acc off)
    (match
      ((= ph 0)
        (if (< t 18)
          (self blk t 1 0 0 (i->f 0) (& (+ off 960) 1023))
          (%mem-set-at! (%mem-ref-at blk 2) 0 off)))
      ((= ph 1)
        (if (< i 64)
          (if (< k 32)
            (self blk t 1 i (+ k 1)
                  (f+ acc (f* (f-ref (%mem-ref-at blk 3) (+ (* 32 i) k)) (f-ref (%mem-ref-at blk 0) (+ (* 18 k) t))))
                  off)
            (do (f-set! (%mem-ref-at blk 1) (& (+ off i) 1023) acc)
                (self blk t 1 (+ i 1) 0 (i->f 0) off)))
          (self blk t 2 0 0 (i->f 0) off)))
      (#t
        (if (< i 32)
          (if (< k 16)
            (self blk t 2 i (+ k 1)
                  (f+ acc (f* (f-ref (%mem-ref-at blk 4) (+ (* 32 k) i))
                              (f-ref (%mem-ref-at blk 1)
                                     (& (+ (+ off (+ (* 128 (>> k 1)) (* 96 (& k 1)))) i) 1023))))
                  off)
            (do (f-set! (%mem-ref-at blk 5) (+ (* 32 t) i) acc)
                (self blk t 2 (+ i 1) 0 (i->f 0) off)))
          (self blk (+ t 1) 0 0 0 acc off)))))))

; The 576 samples of a granule, the doubles at BLK 0 and, when BLK 2 is 2,
; BLK 1 summed, times the double SC, written to byte address BLK 3 as
; signed 16-bit little-endian samples: sample J is the stream's BLK 4 + J,
; written where BLK 5 <= it < BLK 6, at its place past BLK 5.  Each is
; rounded down and held to -32768 to 32767 (a NaN 0).  PH 0 scales into
; V, 1 rounds, 2 stores.
(def %out-form
  (lit (fn (self blk j sc ph v)
    (if (< j 576)
      (match
        ((= ph 0)
          (self blk j sc 1
                (f* (if (= (%mem-ref-at blk 2) 2)
                      (f+ (f-ref (%mem-ref-at blk 0) j) (f-ref (%mem-ref-at blk 1) j))
                      (f-ref (%mem-ref-at blk 0) j))
                    sc)))
        ((= ph 1)
          (self blk j sc 2
                (match
                  ((f= v v)
                    (match
                      ((f< v (i->f (- 0 32768))) (- 0 32768))
                      ((f< (i->f 32767) v) 32767)
                      ((f< v (i->f (f->i v))) (- (f->i v) 1))
                      (#t (f->i v))))
                  (#t 0))))
        (#t
          (do (if (< (+ (%mem-ref-at blk 4) j) (%mem-ref-at blk 5)) 0
                (if (< (+ (%mem-ref-at blk 4) j) (%mem-ref-at blk 6))
                  (do (%mem-byte-set-at! (%mem-ref-at blk 3) (* 2 (- (+ (%mem-ref-at blk 4) j) (%mem-ref-at blk 5))) v)
                      (%mem-byte-set-at! (%mem-ref-at blk 3) (+ (* 2 (- (+ (%mem-ref-at blk 4) j) (%mem-ref-at blk 5))) 1) (>> v 8)))
                  0))
              (self blk (+ j 1) sc 0 v))))
      0))))

(def %forms
  (list %read-form %big-form %quad-form %requant-form %stereo-form %reorder-form
        %alias-form %imdct-form %synth-form %out-form))
(def %pure (List map word-form-pure %forms))
(def %k (Vector from-list %pure))
(def %kr (fn (_ i) (Vector ref i %k)))

; --- The standard's tables ---------------------------------------------------

; The Huffman trees, all 2804 cells, as PDMP3 holds them.
(def %tree-cells
  (lit (
    ; table 1, 7 cells
    0x0201 0x0000 0x0201 0x0010 0x0201 0x0001 0x0011
    ; table 2, 17 cells
    0x0201 0x0000 0x0401 0x0201 0x0010 0x0001 0x0201 0x0011 0x0401 0x0201 0x0020
    0x0021 0x0201 0x0012 0x0201 0x0002 0x0022
    ; table 3, 17 cells
    0x0401 0x0201 0x0000 0x0001 0x0201 0x0011 0x0201 0x0010 0x0401 0x0201 0x0020
    0x0021 0x0201 0x0012 0x0201 0x0002 0x0022
    ; table 5, 31 cells
    0x0201 0x0000 0x0401 0x0201 0x0010 0x0001 0x0201 0x0011 0x0801 0x0401 0x0201
    0x0020 0x0002 0x0201 0x0021 0x0012 0x0801 0x0401 0x0201 0x0022 0x0030 0x0201
    0x0003 0x0013 0x0201 0x0031 0x0201 0x0032 0x0201 0x0023 0x0033
    ; table 6, 31 cells
    0x0601 0x0401 0x0201 0x0000 0x0010 0x0011 0x0601 0x0201 0x0001 0x0201 0x0020
    0x0021 0x0601 0x0201 0x0012 0x0201 0x0002 0x0022 0x0401 0x0201 0x0031 0x0013
    0x0401 0x0201 0x0030 0x0032 0x0201 0x0023 0x0201 0x0003 0x0033
    ; table 7, 71 cells
    0x0201 0x0000 0x0401 0x0201 0x0010 0x0001 0x0801 0x0201 0x0011 0x0401 0x0201
    0x0020 0x0002 0x0021 0x1201 0x0601 0x0201 0x0012 0x0201 0x0022 0x0030 0x0401
    0x0201 0x0031 0x0013 0x0401 0x0201 0x0003 0x0032 0x0201 0x0023 0x0004 0x0a01
    0x0401 0x0201 0x0040 0x0041 0x0201 0x0014 0x0201 0x0042 0x0024 0x0c01 0x0601
    0x0401 0x0201 0x0033 0x0043 0x0050 0x0401 0x0201 0x0034 0x0005 0x0051 0x0601
    0x0201 0x0015 0x0201 0x0052 0x0025 0x0401 0x0201 0x0044 0x0035 0x0401 0x0201
    0x0053 0x0054 0x0201 0x0045 0x0055
    ; table 8, 71 cells
    0x0601 0x0201 0x0000 0x0201 0x0010 0x0001 0x0201 0x0011 0x0401 0x0201 0x0021
    0x0012 0x0e01 0x0401 0x0201 0x0020 0x0002 0x0201 0x0022 0x0401 0x0201 0x0030
    0x0003 0x0201 0x0031 0x0013 0x0e01 0x0801 0x0401 0x0201 0x0032 0x0023 0x0201
    0x0040 0x0004 0x0201 0x0041 0x0201 0x0014 0x0042 0x0c01 0x0601 0x0201 0x0024
    0x0201 0x0033 0x0050 0x0401 0x0201 0x0043 0x0034 0x0051 0x0601 0x0201 0x0015
    0x0201 0x0005 0x0052 0x0601 0x0201 0x0025 0x0201 0x0044 0x0035 0x0201 0x0053
    0x0201 0x0045 0x0201 0x0054 0x0055
    ; table 9, 71 cells
    0x0801 0x0401 0x0201 0x0000 0x0010 0x0201 0x0001 0x0011 0x0a01 0x0401 0x0201
    0x0020 0x0021 0x0201 0x0012 0x0201 0x0002 0x0022 0x0c01 0x0601 0x0401 0x0201
    0x0030 0x0003 0x0031 0x0201 0x0013 0x0201 0x0032 0x0023 0x0c01 0x0401 0x0201
    0x0041 0x0014 0x0401 0x0201 0x0040 0x0033 0x0201 0x0042 0x0024 0x0a01 0x0601
    0x0401 0x0201 0x0004 0x0050 0x0043 0x0201 0x0034 0x0051 0x0801 0x0401 0x0201
    0x0015 0x0052 0x0201 0x0025 0x0044 0x0601 0x0401 0x0201 0x0005 0x0054 0x0053
    0x0201 0x0035 0x0201 0x0045 0x0055
    ; table 10, 127 cells
    0x0201 0x0000 0x0401 0x0201 0x0010 0x0001 0x0a01 0x0201 0x0011 0x0401 0x0201
    0x0020 0x0002 0x0201 0x0021 0x0012 0x1c01 0x0801 0x0401 0x0201 0x0022 0x0030
    0x0201 0x0031 0x0013 0x0801 0x0401 0x0201 0x0003 0x0032 0x0201 0x0023 0x0040
    0x0401 0x0201 0x0041 0x0014 0x0401 0x0201 0x0004 0x0033 0x0201 0x0042 0x0024
    0x1c01 0x0a01 0x0601 0x0401 0x0201 0x0050 0x0005 0x0060 0x0201 0x0061 0x0016
    0x0c01 0x0601 0x0401 0x0201 0x0043 0x0034 0x0051 0x0201 0x0015 0x0201 0x0052
    0x0025 0x0401 0x0201 0x0026 0x0036 0x0071 0x1401 0x0801 0x0201 0x0017 0x0401
    0x0201 0x0044 0x0053 0x0006 0x0601 0x0401 0x0201 0x0035 0x0045 0x0062 0x0201
    0x0070 0x0201 0x0007 0x0064 0x0e01 0x0401 0x0201 0x0072 0x0027 0x0601 0x0201
    0x0063 0x0201 0x0054 0x0055 0x0201 0x0046 0x0073 0x0801 0x0401 0x0201 0x0037
    0x0065 0x0201 0x0056 0x0074 0x0601 0x0201 0x0047 0x0201 0x0066 0x0075 0x0401
    0x0201 0x0057 0x0076 0x0201 0x0067 0x0077
    ; table 11, 127 cells
    0x0601 0x0201 0x0000 0x0201 0x0010 0x0001 0x0801 0x0201 0x0011 0x0401 0x0201
    0x0020 0x0002 0x0012 0x1801 0x0801 0x0201 0x0021 0x0201 0x0022 0x0201 0x0030
    0x0003 0x0401 0x0201 0x0031 0x0013 0x0401 0x0201 0x0032 0x0023 0x0401 0x0201
    0x0040 0x0004 0x0201 0x0041 0x0014 0x1e01 0x1001 0x0a01 0x0401 0x0201 0x0042
    0x0024 0x0401 0x0201 0x0033 0x0043 0x0050 0x0401 0x0201 0x0034 0x0051 0x0061
    0x0601 0x0201 0x0016 0x0201 0x0006 0x0026 0x0201 0x0062 0x0201 0x0015 0x0201
    0x0005 0x0052 0x1001 0x0a01 0x0601 0x0401 0x0201 0x0025 0x0044 0x0060 0x0201
    0x0063 0x0036 0x0401 0x0201 0x0070 0x0017 0x0071 0x1001 0x0601 0x0401 0x0201
    0x0007 0x0064 0x0072 0x0201 0x0027 0x0401 0x0201 0x0053 0x0035 0x0201 0x0054
    0x0045 0x0a01 0x0401 0x0201 0x0046 0x0073 0x0201 0x0037 0x0201 0x0065 0x0056
    0x0a01 0x0601 0x0401 0x0201 0x0055 0x0057 0x0074 0x0201 0x0047 0x0066 0x0401
    0x0201 0x0075 0x0076 0x0201 0x0067 0x0077
    ; table 12, 127 cells
    0x0c01 0x0401 0x0201 0x0010 0x0001 0x0201 0x0011 0x0201 0x0000 0x0201 0x0020
    0x0002 0x1001 0x0401 0x0201 0x0021 0x0012 0x0401 0x0201 0x0022 0x0031 0x0201
    0x0013 0x0201 0x0030 0x0201 0x0003 0x0040 0x1a01 0x0801 0x0401 0x0201 0x0032
    0x0023 0x0201 0x0041 0x0033 0x0a01 0x0401 0x0201 0x0014 0x0042 0x0201 0x0024
    0x0201 0x0004 0x0050 0x0401 0x0201 0x0043 0x0034 0x0201 0x0051 0x0015 0x1c01
    0x0e01 0x0801 0x0401 0x0201 0x0052 0x0025 0x0201 0x0053 0x0035 0x0401 0x0201
    0x0060 0x0016 0x0061 0x0401 0x0201 0x0062 0x0026 0x0601 0x0401 0x0201 0x0005
    0x0006 0x0044 0x0201 0x0054 0x0045 0x1201 0x0a01 0x0401 0x0201 0x0063 0x0036
    0x0401 0x0201 0x0070 0x0007 0x0071 0x0401 0x0201 0x0017 0x0064 0x0201 0x0046
    0x0072 0x0a01 0x0601 0x0201 0x0027 0x0201 0x0055 0x0073 0x0201 0x0037 0x0056
    0x0801 0x0401 0x0201 0x0065 0x0074 0x0201 0x0047 0x0066 0x0401 0x0201 0x0075
    0x0057 0x0201 0x0076 0x0201 0x0067 0x0077
    ; table 13, 511 cells
    0x0201 0x0000 0x0601 0x0201 0x0010 0x0201 0x0001 0x0011 0x1c01 0x0801 0x0401
    0x0201 0x0020 0x0002 0x0201 0x0021 0x0012 0x0801 0x0401 0x0201 0x0022 0x0030
    0x0201 0x0003 0x0031 0x0601 0x0201 0x0013 0x0201 0x0032 0x0023 0x0401 0x0201
    0x0040 0x0004 0x0041 0x4601 0x1c01 0x0e01 0x0601 0x0201 0x0014 0x0201 0x0033
    0x0042 0x0401 0x0201 0x0024 0x0050 0x0201 0x0043 0x0034 0x0401 0x0201 0x0051
    0x0015 0x0401 0x0201 0x0005 0x0052 0x0201 0x0025 0x0201 0x0044 0x0053 0x0e01
    0x0801 0x0401 0x0201 0x0060 0x0006 0x0201 0x0061 0x0016 0x0401 0x0201 0x0080
    0x0008 0x0081 0x1001 0x0801 0x0401 0x0201 0x0035 0x0062 0x0201 0x0026 0x0054
    0x0401 0x0201 0x0045 0x0063 0x0201 0x0036 0x0070 0x0601 0x0401 0x0201 0x0007
    0x0055 0x0071 0x0201 0x0017 0x0201 0x0027 0x0037 0x4801 0x1801 0x0c01 0x0401
    0x0201 0x0018 0x0082 0x0201 0x0028 0x0401 0x0201 0x0064 0x0046 0x0072 0x0801
    0x0401 0x0201 0x0084 0x0048 0x0201 0x0090 0x0009 0x0201 0x0091 0x0019 0x1801
    0x0e01 0x0801 0x0401 0x0201 0x0073 0x0065 0x0201 0x0056 0x0074 0x0401 0x0201
    0x0047 0x0066 0x0083 0x0601 0x0201 0x0038 0x0201 0x0075 0x0057 0x0201 0x0092
    0x0029 0x0e01 0x0801 0x0401 0x0201 0x0067 0x0085 0x0201 0x0058 0x0039 0x0201
    0x0093 0x0201 0x0049 0x0086 0x0601 0x0201 0x00a0 0x0201 0x0068 0x000a 0x0201
    0x00a1 0x001a 0x4401 0x1801 0x0c01 0x0401 0x0201 0x00a2 0x002a 0x0401 0x0201
    0x0095 0x0059 0x0201 0x00a3 0x003a 0x0801 0x0401 0x0201 0x004a 0x0096 0x0201
    0x00b0 0x000b 0x0201 0x00b1 0x001b 0x1401 0x0801 0x0201 0x00b2 0x0401 0x0201
    0x0076 0x0077 0x0094 0x0601 0x0401 0x0201 0x0087 0x0078 0x00a4 0x0401 0x0201
    0x0069 0x00a5 0x002b 0x0c01 0x0601 0x0401 0x0201 0x005a 0x0088 0x00b3 0x0201
    0x003b 0x0201 0x0079 0x00a6 0x0601 0x0401 0x0201 0x006a 0x00b4 0x00c0 0x0401
    0x0201 0x000c 0x0098 0x00c1 0x3c01 0x1601 0x0a01 0x0601 0x0201 0x001c 0x0201
    0x0089 0x00b5 0x0201 0x005b 0x00c2 0x0401 0x0201 0x002c 0x003c 0x0401 0x0201
    0x00b6 0x006b 0x0201 0x00c4 0x004c 0x1001 0x0801 0x0401 0x0201 0x00a8 0x008a
    0x0201 0x00d0 0x000d 0x0201 0x00d1 0x0201 0x004b 0x0201 0x0097 0x00a7 0x0c01
    0x0601 0x0201 0x00c3 0x0201 0x007a 0x0099 0x0401 0x0201 0x00c5 0x005c 0x00b7
    0x0401 0x0201 0x001d 0x00d2 0x0201 0x002d 0x0201 0x007b 0x00d3 0x3401 0x1c01
    0x0c01 0x0401 0x0201 0x003d 0x00c6 0x0401 0x0201 0x006c 0x00a9 0x0201 0x009a
    0x00d4 0x0801 0x0401 0x0201 0x00b8 0x008b 0x0201 0x004d 0x00c7 0x0401 0x0201
    0x007c 0x00d5 0x0201 0x005d 0x00e0 0x0a01 0x0401 0x0201 0x00e1 0x001e 0x0401
    0x0201 0x000e 0x002e 0x00e2 0x0801 0x0401 0x0201 0x00e3 0x006d 0x0201 0x008c
    0x00e4 0x0401 0x0201 0x00e5 0x00ba 0x00f0 0x2601 0x1001 0x0401 0x0201 0x00f1
    0x001f 0x0601 0x0401 0x0201 0x00aa 0x009b 0x00b9 0x0201 0x003e 0x0201 0x00d6
    0x00c8 0x0c01 0x0601 0x0201 0x004e 0x0201 0x00d7 0x007d 0x0201 0x00ab 0x0201
    0x005e 0x00c9 0x0601 0x0201 0x000f 0x0201 0x009c 0x006e 0x0201 0x00f2 0x002f
    0x2001 0x1001 0x0601 0x0401 0x0201 0x00d8 0x008d 0x003f 0x0601 0x0201 0x00f3
    0x0201 0x00e6 0x00ca 0x0201 0x00f4 0x004f 0x0801 0x0401 0x0201 0x00bb 0x00ac
    0x0201 0x00e7 0x00f5 0x0401 0x0201 0x00d9 0x009d 0x0201 0x005f 0x00e8 0x1e01
    0x0c01 0x0601 0x0201 0x006f 0x0201 0x00f6 0x00cb 0x0401 0x0201 0x00bc 0x00ad
    0x00da 0x0801 0x0201 0x00f7 0x0401 0x0201 0x007e 0x007f 0x008e 0x0601 0x0401
    0x0201 0x009e 0x00ae 0x00cc 0x0201 0x00f8 0x008f 0x1201 0x0801 0x0401 0x0201
    0x00db 0x00bd 0x0201 0x00ea 0x00f9 0x0401 0x0201 0x009f 0x00eb 0x0201 0x00be
    0x0201 0x00cd 0x00fa 0x0e01 0x0401 0x0201 0x00dd 0x00ec 0x0601 0x0401 0x0201
    0x00e9 0x00af 0x00dc 0x0201 0x00ce 0x00fb 0x0801 0x0401 0x0201 0x00bf 0x00de
    0x0201 0x00cf 0x00ee 0x0401 0x0201 0x00df 0x00ef 0x0201 0x00ff 0x0201 0x00ed
    0x0201 0x00fd 0x0201 0x00fc 0x00fe
    ; table 15, 511 cells
    0x1001 0x0601 0x0201 0x0000 0x0201 0x0010 0x0001 0x0201 0x0011 0x0401 0x0201
    0x0020 0x0002 0x0201 0x0021 0x0012 0x3201 0x1001 0x0601 0x0201 0x0022 0x0201
    0x0030 0x0031 0x0601 0x0201 0x0013 0x0201 0x0003 0x0040 0x0201 0x0032 0x0023
    0x0e01 0x0601 0x0401 0x0201 0x0004 0x0014 0x0041 0x0401 0x0201 0x0033 0x0042
    0x0201 0x0024 0x0043 0x0a01 0x0601 0x0201 0x0034 0x0201 0x0050 0x0005 0x0201
    0x0051 0x0015 0x0401 0x0201 0x0052 0x0025 0x0401 0x0201 0x0044 0x0053 0x0061
    0x5a01 0x2401 0x1201 0x0a01 0x0601 0x0201 0x0035 0x0201 0x0060 0x0006 0x0201
    0x0016 0x0062 0x0401 0x0201 0x0026 0x0054 0x0201 0x0045 0x0063 0x0a01 0x0601
    0x0201 0x0036 0x0201 0x0070 0x0007 0x0201 0x0071 0x0055 0x0401 0x0201 0x0017
    0x0064 0x0201 0x0072 0x0027 0x1801 0x1001 0x0801 0x0401 0x0201 0x0046 0x0073
    0x0201 0x0037 0x0065 0x0401 0x0201 0x0056 0x0080 0x0201 0x0008 0x0074 0x0401
    0x0201 0x0081 0x0018 0x0201 0x0082 0x0028 0x1001 0x0801 0x0401 0x0201 0x0047
    0x0066 0x0201 0x0083 0x0038 0x0401 0x0201 0x0075 0x0057 0x0201 0x0084 0x0048
    0x0601 0x0401 0x0201 0x0090 0x0019 0x0091 0x0401 0x0201 0x0092 0x0076 0x0201
    0x0067 0x0029 0x5c01 0x2401 0x1201 0x0a01 0x0401 0x0201 0x0085 0x0058 0x0401
    0x0201 0x0009 0x0077 0x0093 0x0401 0x0201 0x0039 0x0094 0x0201 0x0049 0x0086
    0x0a01 0x0601 0x0201 0x0068 0x0201 0x00a0 0x000a 0x0201 0x00a1 0x001a 0x0401
    0x0201 0x00a2 0x002a 0x0201 0x0095 0x0059 0x1a01 0x0e01 0x0601 0x0201 0x00a3
    0x0201 0x003a 0x0087 0x0401 0x0201 0x0078 0x00a4 0x0201 0x004a 0x0096 0x0601
    0x0401 0x0201 0x0069 0x00b0 0x00b1 0x0401 0x0201 0x001b 0x00a5 0x00b2 0x0e01
    0x0801 0x0401 0x0201 0x005a 0x002b 0x0201 0x0088 0x0097 0x0201 0x00b3 0x0201
    0x0079 0x003b 0x0801 0x0401 0x0201 0x006a 0x00b4 0x0201 0x004b 0x00c1 0x0401
    0x0201 0x0098 0x0089 0x0201 0x001c 0x00b5 0x5001 0x2201 0x1001 0x0601 0x0401
    0x0201 0x005b 0x002c 0x00c2 0x0601 0x0401 0x0201 0x000b 0x00c0 0x00a6 0x0201
    0x00a7 0x007a 0x0a01 0x0401 0x0201 0x00c3 0x003c 0x0401 0x0201 0x000c 0x0099
    0x00b6 0x0401 0x0201 0x006b 0x00c4 0x0201 0x004c 0x00a8 0x1401 0x0a01 0x0401
    0x0201 0x008a 0x00c5 0x0401 0x0201 0x00d0 0x005c 0x00d1 0x0401 0x0201 0x00b7
    0x007b 0x0201 0x001d 0x0201 0x000d 0x002d 0x0c01 0x0401 0x0201 0x00d2 0x00d3
    0x0401 0x0201 0x003d 0x00c6 0x0201 0x006c 0x00a9 0x0601 0x0401 0x0201 0x009a
    0x00b8 0x00d4 0x0401 0x0201 0x008b 0x004d 0x0201 0x00c7 0x007c 0x4401 0x2201
    0x1201 0x0a01 0x0401 0x0201 0x00d5 0x005d 0x0401 0x0201 0x00e0 0x000e 0x00e1
    0x0401 0x0201 0x001e 0x00e2 0x0201 0x00aa 0x002e 0x0801 0x0401 0x0201 0x00b9
    0x009b 0x0201 0x00e3 0x00d6 0x0401 0x0201 0x006d 0x003e 0x0201 0x00c8 0x008c
    0x1001 0x0801 0x0401 0x0201 0x00e4 0x004e 0x0201 0x00d7 0x007d 0x0401 0x0201
    0x00e5 0x00ba 0x0201 0x00ab 0x005e 0x0801 0x0401 0x0201 0x00c9 0x009c 0x0201
    0x00f1 0x001f 0x0601 0x0401 0x0201 0x00f0 0x006e 0x00f2 0x0201 0x002f 0x00e6
    0x2601 0x1201 0x0801 0x0401 0x0201 0x00d8 0x00f3 0x0201 0x003f 0x00f4 0x0601
    0x0201 0x004f 0x0201 0x008d 0x00d9 0x0201 0x00bb 0x00ca 0x0801 0x0401 0x0201
    0x00ac 0x00e7 0x0201 0x007e 0x00f5 0x0801 0x0401 0x0201 0x009d 0x005f 0x0201
    0x00e8 0x008e 0x0201 0x00f6 0x00cb 0x2201 0x1201 0x0a01 0x0601 0x0401 0x0201
    0x000f 0x00ae 0x006f 0x0201 0x00bc 0x00da 0x0401 0x0201 0x00ad 0x00f7 0x0201
    0x007f 0x00e9 0x0801 0x0401 0x0201 0x009e 0x00cc 0x0201 0x00f8 0x008f 0x0401
    0x0201 0x00db 0x00bd 0x0201 0x00ea 0x00f9 0x1001 0x0801 0x0401 0x0201 0x009f
    0x00dc 0x0201 0x00cd 0x00eb 0x0401 0x0201 0x00be 0x00fa 0x0201 0x00af 0x00dd
    0x0e01 0x0601 0x0401 0x0201 0x00ec 0x00ce 0x00fb 0x0401 0x0201 0x00bf 0x00ed
    0x0201 0x00de 0x00fc 0x0601 0x0401 0x0201 0x00cf 0x00fd 0x00ee 0x0401 0x0201
    0x00df 0x00fe 0x0201 0x00ef 0x00ff
    ; table 16, 511 cells
    0x0201 0x0000 0x0601 0x0201 0x0010 0x0201 0x0001 0x0011 0x2a01 0x0801 0x0401
    0x0201 0x0020 0x0002 0x0201 0x0021 0x0012 0x0a01 0x0601 0x0201 0x0022 0x0201
    0x0030 0x0003 0x0201 0x0031 0x0013 0x0a01 0x0401 0x0201 0x0032 0x0023 0x0401
    0x0201 0x0040 0x0004 0x0041 0x0601 0x0201 0x0014 0x0201 0x0033 0x0042 0x0401
    0x0201 0x0024 0x0050 0x0201 0x0043 0x0034 0x8a01 0x2801 0x1001 0x0601 0x0401
    0x0201 0x0005 0x0015 0x0051 0x0401 0x0201 0x0052 0x0025 0x0401 0x0201 0x0044
    0x0035 0x0053 0x0a01 0x0601 0x0401 0x0201 0x0060 0x0006 0x0061 0x0201 0x0016
    0x0062 0x0801 0x0401 0x0201 0x0026 0x0054 0x0201 0x0045 0x0063 0x0401 0x0201
    0x0036 0x0070 0x0071 0x2801 0x1201 0x0801 0x0201 0x0017 0x0201 0x0007 0x0201
    0x0055 0x0064 0x0401 0x0201 0x0072 0x0027 0x0401 0x0201 0x0046 0x0065 0x0073
    0x0a01 0x0601 0x0201 0x0037 0x0201 0x0056 0x0008 0x0201 0x0080 0x0081 0x0601
    0x0201 0x0018 0x0201 0x0074 0x0047 0x0201 0x0082 0x0201 0x0028 0x0066 0x1801
    0x0e01 0x0801 0x0401 0x0201 0x0083 0x0038 0x0201 0x0075 0x0084 0x0401 0x0201
    0x0048 0x0090 0x0091 0x0601 0x0201 0x0019 0x0201 0x0009 0x0076 0x0201 0x0092
    0x0029 0x0e01 0x0801 0x0401 0x0201 0x0085 0x0058 0x0201 0x0093 0x0039 0x0401
    0x0201 0x00a0 0x000a 0x001a 0x0801 0x0201 0x00a2 0x0201 0x0067 0x0201 0x0057
    0x0049 0x0601 0x0201 0x0094 0x0201 0x0077 0x0086 0x0201 0x00a1 0x0201 0x0068
    0x0095 0xdc01 0x7e01 0x3201 0x1a01 0x0c01 0x0601 0x0201 0x002a 0x0201 0x0059
    0x003a 0x0201 0x00a3 0x0201 0x0087 0x0078 0x0801 0x0401 0x0201 0x00a4 0x004a
    0x0201 0x0096 0x0069 0x0401 0x0201 0x00b0 0x000b 0x00b1 0x0a01 0x0401 0x0201
    0x001b 0x00b2 0x0201 0x002b 0x0201 0x00a5 0x005a 0x0601 0x0201 0x00b3 0x0201
    0x00a6 0x006a 0x0401 0x0201 0x00b4 0x004b 0x0201 0x000c 0x00c1 0x1e01 0x0e01
    0x0601 0x0401 0x0201 0x00b5 0x00c2 0x002c 0x0401 0x0201 0x00a7 0x00c3 0x0201
    0x006b 0x00c4 0x0801 0x0201 0x001d 0x0401 0x0201 0x0088 0x0097 0x003b 0x0401
    0x0201 0x00d1 0x00d2 0x0201 0x002d 0x00d3 0x1201 0x0601 0x0401 0x0201 0x001e
    0x002e 0x00e2 0x0601 0x0401 0x0201 0x0079 0x0098 0x00c0 0x0201 0x001c 0x0201
    0x0089 0x005b 0x0e01 0x0601 0x0201 0x003c 0x0201 0x007a 0x00b6 0x0401 0x0201
    0x004c 0x0099 0x0201 0x00a8 0x008a 0x0601 0x0201 0x000d 0x0201 0x00c5 0x005c
    0x0401 0x0201 0x003d 0x00c6 0x0201 0x006c 0x009a 0x5801 0x5601 0x2401 0x1001
    0x0801 0x0401 0x0201 0x008b 0x004d 0x0201 0x00c7 0x007c 0x0401 0x0201 0x00d5
    0x005d 0x0201 0x00e0 0x000e 0x0801 0x0201 0x00e3 0x0401 0x0201 0x00d0 0x00b7
    0x007b 0x0601 0x0401 0x0201 0x00a9 0x00b8 0x00d4 0x0201 0x00e1 0x0201 0x00aa
    0x00b9 0x1801 0x0a01 0x0601 0x0401 0x0201 0x009b 0x00d6 0x006d 0x0201 0x003e
    0x00c8 0x0601 0x0401 0x0201 0x008c 0x00e4 0x004e 0x0401 0x0201 0x00d7 0x00e5
    0x0201 0x00ba 0x00ab 0x0c01 0x0401 0x0201 0x009c 0x00e6 0x0401 0x0201 0x006e
    0x00d8 0x0201 0x008d 0x00bb 0x0801 0x0401 0x0201 0x00e7 0x009d 0x0201 0x00e8
    0x008e 0x0401 0x0201 0x00cb 0x00bc 0x009e 0x00f1 0x0201 0x001f 0x0201 0x000f
    0x002f 0x4201 0x3801 0x0201 0x00f2 0x3401 0x3201 0x1401 0x0801 0x0201 0x00bd
    0x0201 0x005e 0x0201 0x007d 0x00c9 0x0601 0x0201 0x00ca 0x0201 0x00ac 0x007e
    0x0401 0x0201 0x00da 0x00ad 0x00cc 0x0a01 0x0601 0x0201 0x00ae 0x0201 0x00db
    0x00dc 0x0201 0x00cd 0x00be 0x0601 0x0401 0x0201 0x00eb 0x00ed 0x00ee 0x0601
    0x0401 0x0201 0x00d9 0x00ea 0x00e9 0x0201 0x00de 0x0401 0x0201 0x00dd 0x00ec
    0x00ce 0x003f 0x00f0 0x0401 0x0201 0x00f3 0x00f4 0x0201 0x004f 0x0201 0x00f5
    0x005f 0x0a01 0x0201 0x00ff 0x0401 0x0201 0x00f6 0x006f 0x0201 0x00f7 0x007f
    0x0c01 0x0601 0x0201 0x008f 0x0201 0x00f8 0x00f9 0x0401 0x0201 0x009f 0x00fa
    0x00af 0x0801 0x0401 0x0201 0x00fb 0x00bf 0x0201 0x00fc 0x00cf 0x0401 0x0201
    0x00fd 0x00df 0x0201 0x00fe 0x00ef
    ; table 24, 512 cells
    0x3c01 0x0801 0x0401 0x0201 0x0000 0x0010 0x0201 0x0001 0x0011 0x0e01 0x0601
    0x0401 0x0201 0x0020 0x0002 0x0021 0x0201 0x0012 0x0201 0x0022 0x0201 0x0030
    0x0003 0x0e01 0x0401 0x0201 0x0031 0x0013 0x0401 0x0201 0x0032 0x0023 0x0401
    0x0201 0x0040 0x0004 0x0041 0x0801 0x0401 0x0201 0x0014 0x0033 0x0201 0x0042
    0x0024 0x0601 0x0401 0x0201 0x0043 0x0034 0x0051 0x0601 0x0401 0x0201 0x0050
    0x0005 0x0015 0x0201 0x0052 0x0025 0xfa01 0x6201 0x2201 0x1201 0x0a01 0x0401
    0x0201 0x0044 0x0053 0x0201 0x0035 0x0201 0x0060 0x0006 0x0401 0x0201 0x0061
    0x0016 0x0201 0x0062 0x0026 0x0801 0x0401 0x0201 0x0054 0x0045 0x0201 0x0063
    0x0036 0x0401 0x0201 0x0071 0x0055 0x0201 0x0064 0x0046 0x2001 0x0e01 0x0601
    0x0201 0x0072 0x0201 0x0027 0x0037 0x0201 0x0073 0x0401 0x0201 0x0070 0x0007
    0x0017 0x0a01 0x0401 0x0201 0x0065 0x0056 0x0401 0x0201 0x0080 0x0008 0x0081
    0x0401 0x0201 0x0074 0x0047 0x0201 0x0018 0x0082 0x1001 0x0801 0x0401 0x0201
    0x0028 0x0066 0x0201 0x0083 0x0038 0x0401 0x0201 0x0075 0x0057 0x0201 0x0084
    0x0048 0x0801 0x0401 0x0201 0x0091 0x0019 0x0201 0x0092 0x0076 0x0401 0x0201
    0x0067 0x0029 0x0201 0x0085 0x0058 0x5c01 0x2201 0x1001 0x0801 0x0401 0x0201
    0x0093 0x0039 0x0201 0x0094 0x0049 0x0401 0x0201 0x0077 0x0086 0x0201 0x0068
    0x00a1 0x0801 0x0401 0x0201 0x00a2 0x002a 0x0201 0x0095 0x0059 0x0401 0x0201
    0x00a3 0x003a 0x0201 0x0087 0x0201 0x0078 0x004a 0x1601 0x0c01 0x0401 0x0201
    0x00a4 0x0096 0x0401 0x0201 0x0069 0x00b1 0x0201 0x001b 0x00a5 0x0601 0x0201
    0x00b2 0x0201 0x005a 0x002b 0x0201 0x0088 0x00b3 0x1001 0x0a01 0x0601 0x0201
    0x0090 0x0201 0x0009 0x00a0 0x0201 0x0097 0x0079 0x0401 0x0201 0x00a6 0x006a
    0x00b4 0x0c01 0x0601 0x0201 0x001a 0x0201 0x000a 0x00b0 0x0201 0x003b 0x0201
    0x000b 0x00c0 0x0401 0x0201 0x004b 0x00c1 0x0201 0x0098 0x0089 0x4301 0x2201
    0x1001 0x0801 0x0401 0x0201 0x001c 0x00b5 0x0201 0x005b 0x00c2 0x0401 0x0201
    0x002c 0x00a7 0x0201 0x007a 0x00c3 0x0a01 0x0601 0x0201 0x003c 0x0201 0x000c
    0x00d0 0x0201 0x00b6 0x006b 0x0401 0x0201 0x00c4 0x004c 0x0201 0x0099 0x00a8
    0x1001 0x0801 0x0401 0x0201 0x008a 0x00c5 0x0201 0x005c 0x00d1 0x0401 0x0201
    0x00b7 0x007b 0x0201 0x001d 0x00d2 0x0901 0x0401 0x0201 0x002d 0x00d3 0x0201
    0x003d 0x00c6 0x55fa 0x0401 0x0201 0x006c 0x00a9 0x0201 0x009a 0x00d4 0x2001
    0x1001 0x0801 0x0401 0x0201 0x00b8 0x008b 0x0201 0x004d 0x00c7 0x0401 0x0201
    0x007c 0x00d5 0x0201 0x005d 0x00e1 0x0801 0x0401 0x0201 0x001e 0x00e2 0x0201
    0x00aa 0x00b9 0x0401 0x0201 0x009b 0x00e3 0x0201 0x00d6 0x006d 0x1401 0x0a01
    0x0601 0x0201 0x003e 0x0201 0x002e 0x004e 0x0201 0x00c8 0x008c 0x0401 0x0201
    0x00e4 0x00d7 0x0401 0x0201 0x007d 0x00ab 0x00e5 0x0a01 0x0401 0x0201 0x00ba
    0x005e 0x0201 0x00c9 0x0201 0x009c 0x006e 0x0801 0x0201 0x00e6 0x0201 0x000d
    0x0201 0x00e0 0x000e 0x0401 0x0201 0x00d8 0x008d 0x0201 0x00bb 0x00ca 0x4a01
    0x0201 0x00ff 0x4001 0x3a01 0x2001 0x1001 0x0801 0x0401 0x0201 0x00ac 0x00e7
    0x0201 0x007e 0x00d9 0x0401 0x0201 0x009d 0x00e8 0x0201 0x008e 0x00cb 0x0801
    0x0401 0x0201 0x00bc 0x00da 0x0201 0x00ad 0x00e9 0x0401 0x0201 0x009e 0x00cc
    0x0201 0x00db 0x00bd 0x1001 0x0801 0x0401 0x0201 0x00ea 0x00ae 0x0201 0x00dc
    0x00cd 0x0401 0x0201 0x00eb 0x00be 0x0201 0x00dd 0x00ec 0x0801 0x0401 0x0201
    0x00ce 0x00ed 0x0201 0x00de 0x00ee 0x000f 0x0401 0x0201 0x00f0 0x001f 0x00f1
    0x0401 0x0201 0x00f2 0x002f 0x0201 0x00f3 0x003f 0x1201 0x0801 0x0401 0x0201
    0x00f4 0x004f 0x0201 0x00f5 0x005f 0x0401 0x0201 0x00f6 0x006f 0x0201 0x00f7
    0x0201 0x007f 0x008f 0x0a01 0x0401 0x0201 0x00f8 0x00f9 0x0401 0x0201 0x009f
    0x00af 0x00fa 0x0801 0x0401 0x0201 0x00fb 0x00bf 0x0201 0x00fc 0x00cf 0x0401
    0x0201 0x00fd 0x00df 0x0201 0x00fe 0x00ef
    ; table 32, 31 cells
    0x0201 0x0000 0x0801 0x0401 0x0201 0x0008 0x0004 0x0201 0x0001 0x0002 0x0801
    0x0401 0x0201 0x000c 0x000a 0x0201 0x0003 0x0006 0x0601 0x0201 0x0009 0x0201
    0x0005 0x0007 0x0401 0x0201 0x000e 0x000d 0x0201 0x000f 0x000b
    ; table 33, 31 cells
    0x1001 0x0801 0x0401 0x0201 0x0000 0x0001 0x0201 0x0002 0x0003 0x0401 0x0201
    0x0004 0x0005 0x0201 0x0006 0x0007 0x0801 0x0401 0x0201 0x0008 0x0009 0x0201
    0x000a 0x000b 0x0401 0x0201 0x000c 0x000d 0x0201 0x000e 0x000f
    )))

; Each table 0 to 33 (sections 2.4.2.7 and annex B, table 3-B.7): its first
; cell, plus one (0 for a table of zeros, 0, 4 and 14), and its linbits.
; Tables 16 to 23 share a tree, as 24 to 31 do; 32 and 33 are count1's A
; and B.
(def %table-info
  (lit ((0 0) (1 0) (8 0) (25 0) (0 0) (42 0) (73 0) (104 0) (175 0) (246 0)
        (317 0) (444 0) (571 0) (698 0) (0 0) (1209 0)
        (1720 1) (1720 2) (1720 3) (1720 4) (1720 6) (1720 8) (1720 10) (1720 13)
        (2231 4) (2231 5) (2231 6) (2231 7) (2231 8) (2231 9) (2231 11) (2231 13)
        (2743 0) (2774 0))))

; Layer III's bit rates in kbit/s by the header's index 1 to 14, and the
; rates by its index 0 to 2 (section 2.4.2.3).
(def %kbps (lit (0 32 40 48 56 64 80 96 112 128 160 192 224 256 320)))
(def %rates (lit (44100 48000 32000)))

; The scalefactor bands' starts by rate index: the 22 long bands', then the
; 13 short bands' (annex B, table 3-B.8).
(def %bands
  (lit (((0 4 8 12 16 20 24 30 36 44 52 62 74 90 110 134 162 196 238 288 342 418 576)
         (0 4 8 12 16 22 30 40 52 66 84 106 136 192))
        ((0 4 8 12 16 20 24 30 36 42 50 60 72 88 106 128 156 190 230 276 330 384 576)
         (0 4 8 12 16 22 28 38 50 64 80 100 126 192))
        ((0 4 8 12 16 20 24 30 36 44 54 66 82 102 126 156 194 240 296 364 448 550 576)
         (0 4 8 12 16 22 30 42 58 78 104 138 180 192)))))

; Scalefactor lengths (slen1 slen2) by scalefac_compress (section
; 2.4.2.7), and the preemphasis a long band adds when preflag is set
; (annex B, table 3-B.6).
(def %slens (lit ((0 0) (0 1) (0 2) (0 3) (3 0) (1 1) (1 2) (1 3) (2 1) (2 2) (2 3) (3 1) (3 2) (3 3) (4 2) (4 3))))
(def %pretab (lit (0 0 0 0 0 0 0 0 0 0 0 1 1 1 1 2 2 3 3 3 2 0)))

; The alias reduction coefficients c_i (annex B, table 3-B.9).
(def %ci (lit ("-0.6" "-0.535" "-0.33" "-0.185" "-0.095" "-0.041" "-0.0142" "-0.0037")))

; The synthesis window D, 512 values (annex B, table 3-B.3), as PDMP3
; holds them.
(def %d-window
  (lit (
    "0.000000000" "-0.000015259" "-0.000015259" "-0.000015259"
    "-0.000015259" "-0.000015259" "-0.000015259" "-0.000030518"
    "-0.000030518" "-0.000030518" "-0.000030518" "-0.000045776"
    "-0.000045776" "-0.000061035" "-0.000061035" "-0.000076294"
    "-0.000076294" "-0.000091553" "-0.000106812" "-0.000106812"
    "-0.000122070" "-0.000137329" "-0.000152588" "-0.000167847"
    "-0.000198364" "-0.000213623" "-0.000244141" "-0.000259399"
    "-0.000289917" "-0.000320435" "-0.000366211" "-0.000396729"
    "-0.000442505" "-0.000473022" "-0.000534058" "-0.000579834"
    "-0.000625610" "-0.000686646" "-0.000747681" "-0.000808716"
    "-0.000885010" "-0.000961304" "-0.001037598" "-0.001113892"
    "-0.001205444" "-0.001296997" "-0.001388550" "-0.001480103"
    "-0.001586914" "-0.001693726" "-0.001785278" "-0.001907349"
    "-0.002014160" "-0.002120972" "-0.002243042" "-0.002349854"
    "-0.002456665" "-0.002578735" "-0.002685547" "-0.002792358"
    "-0.002899170" "-0.002990723" "-0.003082275" "-0.003173828"
    "0.003250122"  "0.003326416"  "0.003387451"  "0.003433228"
    "0.003463745"  "0.003479004"  "0.003479004"  "0.003463745"
    "0.003417969"  "0.003372192"  "0.003280640"  "0.003173828"
    "0.003051758"  "0.002883911"  "0.002700806"  "0.002487183"
    "0.002227783"  "0.001937866"  "0.001617432"  "0.001266479"
    "0.000869751"  "0.000442505" "-0.000030518" "-0.000549316"
    "-0.001098633" "-0.001693726" "-0.002334595" "-0.003005981"
    "-0.003723145" "-0.004486084" "-0.005294800" "-0.006118774"
    "-0.007003784" "-0.007919312" "-0.008865356" "-0.009841919"
    "-0.010848999" "-0.011886597" "-0.012939453" "-0.014022827"
    "-0.015121460" "-0.016235352" "-0.017349243" "-0.018463135"
    "-0.019577026" "-0.020690918" "-0.021789551" "-0.022857666"
    "-0.023910522" "-0.024932861" "-0.025909424" "-0.026840210"
    "-0.027725220" "-0.028533936" "-0.029281616" "-0.029937744"
    "-0.030532837" "-0.031005859" "-0.031387329" "-0.031661987"
    "-0.031814575" "-0.031845093" "-0.031738281" "-0.031478882"
    "0.031082153"  "0.030517578"  "0.029785156"  "0.028884888"
    "0.027801514"  "0.026535034"  "0.025085449"  "0.023422241"
    "0.021575928"  "0.019531250"  "0.017257690"  "0.014801025"
    "0.012115479"  "0.009231567"  "0.006134033"  "0.002822876"
    "-0.000686646" "-0.004394531" "-0.008316040" "-0.012420654"
    "-0.016708374" "-0.021179199" "-0.025817871" "-0.030609131"
    "-0.035552979" "-0.040634155" "-0.045837402" "-0.051132202"
    "-0.056533813" "-0.061996460" "-0.067520142" "-0.073059082"
    "-0.078628540" "-0.084182739" "-0.089706421" "-0.095169067"
    "-0.100540161" "-0.105819702" "-0.110946655" "-0.115921021"
    "-0.120697021" "-0.125259399" "-0.129562378" "-0.133590698"
    "-0.137298584" "-0.140670776" "-0.143676758" "-0.146255493"
    "-0.148422241" "-0.150115967" "-0.151306152" "-0.151962280"
    "-0.152069092" "-0.151596069" "-0.150497437" "-0.148773193"
    "-0.146362305" "-0.143264771" "-0.139450073" "-0.134887695"
    "-0.129577637" "-0.123474121" "-0.116577148" "-0.108856201"
    "0.100311279"  "0.090927124"  "0.080688477"  "0.069595337"
    "0.057617188"  "0.044784546"  "0.031082153"  "0.016510010"
    "0.001068115" "-0.015228271" "-0.032379150" "-0.050354004"
    "-0.069168091" "-0.088775635" "-0.109161377" "-0.130310059"
    "-0.152206421" "-0.174789429" "-0.198059082" "-0.221984863"
    "-0.246505737" "-0.271591187" "-0.297210693" "-0.323318481"
    "-0.349868774" "-0.376800537" "-0.404083252" "-0.431655884"
    "-0.459472656" "-0.487472534" "-0.515609741" "-0.543823242"
    "-0.572036743" "-0.600219727" "-0.628295898" "-0.656219482"
    "-0.683914185" "-0.711318970" "-0.738372803" "-0.765029907"
    "-0.791213989" "-0.816864014" "-0.841949463" "-0.866363525"
    "-0.890090942" "-0.913055420" "-0.935195923" "-0.956481934"
    "-0.976852417" "-0.996246338" "-1.014617920" "-1.031936646"
    "-1.048156738" "-1.063217163" "-1.077117920" "-1.089782715"
    "-1.101211548" "-1.111373901" "-1.120223999" "-1.127746582"
    "-1.133926392" "-1.138763428" "-1.142211914" "-1.144287109"
    "1.144989014"  "1.144287109"  "1.142211914"  "1.138763428"
    "1.133926392"  "1.127746582"  "1.120223999"  "1.111373901"
    "1.101211548"  "1.089782715"  "1.077117920"  "1.063217163"
    "1.048156738"  "1.031936646"  "1.014617920"  "0.996246338"
    "0.976852417"  "0.956481934"  "0.935195923"  "0.913055420"
    "0.890090942"  "0.866363525"  "0.841949463"  "0.816864014"
    "0.791213989"  "0.765029907"  "0.738372803"  "0.711318970"
    "0.683914185"  "0.656219482"  "0.628295898"  "0.600219727"
    "0.572036743"  "0.543823242"  "0.515609741"  "0.487472534"
    "0.459472656"  "0.431655884"  "0.404083252"  "0.376800537"
    "0.349868774"  "0.323318481"  "0.297210693"  "0.271591187"
    "0.246505737"  "0.221984863"  "0.198059082"  "0.174789429"
    "0.152206421"  "0.130310059"  "0.109161377"  "0.088775635"
    "0.069168091"  "0.050354004"  "0.032379150"  "0.015228271"
    "-0.001068115" "-0.016510010" "-0.031082153" "-0.044784546"
    "-0.057617188" "-0.069595337" "-0.080688477" "-0.090927124"
    "0.100311279"  "0.108856201"  "0.116577148"  "0.123474121"
    "0.129577637"  "0.134887695"  "0.139450073"  "0.143264771"
    "0.146362305"  "0.148773193"  "0.150497437"  "0.151596069"
    "0.152069092"  "0.151962280"  "0.151306152"  "0.150115967"
    "0.148422241"  "0.146255493"  "0.143676758"  "0.140670776"
    "0.137298584"  "0.133590698"  "0.129562378"  "0.125259399"
    "0.120697021"  "0.115921021"  "0.110946655"  "0.105819702"
    "0.100540161"  "0.095169067"  "0.089706421"  "0.084182739"
    "0.078628540"  "0.073059082"  "0.067520142"  "0.061996460"
    "0.056533813"  "0.051132202"  "0.045837402"  "0.040634155"
    "0.035552979"  "0.030609131"  "0.025817871"  "0.021179199"
    "0.016708374"  "0.012420654"  "0.008316040"  "0.004394531"
    "0.000686646" "-0.002822876" "-0.006134033" "-0.009231567"
    "-0.012115479" "-0.014801025" "-0.017257690" "-0.019531250"
    "-0.021575928" "-0.023422241" "-0.025085449" "-0.026535034"
    "-0.027801514" "-0.028884888" "-0.029785156" "-0.030517578"
    "0.031082153"  "0.031478882"  "0.031738281"  "0.031845093"
    "0.031814575"  "0.031661987"  "0.031387329"  "0.031005859"
    "0.030532837"  "0.029937744"  "0.029281616"  "0.028533936"
    "0.027725220"  "0.026840210"  "0.025909424"  "0.024932861"
    "0.023910522"  "0.022857666"  "0.021789551"  "0.020690918"
    "0.019577026"  "0.018463135"  "0.017349243"  "0.016235352"
    "0.015121460"  "0.014022827"  "0.012939453"  "0.011886597"
    "0.010848999"  "0.009841919"  "0.008865356"  "0.007919312"
    "0.007003784"  "0.006118774"  "0.005294800"  "0.004486084"
    "0.003723145"  "0.003005981"  "0.002334595"  "0.001693726"
    "0.001098633"  "0.000549316"  "0.000030518" "-0.000442505"
    "-0.000869751" "-0.001266479" "-0.001617432" "-0.001937866"
    "-0.002227783" "-0.002487183" "-0.002700806" "-0.002883911"
    "-0.003051758" "-0.003173828" "-0.003280640" "-0.003372192"
    "-0.003417969" "-0.003463745" "-0.003479004" "-0.003479004"
    "-0.003463745" "-0.003433228" "-0.003387451" "-0.003326416"
    "0.003250122"  "0.003173828"  "0.003082275"  "0.002990723"
    "0.002899170"  "0.002792358"  "0.002685547"  "0.002578735"
    "0.002456665"  "0.002349854"  "0.002243042"  "0.002120972"
    "0.002014160"  "0.001907349"  "0.001785278"  "0.001693726"
    "0.001586914"  "0.001480103"  "0.001388550"  "0.001296997"
    "0.001205444"  "0.001113892"  "0.001037598"  "0.000961304"
    "0.000885010"  "0.000808716"  "0.000747681"  "0.000686646"
    "0.000625610"  "0.000579834"  "0.000534058"  "0.000473022"
    "0.000442505"  "0.000396729"  "0.000366211"  "0.000320435"
    "0.000289917"  "0.000259399"  "0.000244141"  "0.000213623"
    "0.000198364"  "0.000167847"  "0.000152588"  "0.000137329"
    "0.000122070"  "0.000106812"  "0.000106812"  "0.000091553"
    "0.000076294"  "0.000076294"  "0.000061035"  "0.000061035"
    "0.000045776"  "0.000045776"  "0.000030518"  "0.000030518"
    "0.000030518"  "0.000030518"  "0.000015259"  "0.000015259"
    "0.000015259"  "0.000015259"  "0.000015259"  "0.000015259"
    )))

; --- The computed tables -----------------------------------------------------

; The tables a decode reads, made the first time: a vector of the trees
; (words), |j|^(4/3) for j to 8206 (doubles), 2^(q/4) for q from -512 to
; 63 (doubles, q + 512 the index), the alias coefficients (cs 0 to 7, ca 8
; to 15), the long and short IMDCT cos tables, the four windows (36 each),
; the synthesis cos matrix (64 x 32), the window D, and intensity stereo's
; KL and KR by position 0 to 6 (doubles, KL at twice the position, KR
; after it, and a 0 at 14), and the pretab (words).
(def %tab ())
(def %cos-index (fn (_ n m) (int- n (int* m (int/ n m)))))

; 2 to the power N, exactly.
(def %two-to
  (fn (_ n)
    (if (int< n 0)
      ((fn (self k v) (if (int< n k) (self (int- k 1) (Float / v 2)) v)) 0 (Float from 1))
      ((fn (self k v) (if (int< k n) (self (int+ k 1) (Float * v 2)) v)) 0 (Float from 1)))))
(def %make-tables
  (fn (_)
    (do
      (def pi (Float pi))
      (def half (Float / (Float from 1) 2))
      ; cos(N pi / M) for N to 2M - 1.
      (def cosines
        (fn (_ m)
          (Vector from-list
            ((fn (self n acc) (if (int< n 0) acc (self (int- n 1) (pair (Float cos (Float / (Float * pi n) m)) acc))))
             (int- (int* 2 m) 1) ()))))
      (def fill
        (fn (_ b n f) ((fn (self i) (when (int< i n) (do (when (int= (int& i 511) 511) (Heap collect)) (%double! b i (f i)) (self (int+ i 1))))) 0) b))
      (def pow ((fn (_ e) (fill (%doubles 8207) 8207 (fn (_ j) (Float pow (Float from j) e)))) (Float / (Float from 4) 3)))
      (def quarters (Vector of (Float from 1) (Float sqrt (Float sqrt (Float from 2))) (Float sqrt (Float from 2)) (Float sqrt (Float sqrt (Float from 8)))))
      (def p2
          ((fn (self q acc)
             (if (int< q -512) acc
               (self (int- q 1) (pair (if (int< 59 q) (Float * (%two-to (int>> q 2)) (Vector ref (int& q 3) quarters)) (Float / (List ref 3 acc) 2)) acc))))
           63 ()))
      (def alias (%doubles 16))
      ((fn (self l k)
         (when (pair? l)
           ((fn (_ c)
              ((fn (_ s)
                 (%double! alias k (Float / (Float from 1) s))
                 (%double! alias (int+ k 8) (Float / c s)))
               (Float sqrt (Float + (Float from 1) (Float * c c)))))
            (Float from (first l)))
           (self (rest l) (int+ k 1))))
       %ci 0)
      (def c72 (cosines 72))
      (def c24 (cosines 24))
      (def c64 (cosines 64))
      (def long (fill (%doubles 648) 648 (fn (_ j) (Vector ref (%cos-index (int* (int+ (int* 2 (int/ j 18)) 19) (int+ (int* 2 (int- j (int* 18 (int/ j 18)))) 1)) 144) c72))))
      (def win
        (fill (%doubles 144) 144
          (fn (_ j)
            ((fn (_ r i)
               (def s36 (fn (_ i) (Float sin (Float * (Float / pi 36) (Float + i half)))))
               (def s12 (fn (_ i) (Float sin (Float * (Float / pi 12) (Float + i half)))))
               (match
                 ((int= r 0) (s36 i))
                 ((int= r 1) (match ((int< i 18) (s36 i)) ((int< i 24) (Float from 1)) ((int< i 30) (s12 (int- i 18))) (#t (Float from 0))))
                 ((int= r 2) (if (int< i 12) (s12 i) (Float from 0)))
                 (#t (match ((int< i 6) (Float from 0)) ((int< i 12) (s12 (int- i 6))) ((int< i 18) (Float from 1)) (#t (s36 i))))))
             (int/ j 36) (int- j (int* 36 (int/ j 36)))))))
      (def d (%doubles 512))
      ((fn (self l i) (when (pair? l) (do (%double! d i (Float from (first l))) (self (rest l) (int+ i 1))))) %d-window 0)
      (def ratios
          (List map (fn (_ p)
                      (if (int= p 6) (list (Float from 1) (Float from 0))
                        ((fn (_ r) (list (Float / r (Float + (Float from 1) r)) (Float / (Float from 1) (Float + (Float from 1) r))))
                         (Float tan (Float / (Float * pi p) 12)))))
                    (lit (0 1 2 3 4 5 6))))
        (Vector of (%wbuf %tree-cells) pow (%dbuf p2) alias long
                   (fill (%doubles 72) 72 (fn (_ j) (Vector ref (%cos-index (int* (int+ (int* 2 (int/ j 6)) 7) (int+ (int* 2 (int- j (int* 6 (int/ j 6)))) 1)) 48) c24)))
                   win
                   (fill (%doubles 2048) 2048 (fn (_ j) (Vector ref (%cos-index (int* (int+ 16 (int/ j 32)) (int+ (int* 2 (int- j (int* 32 (int/ j 32)))) 1)) 128) c64)))
                   d (%dbuf (List append (List fold (fn (_ acc kk) (List append acc kk)) () ratios) (list 0)))
                   (%wbuf %pretab)))))

(def %tables! (fn (_) (do (when (null? %tab) (set! %tab (%make-tables))) %tab)))

; --- The frames --------------------------------------------------------------

; The header at byte I of P: (LENGTH RATE-INDEX CHANNELS CRC? MODE EXT), or
; nil when no MPEG-1 Layer III frame starts there.
(def %header
  (fn (_ p i len)
    (if (int< len (int+ i 4)) ()
      ((fn (_ b1 b2 b3)
         (if (if (int= (%u8 p i) 255) (int= (int& b1 254) 250) #f)
           ((fn (_ br sr)
              (if (if (int< 0 br) (if (int< br 15) (int< sr 3) #f) #f)
                (list (int+ (int/ (int* 144000 (List ref br %kbps)) (List ref sr %rates)) (int& (int>> b2 1) 1))
                      sr (if (int= (int>> b3 6) 3) 1 2) (int= (int& b1 1) 0) (int>> b3 6) (int& (int>> b3 4) 3))
                ()))
            (int>> b2 4) (int& (int>> b2 2) 3))
           ()))
       (%u8 p (int+ i 1)) (%u8 p (int+ i 2)) (%u8 p (int+ i 3))))))

; Whether bytes I to I + 3 of P are a sync of any MPEG audio frame.
(def %sync? (fn (_ p i len) (if (int< (int+ i 3) len) (if (int= (%u8 p i) 255) (int= (int& (%u8 p (int+ i 1)) 224) 224) #f) #f)))

; Whether a sync at byte I of P heads a frame of another MPEG audio
; version or layer: no reserved version, layer, bit rate or rate.
(def %other-mpeg?
  (fn (_ p i)
    ((fn (_ b1 b2)
       (if (int= (int& (int>> b1 3) 3) 1) #f
         (if (int= (int& (int>> b1 1) 3) 0) #f
           (if (int= (int>> b2 4) 15) #f (not (int= (int& (int>> b2 2) 3) 3))))))
     (%u8 p (int+ i 1)) (%u8 p (int+ i 2)))))

(def %u32be (fn (_ p i) (int+ (int<< (%u8 p i) 24) (int+ (int<< (%u8 p (int+ i 1)) 16) (int+ (int<< (%u8 p (int+ i 2)) 8) (%u8 p (int+ i 3)))))))
(def %tag? (fn (_ p i s) ((fn (self k) (if (int< k 4) (if (int= (%u8 p (int+ i k)) (str-byte-ref s k)) (self (int+ k 1)) #f) #t)) 0)))

; Seven bits of each of the four bytes at I of P (ID3v2's sizes).
(def %syncsafe (fn (_ p i) (int+ (int<< (int& (%u8 p i) 127) 21) (int+ (int<< (int& (%u8 p (int+ i 1)) 127) 14) (int+ (int<< (int& (%u8 p (int+ i 2)) 127) 7) (int& (%u8 p (int+ i 3)) 127))))))

; The bytes I to END of P are S's.
(def %text?
  (fn (_ p i end s)
    (if (int= (int- end i) (str-byte-len s))
      ((fn (self k) (if (int< k (str-byte-len s)) (if (int= (%u8 p (int+ i k)) (str-byte-ref s k)) (self (int+ k 1)) #f) #t)) 0)
      #f)))

; The decimal digits I to END of P as an integer, nil for none or another
; byte.
(def %digits
  (fn (_ p i end)
    (if (int< i end)
      ((fn (self k v) (if (int< k end) ((fn (_ c) (if (if (int< 47 c) (int< c 58) #f) (self (int+ k 1) (int+ (int* v 10) (int- c 48))) ())) (%u8 p k)) v)) i 0)
      ())))

; The TXXX frames LOOPSTART, LOOPLENGTH and ROOT (ISO-8859-1 or UTF-8)
; of an ID3v2.3 or 2.4 tag at the start of the LEN bytes at P: (START
; LENGTH ROOT), each nil when the tag names none.  A 2.4 frame's size is
; seven bits a byte, a 2.3 one's eight; an extended header is skipped.
(def %notes
  (fn (_ p len)
    (if (if (int< 9 len) (if (int= (%u8 p 0) 73) (if (int= (%u8 p 1) 68) (int= (%u8 p 2) 51) #f) #f) #f)
      (do
        (def v4 (int= (%u8 p 3) 4))
        (def end (%min len (int+ 10 (%syncsafe p 6))))
        (def size (fn (_ i) (if v4 (%syncsafe p i) (%u32be p i))))
        (def first-frame (if (int= (int& (%u8 p 5) 64) 0) 10 (int+ 10 (if v4 (%syncsafe p 10) (int+ 4 (%u32be p 10))))))
        ((fn (self i acc)
           (if (if (int< (int+ i 10) (int+ end 1)) (not (int= (%u8 p i) 0)) #f)
             ((fn (_ fend)
                (if (if (%tag? p i "TXXX") (if (int< (int+ i 11) fend) (if (int= (%u8 p (int+ i 10)) 0) #t (int= (%u8 p (int+ i 10)) 3)) #f) #f)
                  ((fn (_ nul)
                     ((fn (_ val)
                        (self fend
                              (match
                                ((%text? p (int+ i 11) nul "LOOPSTART") (list val (List ref 1 acc) (List ref 2 acc)))
                                ((%text? p (int+ i 11) nul "LOOPLENGTH") (list (first acc) val (List ref 2 acc)))
                                ((%text? p (int+ i 11) nul "ROOT") (list (first acc) (List ref 1 acc) val))
                                (#t acc))))
                      (if (int< nul fend) (%digits p (int+ nul 1) ((fn (self k) (if (if (int< k fend) (not (int= (%u8 p k) 0)) #f) (self (int+ k 1)) k)) (int+ nul 1))) ())))
                   ((fn (self k) (if (if (int< k fend) (not (int= (%u8 p k) 0)) #f) (self (int+ k 1)) k)) (int+ i 11)))
                  (self fend acc)))
              (%min end (int+ (int+ i 10) (size (int+ i 4)))))
             acc))
         first-frame (list () () ())))
      (list () () ()))))

; Where the frames are in the LEN bytes at P: (OFFSETS COUNT RATE-INDEX
; CHANNELS START TOTAL), OFFSETS a buffer of the COUNT audio frames' byte
; offsets, START the frames to drop from the front and TOTAL the frames to
; keep.  A first frame holding a Xing or Info header is left out; its
; LAME tag names the encoder's delay and padding.
(def %frames
  (fn (_ p len)
    (def skip
      (if (if (int< 9 len) (if (int= (%u8 p 0) 73) (if (int= (%u8 p 1) 68) (int= (%u8 p 2) 51) #f) #f) #f)
        (int+ (int+ 10 (if (int= (int& (%u8 p 5) 16) 0) 0 10))
              (int+ (int<< (int& (%u8 p 6) 127) 21) (int+ (int<< (int& (%u8 p 7) 127) 14) (int+ (int<< (int& (%u8 p 8) 127) 7) (int& (%u8 p 9) 127)))))
        0))
    ; The first sync whose frame is followed by another sync, or ends the file.
    (def first-at
      ((fn (self i)
         (match
           ((int< len (int+ i 4)) (%fail "no MPEG audio frame"))
           ((%sync? p i len)
             ((fn (_ h)
                (match
                  ((null? h)
                    (if (%other-mpeg? p i)
                      (%fail "an MPEG version or layer other than MPEG-1 Layer III")
                      (self (int+ i 1))))
                  ((if (int< (int+ i (first h)) len) (%sync? p (int+ i (first h)) len) #t) i)
                  (#t (self (int+ i 1)))))
              (%header p i len)))
           (#t (self (int+ i 1)))))
       skip))
    (def h0 (%header p first-at len))
    (def sr (List ref 1 h0))
    (def ch (List ref 2 h0))
    (def offs
      ((fn (self i acc)
         (if (int< len (int+ i 4)) (List reverse acc)
           ((fn (_ h)
              (if (if (null? h) #f (if (int= (List ref 1 h) sr) (if (int= (List ref 2 h) ch) (not (int< len (int+ i (first h)))) #f) #f))
                (self (int+ i (first h)) (pair i acc))
                (self (int+ i 1) acc)))
            (%header p i len))))
       first-at ()))
    (def side (int+ 4 (int+ (if (List ref 3 h0) 2 0) (if (int= ch 1) 17 32))))
    (def x (int+ first-at side))
    (def xing? (if (int< (int+ x 8) len) (if (%tag? p x "Xing") #t (%tag? p x "Info")) #f))
    (def lame
      (if xing?
        ((fn (_ flags)
           ((fn (_ v)
              (if (if (int< (int+ v 24) len) (if (%tag? p v "LAME") #t (if (%tag? p v "Lavc") #t (if (%tag? p v "Lavf") #t (%tag? p v "audi")))) #f)
                (list (int+ (int<< (%u8 p (int+ v 21)) 4) (int>> (%u8 p (int+ v 22)) 4))
                      (int+ (int<< (int& (%u8 p (int+ v 22)) 15) 8) (%u8 p (int+ v 23))))
                ()))
            (int+ (int+ x 8) (int+ (if (int= (int& flags 1) 0) 0 4) (int+ (if (int= (int& flags 2) 0) 0 4) (int+ (if (int= (int& flags 4) 0) 0 100) (if (int= (int& flags 8) 0) 0 4)))))))
         (%u32be p (int+ x 4)))
        ()))
    (def audio (if xing? (rest offs) offs))
    (def n (List length audio))
    (def all (int* n 1152))
    (def start (if (null? lame) 0 (int+ (first lame) 529)))
    (def total
      (if (null? lame) all
        (%max 0 (%min (int- (int- all (first lame)) (List ref 1 lame)) (int- all start)))))
    (list (%wbuf audio) n sr ch start total)))

; --- A frame's granules ------------------------------------------------------

; A reader of bits from byte address P, from bit POS on: (take N) answers
; the next N bits, and (take -1) the bit it is at.
(def %reader
  (fn (_ p pos)
    (def cur (%words 1))
    (%word! cur 0 pos)
    (fn (_ n) (if (int< n 0) (%word cur 0) ((fn (_ v) (do (%word! cur 0 (int+ (%word cur 0) n)) v)) ((%kr 0) p (%word cur 0) n 0))))))

; The side information at byte address P for CH channels (section
; 2.4.1.7): (MAIN-DATA-BEGIN SCFSI GRANULES), SCFSI a list a channel of its
; four flags, GRANULES two lists a channel of 18 words: 0 part2_3_length,
; 1 big_values, 2 global_gain, 3 scalefac_compress, 4 window switching, 5
; block_type, 6 mixed_block_flag, 7 to 9 table_select, 10 to 12
; subblock_gain, 13 region0_count, 14 region1_count, 15 preflag, 16
; scalefac_scale, 17 count1table_select.
(def %side
  (fn (_ p ch)
    (def take (%reader p 0))
    (def mdb (take 9))
    (take (if (int= ch 1) 5 3))
    (def scfsi (List map (fn (_ c) (list (take 1) (take 1) (take 1) (take 1))) (if (int= ch 1) (lit (0)) (lit (0 1)))))
    (def granule
      (fn (_ c)
        (def v (%zeroed (%words 18)))
        (%word! v 0 (take 12))
        (%word! v 1 (take 9))
        (%word! v 2 (take 8))
        (%word! v 3 (take 4))
        (%word! v 4 (take 1))
        (if (int= (%word v 4) 1)
          (do (%word! v 5 (take 2))
              (%word! v 6 (take 1))
              (%word! v 7 (take 5))
              (%word! v 8 (take 5))
              (%word! v 10 (take 3))
              (%word! v 11 (take 3))
              (%word! v 12 (take 3))
              (%word! v 13 (if (if (int= (%word v 5) 2) (int= (%word v 6) 0) #f) 8 7))
              (%word! v 14 36))
          (do (%word! v 7 (take 5))
              (%word! v 8 (take 5))
              (%word! v 9 (take 5))
              (%word! v 13 (take 4))
              (%word! v 14 (take 3))))
        (%word! v 15 (take 1))
        (%word! v 16 (take 1))
        (%word! v 17 (take 1))
        v))
    (def chans (if (int= ch 1) (lit (0)) (lit (0 1))))
    (def gr0 (List map granule chans))
    (def gr1 (List map granule chans))
    (list mdb scfsi (list gr0 gr1))))

(def %short? (fn (_ gi) (if (int= (%word gi 4) 1) (int= (%word gi 5) 2) #f)))
(def %mixed? (fn (_ gi) (if (%short? gi) (int= (%word gi 6) 1) #f)))

; Fields 1 and 2 of a list.
(def %second (fn (_ l) (first (rest l))))
(def %third (fn (_ l) (first (rest (rest l)))))

; A channel's scalefactors (section 2.4.2.7) read by TAKE: (LONG SHORT),
; words of 22 long bands' and of 13 short bands' three windows' (band S
; window W at 3 S + W).  In granule 1 a long block reuses granule 0's
; (PREV) for each group of bands its SCFSI flag names.
(def %scalefactors
  (fn (_ take gi scfsi gr prev)
    (def sl (List ref (%word gi 3) %slens))
    (def s1 (first sl))
    (def s2 (%second sl))
    (def long (%zeroed (%words 22)))
    (def short (%zeroed (%words 39)))
    (if (%short? gi)
      (do (when (%mixed? gi)
            ((fn (self s) (when (int< s 8) (do (%word! long s (take s1)) (self (int+ s 1))))) 0))
          ((fn (self s)
             (when (int< s 12)
               ((fn (self2 w) (when (int< w 3) (do (%word! short (int+ (int* 3 s) w) (take (if (int< s 6) s1 s2))) (self2 (int+ w 1))))) 0)
               (self (int+ s 1))))
           (if (%mixed? gi) 3 0)))
      ((fn (self g lo l)
         (when (pair? l)
           ((fn (_ hi reuse?)
              ((fn (self2 s)
                 (when (int< s hi)
                   (%word! long s (if reuse? (%word prev s) (take (if (int< g 2) s1 s2))))
                   (self2 (int+ s 1))))
               lo)
              (self (int+ g 1) hi (rest l)))
            (first l)
            (if (int= gr 1) (int= (List ref g scfsi) 1) #f))))
       0 0 (lit (6 11 16 21))))
    (list long short)))

; The segments of a channel's 576 values in Huffman order, each a band of
; a long block or one window of a short block's band: a list of (END BAND
; WINDOW), WINDOW -1 for a long band, with LONG and SHORT the bands'
; starts.
(def %segments
  (fn (_ gi long short)
    (if (%short? gi)
      ((fn (_ head s0)
         ((fn (self s at acc)
            (if (int< s 13)
              ((fn (_ width)
                 (self (int+ s 1) (int+ at (int* 3 width))
                       (pair (list (int+ at (int* 3 width)) s 2) (pair (list (int+ at (int* 2 width)) s 1) (pair (list (int+ at width) s 0) acc)))))
               (int- (%word short (int+ s 1)) (%word short s)))
              (List append head (List reverse acc))))
          s0 (int* 3 (%word short s0)) ()))
       (if (%mixed? gi) ((fn (self s acc) (if (int< s 8) (self (int+ s 1) (pair (list (%word long (int+ s 1)) s -1) acc)) (List reverse acc))) 0 ()) ())
       (if (%mixed? gi) 3 0))
      ((fn (self s acc) (if (int< s 22) (self (int+ s 1) (pair (list (%word long (int+ s 1)) s -1) acc)) (List reverse acc))) 0 ()))))

; Where segment SEG's gain, 2^(Q/4) (section 2.4.3.4.7), is in the table
; of them, Q -512 to 63 at 0 to 575; one below is taken as -512.  GI is
; the side information, SF the scalefactors, PRETAB the preemphasis words.
(def %gain
  (fn (_ gi sf seg pretab)
    (def mult (int* 2 (int+ 1 (%word gi 16))))
    (def s (%second seg))
    (def w (%third seg))
    (def q
      (if (int< w 0)
        (int- (int- (%word gi 2) 210) (int* mult (int+ (%word (first sf) s) (int* (%word gi 15) (%word pretab s)))))
        (int- (int- (int- (%word gi 2) 210) (int* 8 (%word gi (int+ 10 w))))
              (int* mult (if (int< s 12) (%word (%second sf) (int+ (int* 3 s) w)) 0)))))
    (%max (int+ q 512) 0)))

; The stereo segments of a granule (section 2.4.3.4.9): (ENDS MODES KL KR)
; buffers for the stereo kernel, from the left channel's segments SEGS
; (MIXED? when they start with long bands of a short block).  With
; intensity stereo IS?, and SAME? when both channels' blocks are alike, a
; band of the right channel (values RVALS, scalefactors RSF) above its
; last nonzero line, whose position (its scalefactor, the band below's for
; the last band) is not 7, is intensity coded, with KL and KR from
; RATIOS; a long band of a mixed block only when the short windows are
; zero.  The other bands are middle/side when MS? is set.
(def %stereo-segments
  (fn (_ segs mixed? ms? is? rvals rsf same? ratios)
    (def nonzero?
      (fn (_ lo hi) ((fn (self i) (if (int< i hi) (if (int= (%word rvals i) 0) (self (int+ i 1)) #t) #f)) lo)))
    ; The first band past the last one with a nonzero line, of window W
    ; (-1 the long bands).
    (def bound
      (fn (_ w)
        ((fn (self l at found)
           (if (null? l) found
             (self (rest l) (first (first l))
                   (if (int= (%third (first l)) w)
                     (if (nonzero? at (first (first l))) (int+ (%second (first l)) 1) found)
                     found))))
         segs 0 (if (int< w 0) 0 (if mixed? 3 0)))))
    (def bounds (if is? (List map bound (lit (0 1 2 -1))) (lit (0 0 0 0))))
    (def floor (if mixed? 3 0))
    (def short-any? (not (null? (List filter (fn (_ b) (int< floor b)) (List take 3 bounds)))))
    (def mode
      (fn (_ seg)
        (def s (%second seg))
        (def w (%third seg))
        (def pos
          (if (int< w 0)
            (%word (first rsf) (if (int= s 21) 20 s))
            (%word (%second rsf) (int+ (int* 3 (if (int= s 12) 11 s)) w))))
        (if (if is? (if same? (if (int< pos 7)
                                (if (int< w 0)
                                  (if short-any? #f (not (int< s (List ref 3 bounds))))
                                  (not (int< s (List ref w bounds))))
                                #f) #f) #f)
          (pair 2 pos)
          (pair (if ms? 1 0) 0))))
    (def modes (List map mode segs))
    (list (%wbuf (List map first segs))
          (%wbuf (List map first modes))
          (%gather ratios (List map (fn (_ m) (if (int= (first m) 2) (int* 2 (rest m)) 14)) modes))
          (%gather ratios (List map (fn (_ m) (if (int= (first m) 2) (int+ (int* 2 (rest m)) 1) 14)) modes)))))

; The LEN bytes at P decoded: (RATE FRAMES PCM).
(def %run
  (fn (_ p len)
    (guard (_ ()) (%jit!))
    (def fr (%frames p len))
    (def offs (first fr))
    (def n (List ref 1 fr))
    (def ri (List ref 2 fr))
    (def ch (List ref 3 fr))
    (def start (List ref 4 fr))
    (def total (List ref 5 fr))
    (when (int= n 0) (%fail "no audio frames"))
    (def tb (%tables!))
    (def p2 (Vector ref 2 tb))
    (def alias-at (%addr (Vector ref 3 tb)))
    (def ratios (Vector ref 9 tb))
    (def pretab (Vector ref 10 tb))
    (def bands (List ref ri %bands))
    (def long (%wbuf (first bands)))
    (def short (%wbuf (%second bands)))
    (def info (Vector from-list %table-info))
    ; The main data of every frame, one after another, and where each
    ; frame's starts.
    (def md-at (%words (int+ n 1)))
    (def md-len
      ((fn (self f at)
         (if (int< f n)
           ((fn (_ h)
              (%word! md-at f at)
              (self (int+ f 1) (int+ at (int- (first h) (int+ 4 (int+ (if (List ref 3 h) 2 0) (if (int= ch 1) 17 32)))))))
            (%header p (%word offs f) len))
           at))
       0 0))
    (def md (%zeroed (str-make (int+ md-len 64))))
    ((fn (self f)
       (when (int< f n)
         ((fn (_ h o)
            ((fn (_ skip)
               (mem-copy (%at (str->ptr md) (%word md-at f)) (%at p (int+ o skip)) (int- (first h) skip)))
             (int+ 4 (int+ (if (List ref 3 h) 2 0) (if (int= ch 1) 17 32)))))
          (%header p (%word offs f) len) (%word offs f))
         (self (int+ f 1))))
     0)
    (def mdp (%addr md))
    (def work (%doubles 36))
    (def zero (%bits 0))
    ; A channel's buffers and the blocks of the kernels that read them,
    ; made once: 0 values, 1 XR, 2 XO (reordered), 3 the IMDCT's stored
    ; halves, 4 the IMDCT's output, 5 V, 6 V's start, 7 the 576 samples,
    ; 8 to 11 the requantize, reorder, IMDCT and synthesis blocks.  A
    ; granule sets only its own words of them.
    (def channel
      (fn (_ c)
        (def vals (%words 576))
        (def xr (%doubles 576))
        (def xo (%doubles 576))
        (def store (%zeroed (%doubles 576)))
        (def tbuf (%doubles 576))
        (def vbuf (%zeroed (%doubles 1024)))
        (def voff (%zeroed (%words 1)))
        (def obuf (%doubles 576))
        (def rq (%words 8))
        (%word! rq 0 (%addr vals))
        (%word! rq 1 (%addr xr))
        (%word! rq 2 (%addr (Vector ref 1 tb)))
        (def ro (%words 8))
        (%word! ro 0 (%addr xr))
        (%word! ro 1 (%addr xo))
        (def ib (%words 9))
        (%word! ib 0 (%addr xo))
        (%word! ib 1 (%addr store))
        (%word! ib 2 (%addr tbuf))
        (%word! ib 3 (%addr (Vector ref 4 tb)))
        (%word! ib 4 (%addr (Vector ref 5 tb)))
        (%word! ib 5 (%addr (Vector ref 6 tb)))
        (%word! ib 8 (%addr work))
        (def sb (%words 6))
        (%word! sb 0 (%addr tbuf))
        (%word! sb 1 (%addr vbuf))
        (%word! sb 2 (%addr voff))
        (%word! sb 3 (%addr (Vector ref 7 tb)))
        (%word! sb 4 (%addr (Vector ref 8 tb)))
        (%word! sb 5 (%addr obuf))
        (Vector of vals xr xo store tbuf vbuf voff obuf rq ro ib sb)))
    (def chv (Vector from-list (List map channel (if (int= ch 1) (lit (0)) (lit (0 1))))))
    (def hb (%zeroed (%words 16)))
    (%word! hb 0 (%addr (Vector ref 0 tb)))
    (%word! hb 11 mdp)
    (def pcm (str-make (int+ (int* 2 total) 1)))
    (def ob (%words 8))
    (%word! ob 0 (%addr (Vector ref 7 (Vector ref 0 chv))))
    (%word! ob 1 (%addr (Vector ref 7 (Vector ref (int- ch 1) chv))))
    (%word! ob 2 ch)
    (%word! ob 3 (%addr pcm))
    (%word! ob 5 start)
    (%word! ob 6 (int+ start total))
    (def sc (%bits (if (int= ch 1) 32768 16384)))
    (def h (%bits (Float / (Float from 1) (Float sqrt (Float from 2)))))
    ; Granule 0's scalefactors when there are none to reuse.
    (def no-sf (list (%zeroed (%words 22)) (%zeroed (%words 39))))
    ; One channel (its buffers CV) of a granule (side information GI,
    ; scalefactors SF), Huffman values from bit POS when OK?: the values,
    ; requantized into XR, Huffman order.  Answers the segments.
    (def channel!
      (fn (_ cv gi pos sf ok?)
        (def vb (Vector ref 0 cv))
        (if ok?
          (do (def bigend (%min 576 (int* 2 (%word gi 1))))
              (def r1 (if (int= (%word gi 4) 1) 36 (%word long (int+ (%word gi 13) 1))))
              (def r2 (if (int= (%word gi 4) 1) 576 (%word long (%min 22 (int+ (int+ (%word gi 13) (%word gi 14)) 2)))))
              (%word! hb 1 (%addr vb))
              (%word! hb 2 bigend)
              (%word! hb 3 r1)
              (%word! hb 4 r2)
              ((fn (self k)
                 (when (int< k 3)
                   ((fn (_ t) (%word! hb (int+ 5 k) (first t)) (%word! hb (int+ 8 k) (%second t)))
                    (Vector ref (%word gi (int+ 7 k)) info))
                   (self (int+ k 1))))
               0)
              (def after ((%kr 1) (%addr hb) pos 0 0 0 0 0 0 0))
              (%word! hb 12 (int+ (%word hb 15) (%word gi 0)))
              (%word! hb 13 (int- (first (Vector ref (int+ 32 (%word gi 17)) info)) 1))
              ((%kr 2) (%addr hb) after bigend 0 0 0 0))
          (mem-set (str->ptr vb) 0 (int* 576 %word-size)))
        (def segs (%segments gi long short))
        (def rq (Vector ref 8 cv))
        (def ends (%wbuf (List map first segs)))
        (def gains (%gather p2 (List map (fn (_ s) (%gain gi sf s pretab)) segs)))
        (%word! rq 3 (%addr ends))
        (%word! rq 4 (%addr gains))
        ((%kr 3) (%addr rq) 0 0 (%word ends 0))
        segs))
    ; A channel (its buffers CV) of a granule from Huffman order to 576
    ; samples.
    (def synth!
      (fn (_ cv gi segs)
        (def rsegs
          (if (%short? gi)
            (List append
              (if (%mixed? gi) (list (list 36 0 1 0)) ())
              ((fn (self l acc)
                 (if (null? l) (List reverse acc)
                   ((fn (_ s) (self (rest l) (pair (list (first s) (int* 3 (%word short (%second s))) 3 (%third s)) acc)))
                    (first l))))
               (List filter (fn (_ s) (int< -1 (%third s))) segs) ()))
            (list (list 576 0 1 0))))
        (def ro (Vector ref 9 cv))
        (def e (%wbuf (List map first rsegs)))
        (def bases (%wbuf (List map %second rsegs)))
        (def strides (%wbuf (List map %third rsegs)))
        (def offsets (%wbuf (List map (fn (_ s) (first (rest (rest (rest s))))) rsegs)))
        (%word! ro 2 (%addr e))
        (%word! ro 3 (%addr bases))
        (%word! ro 4 (%addr strides))
        (%word! ro 5 (%addr offsets))
        ((%kr 5) (%addr ro) 0 0 (%word e 0) 0)
        (def nlong (if (%short? gi) (if (%mixed? gi) 2 0) 32))
        ((%kr 6) (%addr (Vector ref 2 cv)) alias-at nlong 1 0 0 0 0)
        (def ib (Vector ref 10 cv))
        (%word! ib 6 (if (int= (%word gi 4) 1) (%word gi 5) 0))
        (%word! ib 7 nlong)
        ((%kr 7) (%addr ib) 0 0 0 0 0 zero)
        ((%kr 8) (%addr (Vector ref 11 cv)) 0 0 0 0 zero (%word (Vector ref 6 cv) 0))))
    ((fn (self f)
       (when (int< f n)
         (when (int= (int& f 15) 0) (Heap collect))
         (def o (%word offs f))
         (def hd (%header p o len))
         (def si (%side (%at p (int+ o (if (List ref 3 hd) 6 4))) ch))
         (def begin (int- (%word md-at f) (first si)))
         (def ms? (if (int= (List ref 4 hd) 1) (int= (int& (List ref 5 hd) 2) 2) #f))
         (def is? (if (int= (List ref 4 hd) 1) (int= (int& (List ref 5 hd) 1) 1) #f))
         (def ok? (not (int< begin 0)))
         ((fn (self2 gr pos prev)
            (when (int< gr 2)
              (def gis (List ref gr (%third si)))
              ; Each channel: (SF SEGS), and the bit its successor starts at.
              (def done
                ((fn (self3 l c pos acc)
                   (if (null? l) (List reverse acc)
                     ((fn (_ gi)
                        (def take (%reader mdp pos))
                        (def sf (if ok? (%scalefactors take gi (List ref c (%second si)) gr (if (null? prev) (first no-sf) (first (first (List ref c prev))))) no-sf))
                        (%word! hb 15 pos)
                        (def segs (channel! (Vector ref c chv) gi (take -1) sf ok?))
                        (self3 (rest l) (int+ c 1) (int+ pos (%word gi 0)) (pair (list sf segs) acc)))
                      (first l))))
                 gis 0 pos ()))
              (when (int= ch 2)
                (when (if ms? #t is?)
                  ((fn (_ ss)
                     (def stb (%words 6))
                     (%word! stb 0 (%addr (Vector ref 1 (Vector ref 0 chv))))
                     (%word! stb 1 (%addr (Vector ref 1 (Vector ref 1 chv))))
                     (%word! stb 2 (%addr (first ss)))
                     (%word! stb 3 (%addr (%second ss)))
                     (%word! stb 4 (%addr (%third ss)))
                     (%word! stb 5 (%addr (first (rest (rest (rest ss))))))
                     ((%kr 4) (%addr stb) 0 0 (%word (first ss) 0) h 0 zero zero))
                   (%stereo-segments (%second (first done)) (%mixed? (first gis)) ms? is? (Vector ref 0 (Vector ref 1 chv)) (first (%second done))
                                     (if (eq? (%short? (first gis)) (%short? (%second gis))) (eq? (%mixed? (first gis)) (%mixed? (%second gis))) #f)
                                     ratios))))
              ((fn (self3 l c) (when (pair? l) (do (synth! (Vector ref c chv) (first l) (%second (List ref c done))) (self3 (rest l) (int+ c 1))))) gis 0)
              (%word! ob 4 (int* 576 (int+ (int* 2 f) gr)))
              ((%kr 9) (%addr ob) 0 sc 0 0)
              (self2 (int+ gr 1) (List fold (fn (_ a gi) (int+ a (%word gi 0))) pos gis) done)))
          0 (int* 8 (%max begin 0)) ())
         (self (int+ f 1))))
     0)
    (Heap collect)
    (list (List ref ri %rates) total pcm)))

; --- The kernels' trial ------------------------------------------------------

(def %wvalues (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%word b i) acc)))) (int- n 1) ())))
(def %dvalues (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (ptr-ref-word (str->ptr b) (int* i 8)) acc)))) (int- n 1) ())))
(def %bytes-of (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%u8 (str->ptr b) i) acc)))) (int- n 1) ())))

; Every kernel of K run on bytes made from SEED, and what each wrote.
(def %trial
  (fn (_ k seed)
    (def kr (fn (_ i) (Vector ref i k)))
    (def tb (%tables!))
    (def info (Vector from-list %table-info))
    (def src (%zeroed (str-make 1025)))
    ((fn (self i x) (when (int< i 512) (do ((fn (_ v) (mem-set (%at (str->ptr src) i) v 1)) (int& (int>> x 7) 255)) (self (int+ i 1) (int& (int+ (int* x 1103515245) seed) 2147483647)))))
     0 seed)
    (def p (%addr src))
    (def reads (list ((kr 0) p 5 13 0) ((kr 0) p 1000 20 0)))
    (def vals (%zeroed (%words 576)))
    (def hb (%zeroed (%words 16)))
    (%word! hb 0 (%addr (Vector ref 0 tb)))
    (%word! hb 1 (%addr vals))
    (%word! hb 2 40)
    (%word! hb 3 10)
    (%word! hb 4 24)
    (%word! hb 5 (first (Vector ref 1 info)))
    (%word! hb 6 (first (Vector ref 16 info)))
    (%word! hb 7 (first (Vector ref 24 info)))
    (%word! hb 9 1)
    (%word! hb 10 4)
    (%word! hb 11 p)
    (def pos1 ((kr 1) (%addr hb) 3 0 0 0 0 0 0 0))
    (%word! hb 12 (int+ pos1 160))
    (%word! hb 13 (int- (first (Vector ref 32 info)) 1))
    (def pos2 ((kr 2) (%addr hb) pos1 40 0 0 0 0))
    (def requant
      (fn (_ out gains)
        (def rq (%words 8))
        (def ends (%wbuf (lit (4 100 300 576))))
        (%word! rq 0 (%addr vals))
        (%word! rq 1 (%addr out))
        (%word! rq 2 (%addr (Vector ref 1 tb)))
        (%word! rq 3 (%addr ends))
        (%word! rq 4 (%addr (%dbuf gains)))
        ((kr 3) (%addr rq) 0 0 4)
        out))
    (def half (Float / (Float from 1) 2))
    (def l (requant (%doubles 576) (list half 1 2 (Float / (Float from 1) 4))))
    (def r (requant (%doubles 576) (list 1 half 3 1)))
    (def stb (%words 6))
    (def ends (%wbuf (lit (10 30 576))))
    (%word! stb 0 (%addr l))
    (%word! stb 1 (%addr r))
    (%word! stb 2 (%addr ends))
    (%word! stb 3 (%addr (%wbuf (lit (1 2 0)))))
    (%word! stb 4 (%addr (%dbuf (list 0 (Float / (Float from 3) 4) 0))))
    (%word! stb 5 (%addr (%dbuf (list 0 (Float / (Float from 1) 4) 0))))
    ((kr 4) (%addr stb) 0 0 10 (%bits (Float / (Float from 1) (Float sqrt (Float from 2)))) 0 (%bits 0) (%bits 0))
    (def xo (%doubles 576))
    (def ro (%words 6))
    (def rends (%wbuf (lit (36 48 60 72 576))))
    (%word! ro 0 (%addr l))
    (%word! ro 1 (%addr xo))
    (%word! ro 2 (%addr rends))
    (%word! ro 3 (%addr (%wbuf (lit (0 36 36 36 72)))))
    (%word! ro 4 (%addr (%wbuf (lit (1 3 3 3 1)))))
    (%word! ro 5 (%addr (%wbuf (lit (0 0 1 2 0)))))
    ((kr 5) (%addr ro) 0 0 36 0)
    ((kr 6) (%addr xo) (%addr (Vector ref 3 tb)) 32 1 0 0 0 0)
    (def store (%zeroed (%doubles 576)))
    (def tbuf (%zeroed (%doubles 576)))
    (def ib (%words 9))
    (%word! ib 0 (%addr xo))
    (%word! ib 1 (%addr store))
    (%word! ib 2 (%addr tbuf))
    (%word! ib 3 (%addr (Vector ref 4 tb)))
    (%word! ib 4 (%addr (Vector ref 5 tb)))
    (%word! ib 5 (%addr (Vector ref 6 tb)))
    (%word! ib 6 1)
    (%word! ib 7 31)
    (%word! ib 8 (%addr (%doubles 36)))
    ((kr 7) (%addr ib) 30 0 0 0 0 (%bits 0))
    (def vbuf (%zeroed (%doubles 1024)))
    (def off (%zeroed (%words 1)))
    (def out (%zeroed (%doubles 576)))
    (def sb (%words 6))
    (%word! sb 0 (%addr xo))
    (%word! sb 1 (%addr vbuf))
    (%word! sb 2 (%addr off))
    (%word! sb 3 (%addr (Vector ref 7 tb)))
    (%word! sb 4 (%addr (Vector ref 8 tb)))
    (%word! sb 5 (%addr out))
    ((kr 8) (%addr sb) 16 0 0 0 (%bits 0) 0)
    (def pcm (%zeroed (str-make 1153)))
    (def ob (%words 8))
    (%word! ob 0 (%addr out))
    (%word! ob 1 (%addr tbuf))
    (%word! ob 2 2)
    (%word! ob 3 (%addr pcm))
    (%word! ob 4 0)
    (%word! ob 5 512)
    (%word! ob 6 576)
    ((kr 9) (%addr ob) 0 (%bits 1000) 0 0)
    (list reads pos1 pos2 (%word hb 14) (%wvalues vals 48) (%dvalues l 40) (%dvalues r 40)
          (%dvalues xo 80) (%dvalues tbuf 36) (%dvalues store 36) (%word off 0) (List drop 512 (%dvalues out 576))
          (%bytes-of pcm 128))))

(def %agrees?
  (fn (_ engine) (equal? (%trial (Vector from-list %pure) 12345) (%trial (Vector from-list engine) 12345))))

(def %entry ())

; The compiled kernels, built and adopted the first time a stream is
; read, where the toolchain has a backend and they agree.
(def %jit!
  (fn (_)
    (when (null? %entry)
      (set! %entry
        (Compiled make-on-demand (lit mp3) %pure
          (fn (_)
            (import x/tool/word-form-jit)
            ((prim-ref (lit word-form) (lit jit-make)) %forms %agrees?))
          (fn (_ ks) (set! %k (Vector from-list ks))))))
    ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %entry)))

; --- Writing -----------------------------------------------------------------
;
; A sound is written as one channel of MPEG-1 Layer III at a constant bit
; rate, the decoder's steps run backwards: the polyphase analysis
; filterbank (section 2.4.3.2 of Layer I's, 32 subbands of 32 samples a
; slot, its window C the synthesis window D over 32), each subband's
; odd samples negated in its odd slots, an MDCT a subband of 36 samples,
; long blocks only, and the alias butterflies turned the other way.  Each
; granule's 576 lines are quantized with one global gain and no
; scalefactors, |x|^(3/4) over the step rounded as the ISO reference
; encoder rounds it (nint(v - 0.0946)); the gain is the least that fits
; the granule's bits, found by halving.  The big values are coded in three
; regions, each with the table that costs fewest bits, and the fours of
; 0s and 1s after them with count1's table A or B, whichever is fewer.
; A granule may take more bits than its share from the bit reservoir,
; what earlier frames left unused, up to 511 bytes back.
;
; The first frame is an Info header (Xing's, for a constant bit rate) with
; a LAME tag naming this encoder, its delay and its padding, so that a
; decoder that reads them gives back exactly the frames written.  A loop
; and a root note go before it in an ID3v2.4 tag, as TXXX frames
; LOOPSTART, LOOPLENGTH and ROOT, which decode reads back.

; N bits of V written from bit POS of the zeroed bytes at O, the most
; significant first.
(def %wput-form
  (lit (fn (self o pos v n)
    (if (< 0 n)
      (do (if (= (& (>> v (- n 1)) 1) 1)
            (%mem-byte-set-at! o (>> pos 3) (+ (& (%mem-byte-ref-at o (>> pos 3)) 255) (>> 128 (& pos 7))))
            0)
          (self o (+ pos 1) v (- n 1)))
      pos))))

; Samples I to N of the signed 16-bit little-endian bytes at S as doubles
; at D, each over 32768.
(def %eload-form
  (lit (fn (self s d i n)
    (if (< i n)
      (do (f-set! d i (f/ (i->f (- (+ (& (%mem-byte-ref-at s (+ i i)) 255) (<< (& (%mem-byte-ref-at s (+ (+ i i) 1)) 255) 8))
                                   (if (< 127 (& (%mem-byte-ref-at s (+ (+ i i) 1)) 255)) 65536 0)))
                          (i->f 32768)))
          (self s d (+ i 1) n))
      0))))

; A granule's 18 slots of the analysis filterbank into OUT, subband K's
; samples at 18K: slot T takes the 32 samples of SIG from BASE + 32T, X[I]
; the sample BASE + 32T + 31 - I.  PH 0 sums Y[I], the sum over J of
; C[I + 64J] X[I + 64J]; PH 1 each subband, the sum over I of
; M[64K + I] Y[I], negated when K and T are both odd.
(def %analysis-form
  (lit (fn (self sig base c m y out t i j acc k ph)
    (if (< t 18)
      (if (= ph 0)
        (if (< i 64)
          (if (< j 8)
            (self sig base c m y out t i (+ j 1)
                  (f+ acc (f* (f-ref c (+ i (* 64 j))) (f-ref sig (- (+ base (+ (* 32 t) 31)) (+ i (* 64 j))))))
                  k 0)
            (do (f-set! y i acc) (self sig base c m y out t (+ i 1) 0 (i->f 0) k 0)))
          (self sig base c m y out t 0 0 (i->f 0) 0 1))
        (if (< k 32)
          (if (< i 64)
            (self sig base c m y out t (+ i 1) j (f+ acc (f* (f-ref m (+ (* k 64) i)) (f-ref y i))) k 1)
            (do (f-set! out (+ (* k 18) t) (if (= (& (& k t) 1) 1) (f- (i->f 0) acc) acc))
                (self sig base c m y out t 0 j (i->f 0) (+ k 1) 1)))
          (self sig base c m y out (+ t 1) 0 0 (i->f 0) 0 0)))
      0))))

; Each subband K's 18 lines into OUT: the MDCT of its last granule's 18
; samples (PREV) and this one's (CUR), windowed by WIN, the cosines CS at
; 18I + M (the IMDCT's own), times SC.
(def %mdct-form
  (lit (fn (self prev cur cs win out sc k m i acc)
    (if (< k 32)
      (if (< m 18)
        (if (< i 36)
          (self prev cur cs win out sc k m (+ i 1)
                (f+ acc (f* (f* (f-ref win i) (if (< i 18) (f-ref prev (+ (* k 18) i)) (f-ref cur (+ (* k 18) (- i 18)))))
                            (f-ref cs (+ (* i 18) m)))))
          (do (f-set! out (+ (* k 18) m) (f* acc sc))
              (self prev cur cs win out sc k (+ m 1) 0 (i->f 0))))
        (self prev cur cs win out sc (+ k 1) 0 0 (i->f 0)))
      0))))

; The alias butterflies between subbands SB - 1 and SB, turned the other
; way from the decoder's: LO and HI, lines 18SB - 1 - I and 18SB + I, to
; LO cs + HI ca and HI cs - LO ca (A holds cs 0 to 7, ca 8 to 15).  PH 0
; reads the pair, 1 writes it.
(def %ealias-form
  (lit (fn (self x a sb i lo hi ph)
    (if (< sb 32)
      (if (< i 8)
        (if (= ph 0)
          (self x a sb i (f-ref x (- (- (* 18 sb) 1) i)) (f-ref x (+ (* 18 sb) i)) 1)
          (do (f-set! x (- (- (* 18 sb) 1) i) (f+ (f* lo (f-ref a i)) (f* hi (f-ref a (+ i 8)))))
              (f-set! x (+ (* 18 sb) i) (f- (f* hi (f-ref a i)) (f* lo (f-ref a (+ i 8)))))
              (self x a sb (+ i 1) lo hi 0)))
        (self x a (+ sb 1) 0 lo hi 0))
      0))))

; |X[I]|^(3/4) into X34, as the square root of |X[I]| times its fourth
; root.  PH 0 takes |X[I]| as A.
(def %pow34-form
  (lit (fn (self x x34 i a ph)
    (if (< i 576)
      (if (= ph 0)
        (self x x34 i (if (f< (f-ref x i) (i->f 0)) (f- (i->f 0) (f-ref x i)) (f-ref x i)) 1)
        (do (f-set! x34 i (f* (f-sqrt a) (f-sqrt (f-sqrt a))))
            (self x x34 (+ i 1) a 0)))
      0))))

; Each line's quantized magnitude into IX: X34[I] times INVS[G] (the step
; for global gain G, to the power -3/4) plus ADJ, rounded down, 8207 for
; any past what count's tables code.  Answers the largest.  PH 0 takes
; the value as V.
(def %quant-form
  (lit (fn (self x34 ix invs g adj i mx v ph)
    (if (< i 576)
      (if (= ph 0)
        (self x34 ix invs g adj i mx (f+ (f* (f-ref x34 i) (f-ref invs g)) adj) 1)
        (do (%mem-set-at! ix i (if (f< v (i->f 8207)) (f->i v) 8207))
            (self x34 ix invs g adj (+ i 1) (if (< mx (%mem-ref-at ix i)) (%mem-ref-at ix i) mx) v 0)))
      mx))))

; Where IX's values end (to OUT 0): back from I over pairs of 0s; then,
; answered, where the big values end: back over fours of 0s and 1s.
(def %ends-form
  (lit (fn (self ix i ph out)
    (if (= ph 0)
      (if (< 1 i)
        (if (= (%mem-ref-at ix (- i 1)) 0)
          (if (= (%mem-ref-at ix (- i 2)) 0)
            (self ix (- i 2) 0 out)
            (do (%mem-set-at! out 0 i) (self ix i 1 out)))
          (do (%mem-set-at! out 0 i) (self ix i 1 out)))
        (do (%mem-set-at! out 0 i) (self ix i 1 out)))
      (if (< 3 i)
        (if (< 1 (%mem-ref-at ix (- i 1))) i
          (if (< 1 (%mem-ref-at ix (- i 2))) i
            (if (< 1 (%mem-ref-at ix (- i 3))) i
              (if (< 1 (%mem-ref-at ix (- i 4))) i
                (self ix (- i 4) 1 out)))))
        i)))))

; The bits each table 0 to 31 codes the pairs of IX from I to HI in, added
; into OUT: the codeword (LENS at 256T + 16X + Y, X and Y held to 15), the
; linbits of a value of 15 or more (TI 2T + 1), and a sign for each value
; not 0; 2^30 for a table whose largest value (TI 2T) is under the pair's.
; X and Y are the pair at I.
(def %rbits-form
  (lit (fn (self ix lens ti out i hi t x y)
    (if (< i hi)
      (if (< t 32)
        (do (if (< (%mem-ref-at out t) 1073741824)
              (if (< (%mem-ref-at ti (+ t t)) (if (< x y) y x))
                (%mem-set-at! out t 1073741824)
                (%mem-set-at! out t
                  (+ (%mem-ref-at out t)
                     (+ (%mem-ref-at lens (+ (* t 256) (+ (* (if (< x 15) x 15) 16) (if (< y 15) y 15))))
                        (+ (if (< 14 x) (%mem-ref-at ti (+ (+ t t) 1)) 0)
                           (+ (if (< 14 y) (%mem-ref-at ti (+ (+ t t) 1)) 0)
                              (+ (if (< 0 x) 1 0) (if (< 0 y) 1 0))))))))
              0)
            (self ix lens ti out i hi (+ t 1) x y))
        (self ix lens ti out (+ i 2) hi 0 (%mem-ref-at ix (+ i 2)) (%mem-ref-at ix (+ i 3))))
      0))))

; The bits the fours of IX from I to HI take in count1's table A (to OUT
; 0) and B (OUT 1): the codeword of the four's bits (LENS at 8192 and
; 8448) and a sign for each 1.
(def %c1bits-form
  (lit (fn (self ix lens out i hi)
    (if (< i hi)
      (do (%mem-set-at! out 0
            (+ (%mem-ref-at out 0)
               (+ (%mem-ref-at lens (+ 8192 (+ (* 8 (%mem-ref-at ix i)) (+ (* 4 (%mem-ref-at ix (+ i 1))) (+ (* 2 (%mem-ref-at ix (+ i 2))) (%mem-ref-at ix (+ i 3)))))))
                  (+ (+ (%mem-ref-at ix i) (%mem-ref-at ix (+ i 1))) (+ (%mem-ref-at ix (+ i 2)) (%mem-ref-at ix (+ i 3)))))))
          (%mem-set-at! out 1
            (+ (%mem-ref-at out 1)
               (+ (%mem-ref-at lens (+ 8448 (+ (* 8 (%mem-ref-at ix i)) (+ (* 4 (%mem-ref-at ix (+ i 1))) (+ (* 2 (%mem-ref-at ix (+ i 2))) (%mem-ref-at ix (+ i 3)))))))
                  (+ (+ (%mem-ref-at ix i) (%mem-ref-at ix (+ i 1))) (+ (%mem-ref-at ix (+ i 2)) (%mem-ref-at ix (+ i 3)))))))
          (self ix lens out (+ i 4) hi))
      0))))

; The pairs of IX from I to HI written from bit POS of the zeroed bytes at
; O in table T with LB linbits (section 2.4.2.7): the codeword (CODES and
; LENS at 256T + 16X + Y), X's linbits and sign, Y's linbits and sign,
; each sign 1 for a line of X below 0.  V and N are bits being written,
; PH what comes after them.  Answers the bit after.
(def %wbig-form
  (lit (fn (self ix x codes lens o pos i hi t lb v n ph)
    (if (< 0 n)
      (do (if (= (& (>> v (- n 1)) 1) 1)
            (%mem-byte-set-at! o (>> pos 3) (+ (& (%mem-byte-ref-at o (>> pos 3)) 255) (>> 128 (& pos 7))))
            0)
          (self ix x codes lens o (+ pos 1) i hi t lb v (- n 1) ph))
      (match
        ((= ph 0)
          (if (< i hi)
            (self ix x codes lens o pos i hi t lb
                  (%mem-ref-at codes (+ (* t 256) (+ (* (if (< (%mem-ref-at ix i) 15) (%mem-ref-at ix i) 15) 16) (if (< (%mem-ref-at ix (+ i 1)) 15) (%mem-ref-at ix (+ i 1)) 15))))
                  (%mem-ref-at lens (+ (* t 256) (+ (* (if (< (%mem-ref-at ix i) 15) (%mem-ref-at ix i) 15) 16) (if (< (%mem-ref-at ix (+ i 1)) 15) (%mem-ref-at ix (+ i 1)) 15))))
                  1)
            pos))
        ((= ph 1)
          (self ix x codes lens o pos i hi t lb (- (%mem-ref-at ix i) 15) (if (< 14 (%mem-ref-at ix i)) lb 0) 2))
        ((= ph 2)
          (self ix x codes lens o pos i hi t lb (if (f< (f-ref x i) (i->f 0)) 1 0) (if (< 0 (%mem-ref-at ix i)) 1 0) 3))
        ((= ph 3)
          (self ix x codes lens o pos i hi t lb (- (%mem-ref-at ix (+ i 1)) 15) (if (< 14 (%mem-ref-at ix (+ i 1))) lb 0) 4))
        (#t
          (self ix x codes lens o pos (+ i 2) hi t lb
                (if (f< (f-ref x (+ i 1)) (i->f 0)) 1 0) (if (< 0 (%mem-ref-at ix (+ i 1))) 1 0) 0)))))))

; The fours of IX from I to HI written from bit POS of the zeroed bytes at
; O in count1's table at TAB (256 times 32 or 33): the codeword of the
; four's bits, then a sign for each 1 (K counts them).  V, N and PH as for
; %wbig-form.  Answers the bit after.
(def %wc1-form
  (lit (fn (self ix x codes lens tab o pos i hi k v n ph)
    (if (< 0 n)
      (do (if (= (& (>> v (- n 1)) 1) 1)
            (%mem-byte-set-at! o (>> pos 3) (+ (& (%mem-byte-ref-at o (>> pos 3)) 255) (>> 128 (& pos 7))))
            0)
          (self ix x codes lens tab o (+ pos 1) i hi k v (- n 1) ph))
      (if (= ph 0)
        (if (< i hi)
          (self ix x codes lens tab o pos i hi 0
                (%mem-ref-at codes (+ tab (+ (* 8 (%mem-ref-at ix i)) (+ (* 4 (%mem-ref-at ix (+ i 1))) (+ (* 2 (%mem-ref-at ix (+ i 2))) (%mem-ref-at ix (+ i 3)))))))
                (%mem-ref-at lens (+ tab (+ (* 8 (%mem-ref-at ix i)) (+ (* 4 (%mem-ref-at ix (+ i 1))) (+ (* 2 (%mem-ref-at ix (+ i 2))) (%mem-ref-at ix (+ i 3)))))))
                1)
          pos)
        (if (< k 4)
          (self ix x codes lens tab o pos i hi (+ k 1)
                (if (f< (f-ref x (+ i k)) (i->f 0)) 1 0) (if (< 0 (%mem-ref-at ix (+ i k))) 1 0) 1)
          (self ix x codes lens tab o pos (+ i 4) hi 0 0 0 0)))))))

; The CRC-16 the LAME tag uses (polynomial 0x8005, reflected: 0xA001) of
; bytes I to N of P from C, J the bit of the byte at hand (-1 to take it
; in).  An exclusive or is A + B - 2(A & B).
(def %crc16-form
  (lit (fn (self p i n c j)
    (if (< i n)
      (if (< j 0)
        (self p i n
              (- (+ c (& (%mem-byte-ref-at p i) 255)) (* 2 (& c (& (%mem-byte-ref-at p i) 255))))
              0)
        (if (< j 8)
          (self p i n
                (if (= (& c 1) 1)
                  (- (+ (>> c 1) 40961) (* 2 (& (>> c 1) 40961)))
                  (>> c 1))
                (+ j 1))
          (self p (+ i 1) n c (- 0 1))))
      c))))

(def %eforms
  (list %wput-form %eload-form %analysis-form %mdct-form %ealias-form %pow34-form %quant-form
        %ends-form %rbits-form %c1bits-form %wbig-form %wc1-form %crc16-form))
(def %epure ())
(def %ek ())
(def %ekr (fn (_ i) (Vector ref i %ek)))
(def %eentry ())

; --- The writing tables --------------------------------------------------------

; Where bit B leads from cell PT of the trees CELLS: its jump, taken again
; from the cell it lands on while the jump is 250 or more.
(def %follow
  (fn (self cells pt b)
    ((fn (_ j) (if (int< j 250) (int+ pt j) (self cells (int+ pt j) b)))
     (if (int= b 1) (int& (%word cells pt) 255) (int>> (%word cells pt) 8)))))

; Each table's codewords and their lengths, read off the decoder's trees:
; words at 256T + 16X + Y for the pair X, Y of table T, and at 256T + V
; for count1's four bits V (T 32 and 33); tables 17 to 23 and 25 to 31
; share 16's and 24's tree.  Answers (LENS CODES TI), TI each table's
; largest value and linbits as words (-1 for tables 4 and 14, which the
; standard leaves out).
(def %huffman
  (fn (_ cells)
    (def lens (%zeroed (%words 8704)))
    (def codes (%zeroed (%words 8704)))
    (def walk
      (fn (self t pt code len)
        ((fn (_ c)
           (if (int= (int>> c 8) 0)
             ((fn (_ at) (%word! lens at len) (%word! codes at code))
              (int+ (int* t 256) (if (int< t 32) (int+ (int* (int& (int>> c 4) 15) 16) (int& c 15)) (int& c 15))))
             (do (self t (%follow cells pt 0) (int* 2 code) (int+ len 1))
                 (self t (%follow cells pt 1) (int+ (int* 2 code) 1) (int+ len 1)))))
         (%word cells pt))))
    (List for-each
      (fn (_ t) ((fn (_ start) (when (int< 0 start) (walk t (int- start 1) 0 0))) (first (List ref t %table-info))))
      (lit (1 2 3 5 6 7 8 9 10 11 12 13 15 16 24 32 33)))
    (List for-each
      (fn (_ t)
        ((fn (_ from)
           (mem-copy (%at (str->ptr lens) (int* (int* t 256) %word-size)) (%at (str->ptr lens) (int* (int* from 256) %word-size)) (int* 256 %word-size))
           (mem-copy (%at (str->ptr codes) (int* (int* t 256) %word-size)) (%at (str->ptr codes) (int* (int* from 256) %word-size)) (int* 256 %word-size)))
         (if (int< t 24) 16 24)))
      (lit (17 18 19 20 21 22 23 25 26 27 28 29 30 31)))
    ; A table's largest value: the largest X of a pair it codes, or with
    ; linbits, 15 plus the most they hold.
    (def largest
      (fn (_ t)
        ((fn (self x) (if (int< x 0) -1 (if ((fn (inner y) (if (int< y 0) #f (if (int< 0 (%word lens (int+ (int* t 256) (int+ (int* x 16) y)))) #t (inner (int- y 1))))) 15) x (self (int- x 1)))))
         15)))
    (def ti
      (%wbuf
        (List flat-map
          (fn (_ t)
            ((fn (_ lb)
               (list (match ((int= t 0) 0) ((int< 0 lb) (int+ 14 (int<< 1 lb))) (#t (largest t))) lb))
             (List ref 1 (List ref t %table-info))))
          ((fn (self t acc) (if (int< t 0) acc (self (int- t 1) (pair t acc)))) 31 ()))))
    (list lens codes ti)))

; The tables writing reads, made the first time: the analysis window C
; (doubles), the analysis matrix M (64K + I, cos((2K + 1)(I - 16) pi / 64),
; doubles), each global gain's step to the power -3/4 (2^(-3(G - 210)/16),
; doubles), and %huffman's three.
(def %etab ())
(def %etables!
  (fn (_)
    (when (null? %etab)
      (set! %etab
        (do
          (def pi (Float pi))
          (def cw (%doubles 512))
          ((fn (self l i) (when (pair? l) (do (%double! cw i (Float / (Float from (first l)) 32)) (self (rest l) (int+ i 1))))) %d-window 0)
          (def c64 (Vector from-list ((fn (self n acc) (if (int< n 0) acc (self (int- n 1) (pair (Float cos (Float / (Float * pi n) 64)) acc)))) 127 ())))
          (def mm (%doubles 2048))
          ((fn (self j)
             (when (int< j 2048)
               (%double! mm j (Vector ref (%cos-index (int+ 1024 (int* (int+ (int* 2 (int>> j 6)) 1) (int- (int& j 63) 16))) 128) c64))
               (self (int+ j 1))))
           0)
          (Heap collect)
          (def invs (%doubles 256))
          ((fn (self g)
             (when (int< g 256)
               (%double! invs g (Float pow (Float from 2) (Float / (Float from (int* -3 (int- g 210))) 16)))
               (self (int+ g 1))))
           0)
          (def h (%huffman (Vector ref 0 (%tables!))))
          (Heap collect)
          (Vector of cw mm invs (first h) (List ref 1 h) (List ref 2 h)))))
    %etab))

; --- The kernels' trial (writing) ------------------------------------------------

; Every writing kernel of K run on values made from SEED, and what each
; wrote.
(def %etrial
  (fn (_ k seed)
    (def kr (fn (_ i) (Vector ref i k)))
    (def tb (%tables!))
    (def et (%etables!))
    (def src (%zeroed (str-make 2401)))
    ((fn (self i x) (when (int< i 2400) (do (mem-set (%at (str->ptr src) i) (int& (int>> x 7) 255) 1) (self (int+ i 1) (int& (int+ (int* x 1103515245) seed) 2147483647)))))
     0 seed)
    (def o (%zeroed (str-make 129)))
    (def put-end ((kr 0) (%addr o) 3 46341 17))
    (def sig (%zeroed (%doubles 1200)))
    ((kr 1) (%addr src) (%addr sig) 0 1200)
    (def y (%doubles 64))
    (def sub (%doubles 576))
    ((kr 2) (%addr sig) 520 (%addr (Vector ref 0 et)) (%addr (Vector ref 1 et)) (%addr y) (%addr sub) 0 0 0 (%bits 0) 0 0)
    (def xr (%doubles 576))
    ((kr 3) (%addr sub) (%addr sub) (%addr (Vector ref 4 tb)) (%addr (Vector ref 6 tb)) (%addr xr) (%bits %mdct-scale) 0 0 0 (%bits 0))
    ((kr 4) (%addr xr) (%addr (Vector ref 3 tb)) 1 0 (%bits 0) (%bits 0) 0)
    (def x34 (%doubles 576))
    ((kr 5) (%addr xr) (%addr x34) 0 (%bits 0) 0)
    (def ix (%zeroed (%words 580)))
    (def mx ((kr 6) (%addr x34) (%addr ix) (%addr (Vector ref 2 et)) 170 %adj 0 0 (%bits 0) 0))
    (def endw (%words 1))
    (def bv2 ((kr 7) (%addr ix) 576 0 (%addr endw)))
    (def tbits (%zeroed (%words 32)))
    ((kr 8) (%addr ix) (%addr (Vector ref 3 et)) (%addr (Vector ref 5 et)) (%addr tbits) 0 bv2 0 (%word ix 0) (%word ix 1))
    (def c1 (%zeroed (%words 2)))
    ((kr 9) (%addr ix) (%addr (Vector ref 3 et)) (%addr c1) bv2 (%word endw 0))
    (def w (%zeroed (str-make 2049)))
    (def p1 ((kr 10) (%addr ix) (%addr xr) (%addr (Vector ref 4 et)) (%addr (Vector ref 3 et)) (%addr w) 5 0 bv2 23 5 0 0 0))
    (def p2 ((kr 11) (%addr ix) (%addr xr) (%addr (Vector ref 4 et)) (%addr (Vector ref 3 et)) 8192 (%addr w) p1 bv2 (%word endw 0) 0 0 0 0))
    (def crc ((kr 12) (%addr src) 0 200 0 -1))
    (list put-end (%bytes-of o 8) (%dvalues sig 40) (%dvalues sub 576) (%dvalues xr 576) (%dvalues x34 64) mx (%wvalues ix 576)
          bv2 (%word endw 0) (%wvalues tbits 32) (%wvalues c1 2) p1 p2 (%bytes-of w 256) crc)))

(def %eagrees?
  (fn (_ engine) (equal? (%etrial (Vector from-list %epure) 12345) (%etrial (Vector from-list engine) 12345))))

; The writing kernels: compiled the first time a sound is written, where
; the toolchain has a backend and they agree; pure where it has none.
(def %ewriting!
  (fn (_)
    (when (null? %epure)
      (set! %epure (List map word-form-pure %eforms))
      (set! %ek (Vector from-list %epure)))
    (guard (_ ())
      (when (null? %eentry)
        (set! %eentry
          (Compiled make-on-demand (lit mp3-encode) %epure
            (fn (_)
              (import x/tool/word-form-jit)
              ((prim-ref (lit word-form) (lit jit-make)) %eforms %eagrees?))
            (fn (_ ks) (set! %ek (Vector from-list ks))))))
      ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %eentry))))

; --- The encoder ---------------------------------------------------------------

; The MDCT's factor, 2/18: the decoder's IMDCT sums without one, and its
; windowed halves overlapped give back the samples at that factor.
(def %mdct-scale (Float / (Float from 1) 9))

; The rounding the ISO reference encoder adds before cutting to an
; integer: nint(v - 0.0946) is v + 0.4054 rounded down.
(def %adj (%bits (Float from "0.4054")))

; The samples this encoder's transform lags by, besides the decoder's
; 529: the LAME tag's delay.  Measured: an impulse at frame 10000, decoded
; by FFmpeg with no delay cut, peaks at 11057.
(def %delay 528)

; The bits the pairs of IX from LO to HI take in the table that takes
; fewest: (TABLE . BITS), (0 . 0) when there are none.
(def %region-best
  (fn (_ s lo hi)
    (if (int< lo hi)
      (do
        (def et (Vector ref 1 s))
        (def ix (Vector ref 7 s))
        (def tbits (Vector ref 8 s))
        (mem-set (str->ptr tbits) 0 (int* 32 %word-size))
        ((%ekr 8) (%addr ix) (%addr (Vector ref 3 et)) (%addr (Vector ref 5 et)) (%addr tbits) lo hi 0 (%word ix lo) (%word ix (int+ lo 1)))
        ((fn (self t best bb)
           (if (int< t 32)
             ((fn (_ b) (if (int< b bb) (self (int+ t 1) t b) (self (int+ t 1) best bb))) (%word tbits t))
             (pair best bb)))
         0 0 1073741824))
      (pair 0 0))))

; The bits a granule takes at global gain G, -1 when a line is past what
; the tables code; the layout found goes to S 13: 0 where the big values
; end, 1 where the values end, 2 and 3 region0_count and region1_count, 4
; and 5 where regions 0 and 1 end, 6 to 8 their tables, 9 count1's table
; (0 A, 1 B), 10 the bits, 11 G.  The regions split the big values' bands
; in thirds.
(def %count
  (fn (_ s g)
    (def et (Vector ref 1 s))
    (def ix (Vector ref 7 s))
    (def mx ((%ekr 6) (%addr (Vector ref 6 s)) (%addr ix) (%addr (Vector ref 2 et)) g %adj 0 0 (%bits 0) 0))
    (if (int< 8206 mx) -1
      (do
        (def endw (Vector ref 11 s))
        (def bv2 ((%ekr 7) (%addr ix) 576 0 (%addr endw)))
        (def end (%word endw 0))
        (def bands (Vector ref 12 s))
        (def nb ((fn (self b) (if (if (int< b 22) (int< (Vector ref b bands) bv2) #f) (self (int+ b 1)) b)) 0))
        (def third (int/ (int+ nb 2) 3))
        (def r0c (%max 0 (%min 15 (int- third 1))))
        (def r1c (%max 0 (%min 7 (int- third 1))))
        (def r0end (%min bv2 (Vector ref (%min 22 (int+ r0c 1)) bands)))
        (def r1end (%min bv2 (Vector ref (%min 22 (int+ (int+ r0c r1c) 2)) bands)))
        (def a (%region-best s 0 r0end))
        (def b (%region-best s r0end r1end))
        (def c (%region-best s r1end bv2))
        (def c1 (Vector ref 9 s))
        (%word! c1 0 0)
        (%word! c1 1 0)
        ((%ekr 9) (%addr ix) (%addr (Vector ref 3 et)) (%addr c1) bv2 end)
        (def c1b (%word c1 1))
        (def c1sel (if (int< c1b (%word c1 0)) 1 0))
        (def bits (int+ (int+ (rest a) (rest b)) (int+ (rest c) (if (int= c1sel 1) c1b (%word c1 0)))))
        (def lay (Vector ref 13 s))
        (List for-each (fn (_ iv) (%word! lay (first iv) (rest iv)))
          (list (pair 0 bv2) (pair 1 end) (pair 2 r0c) (pair 3 r1c) (pair 4 r0end) (pair 5 r1end)
                (pair 6 (first a)) (pair 7 (first b)) (pair 8 (first c)) (pair 9 c1sel) (pair 10 bits) (pair 11 g)))
        bits))))

; The least global gain whose granule fits BUDGET bits, found by halving
; (a coarser gain never takes more), its layout left at S 13.
(def %search!
  (fn (_ s budget)
    (def fits (fn (_ g) ((fn (_ b) (if (int< b 0) #f (not (int< budget b)))) (%count s g))))
    (def g ((fn (self lo hi) (if (int< lo hi) ((fn (_ mid) (if (fits mid) (self lo mid) (self (int+ mid 1) hi))) (int>> (int+ lo hi) 1)) lo)) 0 255))
    (%count s g)
    g))

; The granule of 576 samples from BASE of the signal: analysed into S 5
; and |x|^(3/4) into S 6.
(def %analyse!
  (fn (_ s base)
    (def tb (Vector ref 0 s))
    (def et (Vector ref 1 s))
    (def sub (Vector ref 3 s))
    (def prev (Vector ref 4 s))
    (def xr (Vector ref 5 s))
    ((%ekr 2) (%addr (Vector ref 2 s)) base (%addr (Vector ref 0 et)) (%addr (Vector ref 1 et)) (%addr (Vector ref 10 s)) (%addr sub) 0 0 0 (%bits 0) 0 0)
    ((%ekr 3) (%addr prev) (%addr sub) (%addr (Vector ref 4 tb)) (%addr (Vector ref 6 tb)) (%addr xr) (%bits %mdct-scale) 0 0 0 (%bits 0))
    (mem-copy (str->ptr prev) (str->ptr sub) (int* 576 8))
    ((%ekr 4) (%addr xr) (%addr (Vector ref 3 tb)) 1 0 (%bits 0) (%bits 0) 0)
    ((%ekr 5) (%addr xr) (%addr (Vector ref 6 s)) 0 (%bits 0) 0)))

; The granule S 13 lays out written from bit POS of the main data MD:
; the three regions, then the fours.  Answers the bit after.
(def %write-granule!
  (fn (_ s md pos)
    (def et (Vector ref 1 s))
    (def ix (Vector ref 7 s))
    (def xr (Vector ref 5 s))
    (def lay (Vector ref 13 s))
    (def big
      (fn (_ pos lo hi t)
        (if (int< lo hi)
          ((%ekr 10) (%addr ix) (%addr xr) (%addr (Vector ref 4 et)) (%addr (Vector ref 3 et)) (%addr md) pos lo hi t (List ref 1 (List ref t %table-info)) 0 0 0)
          pos)))
    (def p1 (big pos 0 (%word lay 4) (%word lay 6)))
    (def p2 (big p1 (%word lay 4) (%word lay 5) (%word lay 7)))
    (def p3 (big p2 (%word lay 5) (%word lay 0) (%word lay 8)))
    ((%ekr 11) (%addr ix) (%addr xr) (%addr (Vector ref 4 et)) (%addr (Vector ref 3 et)) (int* 256 (int+ 32 (%word lay 9))) (%addr md) p3 (%word lay 0) (%word lay 1) 0 0 0 0)))

; A granule's side information (section 2.4.1.7, one channel, long
; blocks, no scalefactors) from bit POS of O.  Answers the bit after.
(def %put-side!
  (fn (_ o pos lay)
    (List fold (fn (_ p vn) ((%ekr 0) (%addr o) p (first vn) (rest vn))) pos
      (list (pair (%word lay 10) 12) (pair (int>> (%word lay 0) 1) 9) (pair (%word lay 11) 8) (pair 0 4) (pair 0 1)
            (pair (%word lay 6) 5) (pair (%word lay 7) 5) (pair (%word lay 8) 5)
            (pair (%word lay 2) 4) (pair (%word lay 3) 3) (pair 0 1) (pair 0 1) (pair (%word lay 9) 1)))))

; The ID3v2.4 tag holding LOOP and ROOT as TXXX frames (ISO-8859-1):
; (BUF . LEN), LEN 0 when both are nil.
(def %id3
  (fn (_ loop root)
    (def notes
      (List append
        (if (null? loop) ()
          (list (pair "LOOPSTART" (Str8 str (first loop))) (pair "LOOPLENGTH" (Str8 str (int- (List ref 1 loop) (first loop))))))
        (if (null? root) () (list (pair "ROOT" (Str8 str root))))))
    (if (null? notes) (pair "" 0)
      (do
        (def sizes (List map (fn (_ n) (int+ 2 (int+ (str-byte-len (first n)) (str-byte-len (rest n))))) notes))
        (def total (List fold (fn (_ a sz) (int+ a (int+ 10 sz))) 0 sizes))
        (def b (%zeroed (str-make (int+ 11 total))))
        (def p (str->ptr b))
        (def put-text! (fn (_ at s) (mem-copy (%at p at) (str->ptr s) (str-byte-len s)) (int+ at (str-byte-len s))))
        (def put-size! (fn (_ at n) ((fn (self k) (when (int< k 4) (do (mem-set (%at p (int+ at k)) (int& (int>> n (int* 7 (int- 3 k))) 127) 1) (self (int+ k 1))))) 0)))
        (put-text! 0 "ID3")
        (mem-set (%at p 3) 4 1)
        (put-size! 6 total)
        (List fold
          (fn (_ at nz)
            (def n (first nz))
            (put-text! at "TXXX")
            (put-size! (int+ at 4) (rest nz))
            (put-text! (int+ (int+ at 11) (int+ (str-byte-len (first n)) 1)) (rest n))
            (put-text! (int+ at 11) (first n))
            (int+ at (int+ 10 (rest nz))))
          10 (List map (fn (_ i) (pair (List ref i notes) (List ref i sizes))) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair i acc)))) (int- (List length notes) 1) ())))
        (pair b (int+ 10 total))))))

(def %be32!
  (fn (_ p at v)
    ((fn (self k) (when (int< k 4) (do (mem-set (%at p (int+ at k)) (int& (int>> v (int* 8 (int- 3 k))) 255) 1) (self (int+ k 1))))) 0)))

; The Info frame at AT of OUT, LEN bytes for N audio frames and BYTES
; bytes from it to the file's end: Xing's header with the frames, bytes,
; a table of contents (a constant rate: entry I is 256I / 100) and no
; quality, then the LAME tag (revision 0, a constant rate, KBPS, DELAY and
; PAD) with the CRC-16 of the audio frames and, last, of the frame before
; the CRC.
(def %info!
  (fn (_ out at len n bytes kbps hdr delay pad music-crc)
    (def p (%at (str->ptr out) at))
    (List for-each (fn (_ iv) (mem-set (%at p (first iv)) (rest iv) 1))
      (list (pair 0 255) (pair 1 251) (pair 2 (first hdr)) (pair 3 (rest hdr))))
    (mem-copy (%at p 21) (str->ptr "Info") 4)
    (%be32! p 25 15)
    (%be32! p 29 n)
    (%be32! p 33 bytes)
    ((fn (self i) (when (int< i 100) (do (mem-set (%at p (int+ 37 i)) (int/ (int* 256 i) 100) 1) (self (int+ i 1))))) 0)
    (def lame 141)
    (mem-copy (%at p lame) (str->ptr "audio/mp3") 9)
    (mem-set (%at p (int+ lame 9)) 1 1)
    (mem-set (%at p (int+ lame 20)) (%min kbps 255) 1)
    (mem-set (%at p (int+ lame 21)) (int>> delay 4) 1)
    (mem-set (%at p (int+ lame 22)) (int+ (int<< (int& delay 15) 4) (int>> pad 8)) 1)
    (mem-set (%at p (int+ lame 23)) (int& pad 255) 1)
    (%be32! p (int+ lame 28) bytes)
    (mem-set (%at p (int+ lame 32)) (int>> music-crc 8) 1)
    (mem-set (%at p (int+ lame 33)) (int& music-crc 255) 1)
    ((fn (_ c) (mem-set (%at p (int+ lame 34)) (int>> c 8) 1) (mem-set (%at p (int+ lame 35)) (int& c 255) 1))
     ((%ekr 12) (ptr->int p) 0 (int+ lame 34) 0 -1))))

; The file for FRAMES frames at RATE of the 16-bit PCM in buffer PCM, with
; LOOP and ROOT, at KBPS: (BUF 0 LEN).
(def %encode
  (fn (_ rate frames pcm loop root kbps)
    (%ewriting!)
    (def tb (%tables!))
    (def et (%etables!))
    (def ri ((fn (self i l) (if (int= (first l) rate) i (self (int+ i 1) (rest l)))) 0 %rates))
    (def bi ((fn (self i l) (if (int= (first l) kbps) i (self (int+ i 1) (rest l)))) 0 %kbps))
    (def n (int/ (int+ (int+ frames (int+ %delay 529)) 1151) 1152))
    (def pad (int- (int- (int* n 1152) %delay) frames))
    ; Each frame's length: 144000 KBPS / RATE bytes, and a padding byte
    ; whenever the remainders add up past RATE.
    (def whole (int/ (int* 144000 kbps) rate))
    (def rem (int- (int* 144000 kbps) (int* whole rate)))
    (def flen (%words n))
    ((fn (self f acc) (when (int< f n) ((fn (_ a) (%word! flen f (if (int< a rate) whole (int+ whole 1))) (self (int+ f 1) (if (int< a rate) a (int- a rate)))) (int+ acc rem)))) 0 0)
    (def tag (%id3 loop root))
    (def taglen (rest tag))
    ; The Info frame's bit rate: the stream's, or the least whose frame
    ; holds Xing's header and the LAME tag (177 bytes) where the stream's
    ; does not.
    (def ibi ((fn (self i l) (if (if (int< i bi) #f (not (int< (int/ (int* 144000 (first l)) rate) 177))) i (self (int+ i 1) (rest l)))) 0 %kbps))
    (def ilen (int/ (int* 144000 (List ref ibi %kbps)) rate))
    (def at0 (int+ taglen ilen))
    (def total ((fn (self f a) (if (int< f n) (self (int+ f 1) (int+ a (%word flen f))) a)) 0 at0))
    (def out (%zeroed (str-make (int+ total 1))))
    (mem-copy (str->ptr out) (str->ptr (first tag)) taglen)
    (def md (%zeroed (str-make (int+ total 1))))
    (def sig (%zeroed (%doubles (int+ (int* n 1152) 1024))))
    ((%ekr 1) (%addr pcm) (int+ (%addr sig) (int* 512 8)) 0 frames)
    (def s
      (Vector of tb et sig (%doubles 576) (%zeroed (%doubles 576)) (%doubles 576) (%doubles 576) (%zeroed (%words 580))
                 (%words 32) (%words 2) (%doubles 64) (%words 1) (Vector from-list (first (List ref ri %bands))) (%zeroed (%words 12))))
    (def lay (Vector ref 13 s))
    (def b2 (fn (_ pad?) (int+ (int<< bi 4) (int+ (int<< ri 2) (if pad? 2 0)))))
    ((fn (self f at pp e)
       (when (int< f n)
         (when (int= (int& f 15) 0) (Heap collect))
         (def len (%word flen f))
         (def payload (int- len 21))
         (def e2 (%max e (int- pp 511)))
         (def r (int- pp e2))
         (def avail (int* 8 (int+ payload r)))
         (def mean (int* 4 payload))
         (def o (%at (str->ptr out) at))
         (mem-set o 255 1)
         (mem-set (%at o 1) 251 1)
         (mem-set (%at o 2) (b2 (int< whole len)) 1)
         (mem-set (%at o 3) 192 1)
         (def side (int+ 32 (int* 8 at)))
         (def sp ((%ekr 0) (%addr out) side r 9))
         (def sp2 ((%ekr 0) (%addr out) sp 0 9))
         (def start (int* 8 e2))
         (%analyse! s (int+ 512 (int* 1152 f)))
         (%search! s (%min 4095 (int+ mean (int* 8 r))))
         (def p1 (%write-granule! s md start))
         (unless (int= (int- p1 start) (%word lay 10)) (%fail "a granule's bits miscounted"))
         (def sp3 (%put-side! out sp2 lay))
         (%analyse! s (int+ 512 (int+ (int* 1152 f) 576)))
         (%search! s (%min 4095 (int- avail (int- p1 start))))
         (def p2 (%write-granule! s md p1))
         (unless (int= (int- p2 p1) (%word lay 10)) (%fail "a granule's bits miscounted"))
         (%put-side! out sp3 lay)
         (self (int+ f 1) (int+ at len) (int+ pp payload) (int>> (int+ p2 7) 3))))
     0 at0 0 0)
    ; Each frame's share of the main data, once every frame's is written.
    ((fn (self f at pp)
       (when (int< f n)
         (mem-copy (%at (str->ptr out) (int+ at 21)) (%at (str->ptr md) pp) (int- (%word flen f) 21))
         (self (int+ f 1) (int+ at (%word flen f)) (int+ pp (int- (%word flen f) 21)))))
     0 at0 0)
    (def music-crc ((%ekr 12) (int+ (%addr out) at0) 0 (int- total at0) 0 -1))
    (%info! out taglen ilen n (int- total taglen) kbps (pair (int+ (int<< ibi 4) (int<< ri 2)) 192) %delay pad music-crc)
    (Heap collect)
    (list out 0 total)))

(def-class Mp3 ()
  (doc "MPEG-1 Layer III files read and written in pure x-lang: any bit rate at 32, 44.1 or 48 kHz, one or two channels, long, short and mixed blocks, middle/side and intensity stereo, read as one channel of signed 16-bit samples for x/audio/mixer, as (Wav decode) answers; encode writes one channel at a constant bit rate."
    (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"fffb14c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\")) (Mp3 format (first r) 0 (List ref 2 r)))" "(48000 1 1152)")
    (see decode encode))
  (static
    (method format (self (param s STRING "Bytes holding an MP3 file")
                         . (param span INTEGER "START, then LENGTH: which bytes of s; default all of s"))
      (doc "The file's frames a second, channels, and frames a channel, from the frame headers and any Xing or Info header's LAME tag, without decoding. Give LENGTH for a file held in a buffer: s's own length is measured to its first NUL, and an MP3 file has many. Raises a label 'value when the bytes are not MPEG-1 Layer III."
        (returns LIST "(RATE CHANNELS FRAMES)")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"fffb14c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\")) (Mp3 format (first r) 0 (List ref 2 r)))" "(48000 1 1152)"))
      (def sp (%span s span))
      (def fr (%frames (%at (str->ptr s) (first sp)) (first (rest sp))))
      (list (List ref (List ref 2 fr) %rates) (List ref 3 fr) (List ref 5 fr)))
    (method decode (self (param s STRING "Bytes holding an MP3 file")
                         . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "The sound as one channel: each frame the mean of its channels times 32768, rounded down and held to -32768 to 32767, signed, little-endian, the form (Mixer sample!) takes, cut to the encoder's delay and padding when a LAME tag names them. The loop is (START END) from an ID3v2 tag's TXXX frames LOOPSTART and LOOPLENGTH, and the root note its TXXX frame ROOT, as (Mp3 encode) writes them; either is nil when the file has none, or one that does not fit the sound. Raises a label 'value naming what is wrong with a file that is not MPEG-1 Layer III."
        (returns LIST "(RATE FRAMES PCM LOOP ROOT): PCM a buffer of FRAMES x 2 bytes, LOOP (START END) or nil, ROOT 0 to 127 or nil")
        (example "(guard (e (Err label e)) (Mp3 decode \"not a frame at all, too short\"))" "'value"))
      (def sp (%span s span))
      (def p (%at (str->ptr s) (first sp)))
      (def r (%run p (first (rest sp))))
      (def notes (%notes p (first (rest sp))))
      (def start (first notes))
      (def span2 (List ref 1 notes))
      (def root (List ref 2 notes))
      (list (first r) (List ref 1 r) (List ref 2 r)
            (if (if (number? start) (if (number? span2) (if (int< 0 span2) (not (int< (List ref 1 r) (int+ start span2))) #f) #f) #f) (list start (int+ start span2)) ())
            (if (if (number? root) (int< root 128) #f) root ())))
    (method encode (self (param rate INTEGER "Frames a second: 32000, 44100 or 48000")
                         (param frames INTEGER "How many frames")
                         (param pcm STRING "A buffer of FRAMES x 2 bytes: one channel of signed 16-bit little-endian samples")
                         (param loop LIST "(START END), END past the loop's last frame, or nil")
                         (param root ANY "The MIDI note the sound is at, 0 to 127, or nil")
                         . (param opts SYMBOL "'bitrate KBPS, a Layer III rate from 32 to 320 (default 96)"))
      (doc "An MPEG-1 Layer III file holding the sound decode answers: one channel at a constant bit rate, long blocks, one global gain a granule the least that fits its bits, the bit reservoir carrying what a granule leaves to the next, after an Info frame whose LAME tag names the encoder's delay and padding, so that decode gives back exactly FRAMES frames.  A loop or root note goes in an ID3v2.4 tag as TXXX frames LOOPSTART, LOOPLENGTH and ROOT, which decode reads back.  Raises a label 'value for a rate other than 32000, 44100 or 48000, frames below 0, a loop outside the frames, a root outside 0 to 127, a bit rate Layer III has not, or another option: the samples are 16-bit, and 'float is refused."
        (returns LIST "The file's bytes, a region (BUF 0 LEN)"))
      (unless (if (int= rate 44100) #t (if (int= rate 48000) #t (int= rate 32000))) (%fail "a rate other than 32000, 44100 or 48000"))
      (when (int< frames 0) (%fail "frames below 0"))
      (unless (null? loop)
        (unless (if (int< -1 (first loop)) (if (int< (first loop) (first (rest loop))) (not (int< frames (first (rest loop)))) #f) #f)
          (%fail "a loop outside the frames")))
      (unless (null? root)
        (unless (if (int< -1 root) (int< root 128) #f) (%fail "a root note outside 0 to 127")))
      (def kbps
        (match
          ((null? opts) 96)
          ((if (eq? (first opts) (lit bitrate)) (if (pair? (rest opts)) (null? (rest (rest opts))) #f) #f)
            ((fn (_ v) (if (if (number? v) (if (int< 0 v) (List any? (fn (_ k) (int= k v)) %kbps) #f) #f) v (%fail "a bit rate other than 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256 or 320")))
             (first (rest opts))))
          ((eq? (first opts) (lit float)) (%fail "an option 'float: the encoder takes 16-bit samples"))
          (#t (%fail "an option other than 'bitrate KBPS"))))
      (%encode rate frames pcm loop root kbps))))

(doc (provide audio/mp3 Mp3)
  (example "(do (import x/codec/bytes) (let ((r (Bytes of-hex \"fffb14c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000\"))) (Mp3 format (first r) 0 (List ref 2 r))))" "(48000 1 1152)")
  "MPEG-1 Layer III files read and written in pure x-lang: (Mp3 decode s) answers the sound as one channel of signed 16-bit samples, as (Wav decode) does, (Mp3 format s) its rate, channels and frames, and (Mp3 encode rate frames pcm loop root) a file holding such a sound.")
