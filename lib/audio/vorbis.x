; vorbis.x -- Vorbis: Ogg Vorbis files read in pure x-lang.
;
; An Ogg stream is pages: "OggS", a version (0), a flags byte (a packet
; continued from the last page, the first page, the last page), a 64-bit
; granule position, the logical stream's serial number, a page number, a
; CRC, and a table of segment lengths.  A packet is the segments up to one
; shorter than 255 bytes, and may run on over pages.  A page's granule
; position is the frames decoded through the last packet that ends on it,
; or all ones when none does.  Only the first logical stream is read.
;
; Its first three packets are the Vorbis I headers (Xiph.Org, the Vorbis I
; specification, <https://xiph.org/vorbis/doc/Vorbis_I_spec.html>): the
; identification header (channels, rate and the two block sizes), the
; comment header, and the setup header (the codebooks, floors, residues,
; mappings and modes).  Every packet after is a block of audio: a mode,
; which names a block size and a mapping; a floor a channel, the
; spectrum's envelope; residue vectors, its fine structure, coded in
; partitions by codebooks; square-polar coupling between channel pairs;
; and an inverse MDCT, whose windowed output overlaps the last block's.
; Bits are packed from each byte's least significant bit.
;
; Floor type 1 is read; floor type 0, which Xiph's encoders stopped making
; before Vorbis 1.0, is refused.  The CRCs are not checked.
;
; Out of (Vorbis decode) comes what (Wav decode) answers: the sound as one
; channel of signed 16-bit little-endian samples, each frame the mean of
; its channels times 32768, rounded down and held to -32768 to 32767, cut
; to the first and last pages' granule positions; Vorbis names no loop or
; root, so both are nil.  Anything else raises a label 'value naming what
; was wrong.
(module audio/vorbis)

(import x/num/float)
(import x/tool/compiled)
(import x/tool/word-form word-form-pure)

(import x/core/doors int% int& int* int+ int- int->ptr int/ int< int<< int= int>> mem-copy mem-set ptr->int ptr-ref ptr-ref-word ptr-set-word! str->ptr str-byte-len str-make)

(def %fail (fn (_ what) (Err raise (lit value) (Str8 append "Vorbis: " what) ())))

(def %u8 (fn (_ p i) (int& (ptr-ref p i 1) 255)))
(def %u16le (fn (_ p i) (int+ (%u8 p i) (int<< (%u8 p (int+ i 1)) 8))))
(def %u32le (fn (_ p i) (int+ (%u16le p i) (int<< (%u16le p (int+ i 2)) 16))))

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

; The bits X needs: 0 for 0, else the place of its top bit, counted from 1.
(def %ilog (fn (_ x) ((fn (self v k) (if (int< 0 v) (self (int>> v 1) (int+ k 1)) k)) x 0)))

; N machine words, and N doubles, as buffers; neither is cleared.
(def %words (fn (_ n) (str-make (int+ (int* n %word-size) 1))))
(def %doubles (fn (_ n) (str-make (int+ (int* n 8) 1))))
(def %word (fn (_ b i) (ptr-ref-word (str->ptr b) (int* i %word-size))))
(def %word! (fn (_ b i v) (ptr-set-word! (str->ptr b) (int* i %word-size) v)))

; The integers of L in a buffer of words.
(def %wbuf
  (fn (_ l)
    ((fn (_ b) ((fn (self l i) (when (pair? l) (do (%word! b i (first l)) (self (rest l) (int+ i 1))))) l 0) b)
     (%words (%max (List length l) 1)))))

; A double's bits, as the kernels take them, and a double stored from x.
(def %bits (fn (_ x) (first (Float from x))))
(def %double!
  (if (int= %word-size 8)
    (fn (_ a i x) (ptr-set-word! (int->ptr a) (int* i 8) (%bits x)))
    (fn (_ a i x)
      ((fn (_ b)
         (ptr-set-word! (int->ptr a) (int* i 8) (Vector ref 0 b))
         (ptr-set-word! (int->ptr a) (int+ (int* i 8) 4) (Vector ref 1 b)))
       (%bits x)))))

; --- The kernels -------------------------------------------------------------
;
; Each is an integer form (x/tool/word-form) over machine words and
; doubles, run pure, or compiled once the compiled ones agree with pure x.
; Bits are counted from the start of a packet at byte address P, each
; byte's least significant first, and LIM is the packet's length in bits:
; past it a read finds zeros, and a codeword is not there.
;
; A codebook's Huffman tree is cells of machine words: cell 0 points at the
; root, a node is two cells, the one a 0 bit takes and the one a 1 bit
; takes, and a cell holds a node's first cell, -1 - E for entry E, or 0
; for no codeword.

; N bits from bit POS, the first the lowest: K counts those read into V.
(def %read-form
  (lit (fn (self p pos lim n k v)
    (if (< k n)
      (self p pos lim n (+ k 1)
            (if (< (+ pos k) lim)
              (+ v (<< (& (>> (%mem-byte-ref-at p (>> (+ pos k) 3)) (& (+ pos k) 7)) 1) k))
              v))
      v))))

; The entry whose codeword starts at bit POS, walking tree T from NODE,
; with the bit after it stored in word 0 of CUR; -1, and LIM stored, when
; the packet ends first or no codeword is there.
(def %entry-form
  (lit (fn (self p pos lim t node cur)
    (if (< pos lim)
      (if (< (%mem-ref-at t (+ node (& (>> (%mem-byte-ref-at p (>> pos 3)) (& pos 7)) 1))) 0)
        (do (%mem-set-at! cur 0 (+ pos 1))
            (- (- 0 1) (%mem-ref-at t (+ node (& (>> (%mem-byte-ref-at p (>> pos 3)) (& pos 7)) 1)))))
        (if (= (%mem-ref-at t (+ node (& (>> (%mem-byte-ref-at p (>> pos 3)) (& pos 7)) 1))) 0)
          (do (%mem-set-at! cur 0 lim) (- 0 1))
          (self p (+ pos 1) lim t (%mem-ref-at t (+ node (& (>> (%mem-byte-ref-at p (>> pos 3)) (& pos 7)) 1))) cur)))
      (do (%mem-set-at! cur 0 lim) (- 0 1))))))

; Tree T built from the codeword lengths of entries I to N in LENS (0 for
; an entry with none), each codeword the first free one of its length, as
; section 3.2.1 assigns them.  AV holds, at each depth, the free cell
; there, or -1; NEXT is the first unused cell.  PH 0 starts an entry, 1
; looks for the deepest free cell no deeper than its length Z, 3 takes it
; as S, 2 grows nodes from S down to depth D.  Answers the cells used, or
; -1 when a codeword has no room.
(def %tree-form
  (lit (fn (self lens n t av next i z s d ph)
    (match
      ((= ph 0)
        (if (< i n)
          (if (= (%mem-ref-at lens i) 0)
            (self lens n t av next (+ i 1) 0 0 0 0)
            (self lens n t av next i (%mem-ref-at lens i) 0 0 1))
          next))
      ((= ph 1)
        (match
          ((< z 0) (- 0 1))
          ((< (%mem-ref-at av z) 0) (self lens n t av next i (- z 1) 0 0 1))
          (#t (self lens n t av next i z (%mem-ref-at av z) z 3))))
      ((= ph 3)
        (do (%mem-set-at! av z (- 0 1))
            (self lens n t av next i z s d 2)))
      (#t
        (if (< d (%mem-ref-at lens i))
          (do (%mem-set-at! t s next)
              (%mem-set-at! t next 0)
              (%mem-set-at! t (+ next 1) 0)
              (%mem-set-at! av (+ d 1) (+ next 1))
              (self lens n t av (+ next 2) i z next (+ d 1) 2))
          (do (%mem-set-at! t s (- (- 0 1) i))
              (self lens n t av next (+ i 1) 0 0 0 0))))))))

; The vectors of entries E to N, DIMS doubles each, into OUT, from the LV
; multiplicands MULT, MN and DL the minimum and delta (section 3.2.1):
; TYPE 1 a lattice, each value multiplicand (E / DIV) mod LV, TYPE 2 each
; entry's own.  With SEQ set each value adds the one before it, LAST.
(def %table-form
  (lit (fn (self out mult dims lv type seq mn dl e n j div last)
    (if (< e n)
      (if (< j dims)
        (do (f-set! out (+ (* e dims) j)
                    (f+ (f+ (f* (i->f (%mem-ref-at mult
                                        (if (= type 1)
                                          (- (/ e div) (* (/ (/ e div) lv) lv))
                                          (+ (* e dims) j))))
                                dl)
                            mn)
                        last))
            (self out mult dims lv type seq mn dl e n (+ j 1)
                  (if (= type 1) (* div lv) div)
                  (if (= seq 0) last (f-ref out (+ (* e dims) j)))))
        (self out mult dims lv type seq mn dl (+ e 1) n 0 1 (i->f 0)))
      0))))

; A residue's vectors decoded from bit POS (section 8.6.2), in one walk.
; BLK holds what the walk reads: 0 the packet's address, 1 its length in
; bits, 2 and 3 the classbook's tree and root, 4 its dimensions (the
; partitions a classword names), 5 the classifications, 6 CLS, room for each
; vector's classes, 7 a row of CLS, 8 VECS, the address of each vector's
; doubles or 0 for one not decoded, 9 how many, 10 the first value read, 11
; a partition's values, 12 the partitions, 13 BTAB, each class's eight books
; (-1 for none), 14 BDESC, each book's tree, root, vectors and dimensions,
; 15 the format, 0 each partition's vectors interleaved (residue 0), else
; one after another.
;
; PH 0 starts pass PASS, 1 partition PC, 2 the classword of vector J, 3
; reads it from NODE, 7 stores its digits D down to 0 from E, 4 partition
; PC of vector J (I counts a classword's partitions), 5 reads codeword K of
; book E from NODE, 6 adds value D of entry NODE.  Answers the bit after the
; residue, or -1 when the packet ends first.
(def %residue-form
  (lit (fn (self blk pos pass pc i j ph node e k d)
    (match
      ((= ph 0)
        (if (< pass 8) (self blk pos pass 0 0 0 1 node e k d) pos))
      ((= ph 1)
        (if (< pc (%mem-ref-at blk 12))
          (if (= pass 0)
            (self blk pos pass pc 0 0 2 (%mem-ref-at blk 3) e k d)
            (self blk pos pass pc 0 0 4 node e k d))
          (self blk pos (+ pass 1) 0 0 0 0 node e k d)))
      ((= ph 2)
        (if (< j (%mem-ref-at blk 9))
          (if (= (%mem-ref-at (%mem-ref-at blk 8) j) 0)
            (self blk pos pass pc i (+ j 1) 2 (%mem-ref-at blk 3) e k d)
            (self blk pos pass pc i j 3 (%mem-ref-at blk 3) e k d))
          (self blk pos pass pc 0 0 4 node e k d)))
      ((= ph 3)
        (if (< pos (%mem-ref-at blk 1))
          (if (< (%mem-ref-at (%mem-ref-at blk 2) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
            (self blk (+ pos 1) pass pc i j 7 node
                  (- (- 0 1) (%mem-ref-at (%mem-ref-at blk 2) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))))
                  k (- (%mem-ref-at blk 4) 1))
            (if (= (%mem-ref-at (%mem-ref-at blk 2) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
              (- 0 1)
              (self blk (+ pos 1) pass pc i j 3
                    (%mem-ref-at (%mem-ref-at blk 2) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1)))
                    e k d)))
          (- 0 1)))
      ((= ph 7)
        (if (< d 0)
          (self blk pos pass pc i (+ j 1) 2 (%mem-ref-at blk 3) e k d)
          (do (%mem-set-at! (%mem-ref-at blk 6) (+ (* j (%mem-ref-at blk 7)) (+ pc d))
                            (- e (* (/ e (%mem-ref-at blk 5)) (%mem-ref-at blk 5))))
              (self blk pos pass pc i j 7 node (/ e (%mem-ref-at blk 5)) k (- d 1)))))
      ((= ph 4)
        (if (< i (%mem-ref-at blk 4))
          (if (< pc (%mem-ref-at blk 12))
            (if (< j (%mem-ref-at blk 9))
              (if (= (%mem-ref-at (%mem-ref-at blk 8) j) 0)
                (self blk pos pass pc i (+ j 1) 4 node e k d)
                (if (< (%mem-ref-at (%mem-ref-at blk 13) (+ (* (%mem-ref-at (%mem-ref-at blk 6) (+ (* j (%mem-ref-at blk 7)) pc)) 8) pass)) 0)
                  (self blk pos pass pc i (+ j 1) 4 node e k d)
                  (self blk pos pass pc i j 5
                        (%mem-ref-at (%mem-ref-at blk 14)
                                     (+ (* 4 (%mem-ref-at (%mem-ref-at blk 13) (+ (* (%mem-ref-at (%mem-ref-at blk 6) (+ (* j (%mem-ref-at blk 7)) pc)) 8) pass))) 1))
                        (%mem-ref-at (%mem-ref-at blk 13) (+ (* (%mem-ref-at (%mem-ref-at blk 6) (+ (* j (%mem-ref-at blk 7)) pc)) 8) pass))
                        0 0)))
              (self blk pos pass (+ pc 1) (+ i 1) 0 4 node e k d))
            (self blk pos pass pc i j 1 node e k d))
          (self blk pos pass pc i j 1 node e k d)))
      ((= ph 5)
        (if (< k (/ (%mem-ref-at blk 11) (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3))))
          (if (< pos (%mem-ref-at blk 1))
            (if (< (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 14) (* 4 e)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
              (self blk (+ pos 1) pass pc i j 6
                    (- (- 0 1) (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 14) (* 4 e)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))))
                    e k 0)
              (if (= (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 14) (* 4 e)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
                (- 0 1)
                (self blk (+ pos 1) pass pc i j 5
                      (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 14) (* 4 e)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1)))
                      e k d)))
            (- 0 1))
          (self blk pos pass pc i (+ j 1) 4 node e k d)))
      (#t
        (if (< d (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3)))
          (do (f-set! (%mem-ref-at (%mem-ref-at blk 8) j)
                      (+ (+ (%mem-ref-at blk 10) (* pc (%mem-ref-at blk 11)))
                         (if (= (%mem-ref-at blk 15) 0)
                           (+ k (* d (/ (%mem-ref-at blk 11) (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3)))))
                           (+ (* k (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3))) d)))
                      (f+ (f-ref (%mem-ref-at (%mem-ref-at blk 8) j)
                                 (+ (+ (%mem-ref-at blk 10) (* pc (%mem-ref-at blk 11)))
                                    (if (= (%mem-ref-at blk 15) 0)
                                      (+ k (* d (/ (%mem-ref-at blk 11) (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3)))))
                                      (+ (* k (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3))) d))))
                          (f-ref (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 2))
                                 (+ (* node (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 3))) d))))
              (self blk pos pass pc i j 6 node e k (+ d 1)))
          (self blk pos pass pc i j 5 (%mem-ref-at (%mem-ref-at blk 14) (+ (* 4 e) 1)) e (+ k 1) d)))))))

; Floor 1's values from bit POS after its first two (section 7.2.3), by
; partitions.  BLK holds what the walk reads: 0 the packet's address, 1
; its length in bits, 2 YS, the words the values go to, 3 BDESC, the
; books, 4 the partitions, 5 each partition's class, 6 the classes, eleven
; words each: its dimensions, subclass bits, master book and eight
; subclass books (-1 for none).
;
; PH 0 starts partition PI, 2 value J of it from the classword CVAL, 1
; reads a codeword of book BOOK from NODE, the master book's when M is 1.
; OFF is the next value's word.  Answers the bit after them, or -1 when
; the packet ends first.
(def %floor-form
  (lit (fn (self blk pos ph pi off j cval node book m)
    (match
      ((= ph 0)
        (if (< pi (%mem-ref-at blk 4))
          (if (< 0 (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1)))
            (self blk pos 1 pi off 0 0
                  (%mem-ref-at (%mem-ref-at blk 3) (+ (* 4 (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 2))) 1))
                  (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 2))
                  1)
            (self blk pos 2 pi off 0 0 node book 0))
          pos))
      ((= ph 1)
        (if (< pos (%mem-ref-at blk 1))
          (if (< (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 3) (* 4 book)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
            (if (= m 1)
              (self blk (+ pos 1) 2 pi off j
                    (- (- 0 1) (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 3) (* 4 book)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))))
                    node book 0)
              (do (%mem-set-at! (%mem-ref-at blk 2) off
                    (- (- 0 1) (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 3) (* 4 book)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1)))))
                  (self blk (+ pos 1) 2 pi (+ off 1) (+ j 1)
                        (>> cval (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1)))
                        node book 0)))
            (if (= (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 3) (* 4 book)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1))) 0)
              (- 0 1)
              (self blk (+ pos 1) 1 pi off j cval
                    (%mem-ref-at (%mem-ref-at (%mem-ref-at blk 3) (* 4 book)) (+ node (& (>> (%mem-byte-ref-at (%mem-ref-at blk 0) (>> pos 3)) (& pos 7)) 1)))
                    book m)))
          (- 0 1)))
      (#t
        (if (< j (%mem-ref-at (%mem-ref-at blk 6) (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11)))
          (if (< (%mem-ref-at (%mem-ref-at blk 6)
                              (+ (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 3)
                                 (& cval (- (<< 1 (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1))) 1))))
                 0)
            (do (%mem-set-at! (%mem-ref-at blk 2) off 0)
                (self blk pos 2 pi (+ off 1) (+ j 1)
                      (>> cval (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1)))
                      node book 0))
            (self blk pos 1 pi off j cval
                  (%mem-ref-at (%mem-ref-at blk 3)
                               (+ (* 4 (%mem-ref-at (%mem-ref-at blk 6)
                                                    (+ (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 3)
                                                       (& cval (- (<< 1 (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1))) 1)))))
                                  1))
                  (%mem-ref-at (%mem-ref-at blk 6)
                               (+ (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 3)
                                  (& cval (- (<< 1 (%mem-ref-at (%mem-ref-at blk 6) (+ (* (%mem-ref-at (%mem-ref-at blk 5) pi) 11) 1))) 1))))
                  0))
          (self blk pos 0 (+ pi 1) off 0 0 node book 0)))))))

; Floor 1's curve (section 7.2.4) from its values into the words of V,
; each an index of the decibel table.  BLK: 0 YS the values, 1 FY and 2
; FLAG, room for the amplitudes and whether each is drawn, 3 XS, 4 LOW and
; 5 HIGH each point's neighbours, 6 ORDER the points by X, 7 how many, 8
; the range, 9 the multiplier, 10 V, 11 its length N2.
;
; PH 0 takes the first two points, 1 predicts point I from its neighbours
; into Y, 2 sets its amplitude; 3 walks the points in ORDER from (LX, LY),
; aiming at each drawn one (its X into X1, its height into Y), 7 and 8 work out the
; line's steps, 4 draws it (section 9.2.7: Y the height at X, ERR the error
; carried, ADY over ADX the slope's remainder, BASE and SY the steps without
; and with a carry), and 5 draws the last level run to N2.
(def %curve-form
  (lit (fn (self blk ph i lx ly x x1 y err ady adx base sy)
    (match
      ((= ph 0)
        (do (%mem-set-at! (%mem-ref-at blk 1) 0
              (if (< (%mem-ref-at (%mem-ref-at blk 0) 0) (%mem-ref-at blk 8)) (%mem-ref-at (%mem-ref-at blk 0) 0) (- (%mem-ref-at blk 8) 1)))
            (%mem-set-at! (%mem-ref-at blk 1) 1
              (if (< (%mem-ref-at (%mem-ref-at blk 0) 1) (%mem-ref-at blk 8)) (%mem-ref-at (%mem-ref-at blk 0) 1) (- (%mem-ref-at blk 8) 1)))
            (%mem-set-at! (%mem-ref-at blk 2) 0 1)
            (%mem-set-at! (%mem-ref-at blk 2) 1 1)
            (self blk 1 2 lx ly x x1 y err ady adx base sy)))
      ((= ph 1)
        (if (< i (%mem-ref-at blk 7))
          (self blk 2 i lx ly x x1
                (if (= (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 5) i))
                       (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 4) i)))
                  (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i))
                  (if (< (- (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 5) i))
                            (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i)))
                         0)
                    (- (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i))
                       (/ (* (- (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i))
                                (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 5) i)))
                             (- (%mem-ref-at (%mem-ref-at blk 3) i) (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 4) i))))
                          (- (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 5) i))
                             (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 4) i)))))
                    (+ (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i))
                       (/ (* (- (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 5) i))
                                (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 4) i)))
                             (- (%mem-ref-at (%mem-ref-at blk 3) i) (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 4) i))))
                          (- (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 5) i))
                             (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 4) i)))))))
                err ady adx base sy)
          (self blk 3 1 0 (* (%mem-ref-at (%mem-ref-at blk 1) 0) (%mem-ref-at blk 9)) x x1 y err ady adx base sy)))
      ((= ph 2)
        (if (= (%mem-ref-at (%mem-ref-at blk 0) i) 0)
          (do (%mem-set-at! (%mem-ref-at blk 1) i y)
              (%mem-set-at! (%mem-ref-at blk 2) i 0)
              (self blk 1 (+ i 1) lx ly x x1 y err ady adx base sy))
          (do (%mem-set-at! (%mem-ref-at blk 2) (%mem-ref-at (%mem-ref-at blk 4) i) 1)
              (%mem-set-at! (%mem-ref-at blk 2) (%mem-ref-at (%mem-ref-at blk 5) i) 1)
              (%mem-set-at! (%mem-ref-at blk 2) i 1)
              (self blk 9 i lx ly x x1 y err ady adx base sy))))
      ((= ph 9)
        ; X holds the value, ERR the room, ADY the high room.
        (self blk 10 i lx ly (%mem-ref-at (%mem-ref-at blk 0) i) x1 y
              (if (< (- (%mem-ref-at blk 8) y) y) (* 2 (- (%mem-ref-at blk 8) y)) (* 2 y))
              (- (%mem-ref-at blk 8) y) adx base sy))
      ((= ph 10)
        (do (%mem-set-at! (%mem-ref-at blk 1) i
              (match
                ((< (if (< x err)
                      (if (= (& x 1) 1) (- y (>> (+ x 1) 1)) (+ y (>> x 1)))
                      (if (< y ady) (+ (- x y) y) (- (+ (- y x) ady) 1)))
                    0)
                  0)
                ((< (- (%mem-ref-at blk 8) 1)
                    (if (< x err)
                      (if (= (& x 1) 1) (- y (>> (+ x 1) 1)) (+ y (>> x 1)))
                      (if (< y ady) (+ (- x y) y) (- (+ (- y x) ady) 1))))
                  (- (%mem-ref-at blk 8) 1))
                (#t
                  (if (< x err)
                    (if (= (& x 1) 1) (- y (>> (+ x 1) 1)) (+ y (>> x 1)))
                    (if (< y ady) (+ (- x y) y) (- (+ (- y x) ady) 1))))))
            (self blk 1 (+ i 1) lx ly x x1 y err ady adx base sy)))
      ((= ph 3)
        (if (< i (%mem-ref-at blk 7))
          (if (= (%mem-ref-at (%mem-ref-at blk 2) (%mem-ref-at (%mem-ref-at blk 6) i)) 1)
            (self blk 7 i lx ly x
                  (%mem-ref-at (%mem-ref-at blk 3) (%mem-ref-at (%mem-ref-at blk 6) i))
                  (* (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 6) i)) (%mem-ref-at blk 9))
                  err ady adx base sy)
            (self blk 3 (+ i 1) lx ly x x1 y err ady adx base sy))
          (self blk 5 i lx ly lx (%mem-ref-at blk 11) ly 0 0 1 0 0)))
      ((= ph 7)
        ; X1 and Y the point aimed at; ADX the run, ADY the rise's size,
        ; BASE the whole steps.
        (if (< lx x1)
          (self blk 8 i lx ly x x1 y err
                (if (< (- y ly) 0) (- ly y) (- y ly))
                (- x1 lx)
                (if (< (- y ly) 0) (- 0 (/ (- ly y) (- x1 lx))) (/ (- y ly) (- x1 lx)))
                sy)
          (self blk 3 (+ i 1) x1 y x x1 y err ady adx base sy)))
      ((= ph 8)
        (self blk 4 i lx ly lx x1 ly 0
              (- ady (* (if (< base 0) (- 0 base) base) adx))
              adx base
              (if (< (- y ly) 0) (- base 1) (+ base 1))))
      ((= ph 4)
        (if (< x x1)
          (if (< x (%mem-ref-at blk 11))
            (do (%mem-set-at! (%mem-ref-at blk 10) x y)
                (if (< (+ err ady) adx)
                  (self blk 4 i lx ly (+ x 1) x1 (+ y base) (+ err ady) ady adx base sy)
                  (self blk 4 i lx ly (+ x 1) x1 (+ y sy) (- (+ err ady) adx) ady adx base sy)))
            (self blk 3 (+ i 1) x1 (* (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 6) i)) (%mem-ref-at blk 9)) x x1 y err ady adx base sy))
          (self blk 3 (+ i 1) x1 (* (%mem-ref-at (%mem-ref-at blk 1) (%mem-ref-at (%mem-ref-at blk 6) i)) (%mem-ref-at blk 9)) x x1 y err ady adx base sy)))
      (#t
        (if (< x x1)
          (do (%mem-set-at! (%mem-ref-at blk 10) x y)
              (self blk 5 i lx ly (+ x 1) x1 y err ady adx base sy))
          0))))))
; Doubles I to N of S times the floor: each the double of TAB that word I
; of V names.
(def %dot-form
  (lit (fn (self s v tab i n)
    (if (< i n)
      (do (f-set! s i (f* (f-ref s i) (f-ref tab (%mem-ref-at v i))))
          (self s v tab (+ i 1) n))
      0))))

; Doubles I to N of the magnitude M and angle A vectors turned back into
; two channels (section 4.3.5); PH 0 reads the pair into MV and AV.
(def %couple-form
  (lit (fn (self m a i n ph mv av)
    (if (< i n)
      (if (= ph 0)
        (self m a i n 1 (f-ref m i) (f-ref a i))
        (do (if (f< (i->f 0) mv)
              (if (f< (i->f 0) av)
                (do (f-set! m i mv) (f-set! a i (f- mv av)))
                (do (f-set! a i mv) (f-set! m i (f+ mv av))))
              (if (f< (i->f 0) av)
                (do (f-set! m i mv) (f-set! a i (f+ mv av)))
                (do (f-set! a i mv) (f-set! m i (f- mv av)))))
            (self m a (+ i 1) n 0 mv av)))
      0))))

; Doubles I to N of OUT, channel J of CH interleaved in V (residue 2).
(def %split-form
  (lit (fn (self v ch j out i n)
    (if (< i n)
      (do (f-set! out i (f-ref v (+ (* i ch) j)))
          (self v ch j out (+ i 1) n))
      0))))

; The inverse MDCT of a block of N = 4Q samples from its M = 2Q
; coefficients (section 4.3.7), as Y[I] = the sum over K of X[K] cos(2 pi
; / N (I + 1/2 + N / 4)(K + 1/2)): a DCT-IV of the M coefficients through
; a complex FFT of Q points, then unfolded to N samples.
;
; The FFT's input, I to Q: the pairs X[2K] + i X[M-1-2K] times PRE[K],
; e^(-i pi K / M), each stored at REV[K], the bits of K reversed.
(def %pre-form
  (lit (fn (self x z pre rev m q k)
    (if (< k q)
      (do (f-set! z (+ (%mem-ref-at rev k) (%mem-ref-at rev k))
                  (f- (f* (f-ref x (+ k k)) (f-ref pre (+ k k)))
                      (f* (f-ref x (- (- m 1) (+ k k))) (f-ref pre (+ (+ k k) 1)))))
          (f-set! z (+ (+ (%mem-ref-at rev k) (%mem-ref-at rev k)) 1)
                  (f+ (f* (f-ref x (+ k k)) (f-ref pre (+ (+ k k) 1)))
                      (f* (f-ref x (- (- m 1) (+ k k))) (f-ref pre (+ k k)))))
          (self x z pre rev m q (+ k 1)))
      0))))

; The FFT of the Q complex doubles of Z, in bit-reversed order, in place:
; each pass's butterflies HALF apart, from START, the K-th twiddled by
; W[K x Q / (2 HALF)], W[J] e^(-2 pi i J / Q).  PH 0 forms the twiddled
; value TR + i TI, PH 1 stores the pair.
(def %fft-form
  (lit (fn (self z w q half start k ph tr ti)
    (if (< half q)
      (if (< start q)
        (if (< k half)
          (if (= ph 0)
            (self z w q half start k 1
                  (f- (f* (f-ref z (+ (+ (+ start k) half) (+ (+ start k) half))) (f-ref w (+ (* k (/ q (+ half half))) (* k (/ q (+ half half))))))
                      (f* (f-ref z (+ (+ (+ (+ start k) half) (+ (+ start k) half)) 1)) (f-ref w (+ (+ (* k (/ q (+ half half))) (* k (/ q (+ half half)))) 1))))
                  (f+ (f* (f-ref z (+ (+ (+ start k) half) (+ (+ start k) half))) (f-ref w (+ (+ (* k (/ q (+ half half))) (* k (/ q (+ half half)))) 1)))
                      (f* (f-ref z (+ (+ (+ (+ start k) half) (+ (+ start k) half)) 1)) (f-ref w (+ (* k (/ q (+ half half))) (* k (/ q (+ half half))))))))
            (do (f-set! z (+ (+ (+ start k) half) (+ (+ start k) half)) (f- (f-ref z (+ (+ start k) (+ start k))) tr))
                (f-set! z (+ (+ (+ (+ start k) half) (+ (+ start k) half)) 1) (f- (f-ref z (+ (+ (+ start k) (+ start k)) 1)) ti))
                (f-set! z (+ (+ start k) (+ start k)) (f+ (f-ref z (+ (+ start k) (+ start k))) tr))
                (f-set! z (+ (+ (+ start k) (+ start k)) 1) (f+ (f-ref z (+ (+ (+ start k) (+ start k)) 1)) ti))
                (self z w q half start (+ k 1) 0 tr ti)))
          (self z w q half (+ start (+ half half)) 0 0 tr ti))
        (self z w q (+ half half) 0 0 0 tr ti))
      0))))

; The DCT-IV from the FFT's output, I to Q: each value times POST[I],
; e^(-i pi (I + 1/4) / M), its real part U[2I] and its imaginary part, made
; negative, U[M-1-2I].
(def %post-form
  (lit (fn (self z post u m q i)
    (if (< i q)
      (do (f-set! u (+ i i)
                  (f- (f* (f-ref z (+ i i)) (f-ref post (+ i i)))
                      (f* (f-ref z (+ (+ i i) 1)) (f-ref post (+ (+ i i) 1)))))
          (f-set! u (- (- m 1) (+ i i))
                  (f- (i->f 0)
                      (f+ (f* (f-ref z (+ i i)) (f-ref post (+ (+ i i) 1)))
                          (f* (f-ref z (+ (+ i i) 1)) (f-ref post (+ i i))))))
          (self z post u m q (+ i 1)))
      0))))

; Samples I to 2M of Y: the DCT-IV U unfolded (Y[I] is U[I + M/2] below
; M/2, -U[3M/2 - 1 - I] below 3M/2, -U[I - 3M/2] above), times the window
; (section 4.3.1): 0 below LS, the rising slope LW from LS to LE, 1 to RS,
; the falling slope, RW read backwards, to RE, 0 after.
(def %window-form
  (lit (fn (self u y m ls le rs re lw rw i)
    (if (< i (+ m m))
      (do (f-set! y i
            (match
              ((< i ls) (i->f 0))
              ((< re i) (i->f 0))
              ((= re i) (i->f 0))
              (#t
                (f* (match
                      ((< i (>> m 1)) (f-ref u (+ i (>> m 1))))
                      ((< i (+ m (>> m 1))) (f- (i->f 0) (f-ref u (- (- (+ m (>> m 1)) 1) i))))
                      (#t (f- (i->f 0) (f-ref u (- i (+ m (>> m 1)))))))
                    (match
                      ((< i le) (f-ref lw (- i ls)))
                      ((< i rs) (i->f 1))
                      (#t (f-ref rw (- (- re 1) i))))))))
          (self u y m ls le rs re lw rw (+ i 1)))
      0))))

; Frames T to COUNT of the doubles ACC, each adding the last block PREV (PN
; samples) from its centre and this block CUR (N samples) from OFF, so
; that PREV's three-quarter point meets CUR's quarter point.
(def %overlap-form
  (lit (fn (self acc prev pn cur n t count off)
    (if (< t count)
      (do (f-set! acc t
            (f+ (f-ref acc t)
                (f+ (if (< (+ (>> pn 1) t) pn) (f-ref prev (+ (>> pn 1) t)) (i->f 0))
                    (if (< (+ t off) 0) (i->f 0) (if (< (+ t off) n) (f-ref cur (+ t off)) (i->f 0))))))
          (self acc prev pn cur n (+ t 1) count off))
      0))))

; Frames T to COUNT of ACC, the AT-th and on of the stream, written to byte
; address O as signed 16-bit little-endian samples where LO <= frame < HI,
; frame LO first: each times SC, rounded down and held to -32768 to 32767
; (a NaN 0), then ACC cleared.  PH 0 scales into V, 1 rounds, 2 stores.
(def %out-form
  (lit (fn (self o at acc t count lo hi sc ph v)
    (if (< t count)
      (match
        ((= ph 0) (self o at acc t count lo hi sc 1 (f* (f-ref acc t) sc)))
        ((= ph 1)
          (self o at acc t count lo hi sc 2
                (match
                  ((f= v v)
                    (match
                      ((f< v (i->f (- 0 32768))) (- 0 32768))
                      ((f< (i->f 32767) v) 32767)
                      ((f< v (i->f (f->i v))) (- (f->i v) 1))
                      (#t (f->i v))))
                  (#t 0))))
        (#t
          (do (if (< (+ at t) lo) 0
                (if (< (+ at t) hi)
                  (do (%mem-byte-set-at! o (+ (- (+ at t) lo) (- (+ at t) lo)) v)
                      (%mem-byte-set-at! o (+ (+ (- (+ at t) lo) (- (+ at t) lo)) 1) (>> v 8)))
                  0))
              (f-set! acc t (i->f 0))
              (self o at acc (+ t 1) count lo hi sc 0 v))))
      0))))

; Doubles I to N of a table at OUT: double B + SD x I the sine of (I + O)
; times ST, made negative when NEG is 1; or, with SQ 1, the sine of HP
; times the square of the double already there.  The sine is its Taylor
; series to the 41st power, summed from the smallest term (K counts the
; terms down, ACC the sum so far, T the angle), which holds a double's
; precision for angles to 3 pi / 2.
(def %sine-form
  (lit (fn (self out b sd i n o st neg sq hp k acc t)
    (if (< i n)
      (if (< k 0)
        (self out b sd i n o st neg sq hp 20 (i->f 1)
              (if (= sq 1)
                (f* hp (f* (f-ref out (+ b (* sd i))) (f-ref out (+ b (* sd i)))))
                (f* (f+ (i->f i) o) st)))
        (if (< 0 k)
          (self out b sd i n o st neg sq hp (- k 1)
                (f- (i->f 1) (f/ (f* (f* t t) acc) (i->f (* (+ k k) (+ (+ k k) 1)))))
                t)
          (do (f-set! out (+ b (* sd i)) (if (= neg 1) (f- (i->f 0) (f* t acc)) (f* t acc)))
              (self out b sd (+ i 1) n o st neg sq hp (- 0 1) acc t))))
      0))))

(def %forms
  (list %read-form %entry-form %tree-form %table-form %residue-form %floor-form %dot-form
        %couple-form %split-form %pre-form %fft-form %post-form %window-form %overlap-form %out-form
        %curve-form %sine-form))
(def %pure (List map word-form-pure %forms))
(def %k (Vector from-list %pure))
(def %kr (fn (_ i) (Vector ref i %k)))

; --- The transform's tables --------------------------------------------------
; For blocks of N samples, with kernels KR: (REV PRE POST W WIN), the bit
; reversals of the FFT's Q = N/4 points, its input and output twiddles,
; its own, and the window's rising slope of N/2 doubles, sin(pi/2
; sin^2((I + 1/2) / (N/2) pi/2)) (section 4.3.1).  A cosine is the sine a
; quarter turn on.
(def %tables
  (fn (_ kr n)
    (def q (int>> n 2))
    (def m (int>> n 1))
    (def bits (int- (%ilog q) 1))
    (def rev (%words q))
    ((fn (self k)
       (when (int< k q)
         (%word! rev k ((fn (self b v r) (if (int< b bits) (self (int+ b 1) (int>> v 1) (int+ (int+ r r) (int& v 1))) r)) 0 k 0))
         (self (int+ k 1))))
     0)
    (def pi (Float pi))
    (def half (Float / (Float from 1) 2))
    (def quarter (Float / (Float from 1) 4))
    (def pre (%doubles (int* 2 q)))
    (def post (%doubles (int* 2 q)))
    (def w (%doubles q))
    (def win (%doubles m))
    (def sine
      (fn (_ buf b sd count o st neg sq hp)
        ((kr 16) (%addr buf) b sd 0 count (%bits o) (%bits st) neg sq (%bits hp) -1 (%bits 0) (%bits 0))))
    (def turn (Float / pi m))
    (sine pre 0 2 q (int>> m 1) turn 0 0 0)
    (sine pre 1 2 q 0 turn 1 0 0)
    (sine post 0 2 q (Float + (int>> m 1) quarter) turn 0 0 0)
    (sine post 1 2 q quarter turn 1 0 0)
    (def wturn (Float / (Float * 2 pi) q))
    (sine w 0 2 (int>> q 1) (Float / q 4) wturn 0 0 0)
    (sine w 1 2 (int>> q 1) 0 wturn 1 0 0)
    (def half-pi (Float / pi 2))
    (sine win 0 1 m half (Float / half-pi m) 0 0 0)
    (sine win 0 1 m 0 0 0 1 half-pi)
    (list rev pre post w win)))

; The floor's amplitudes in decibels as linear values (section 10.1).
(def %db-table
  (lit ("1.0649863e-07" "1.1341951e-07" "1.2079015e-07" "1.2863978e-07" "1.3699951e-07" "1.4590251e-07" "1.5538408e-07" "1.6548181e-07"
        "1.7623575e-07" "1.8768855e-07" "1.9988561e-07" "2.1287530e-07" "2.2670913e-07" "2.4144197e-07" "2.5713223e-07" "2.7384213e-07"
        "2.9163793e-07" "3.1059021e-07" "3.3077411e-07" "3.5226968e-07" "3.7516214e-07" "3.9954229e-07" "4.2550680e-07" "4.5315863e-07"
        "4.8260743e-07" "5.1396998e-07" "5.4737065e-07" "5.8294187e-07" "6.2082472e-07" "6.6116941e-07" "7.0413592e-07" "7.4989464e-07"
        "7.9862701e-07" "8.5052630e-07" "9.0579828e-07" "9.6466216e-07" "1.0273513e-06" "1.0941144e-06" "1.1652161e-06" "1.2409384e-06"
        "1.3215816e-06" "1.4074654e-06" "1.4989305e-06" "1.5963394e-06" "1.7000785e-06" "1.8105592e-06" "1.9282195e-06" "2.0535261e-06"
        "2.1869758e-06" "2.3290978e-06" "2.4804557e-06" "2.6416497e-06" "2.8133190e-06" "2.9961443e-06" "3.1908506e-06" "3.3982101e-06"
        "3.6190449e-06" "3.8542308e-06" "4.1047004e-06" "4.3714470e-06" "4.6555282e-06" "4.9580707e-06" "5.2802740e-06" "5.6234160e-06"
        "5.9888572e-06" "6.3780469e-06" "6.7925283e-06" "7.2339451e-06" "7.7040476e-06" "8.2047000e-06" "8.7378876e-06" "9.3057248e-06"
        "9.9104632e-06" "1.0554501e-05" "1.1240392e-05" "1.1970856e-05" "1.2748789e-05" "1.3577278e-05" "1.4459606e-05" "1.5399272e-05"
        "1.6400004e-05" "1.7465768e-05" "1.8600792e-05" "1.9809576e-05" "2.1096914e-05" "2.2467911e-05" "2.3928002e-05" "2.5482978e-05"
        "2.7139006e-05" "2.8902651e-05" "3.0780908e-05" "3.2781225e-05" "3.4911534e-05" "3.7180282e-05" "3.9596466e-05" "4.2169667e-05"
        "4.4910090e-05" "4.7828601e-05" "5.0936773e-05" "5.4246931e-05" "5.7772202e-05" "6.1526565e-05" "6.5524908e-05" "6.9783085e-05"
        "7.4317983e-05" "7.9147585e-05" "8.4291040e-05" "8.9768747e-05" "9.5602426e-05" "0.00010181521" "0.00010843174" "0.00011547824"
        "0.00012298267" "0.00013097477" "0.00013948625" "0.00014855085" "0.00015820453" "0.00016848555" "0.00017943469" "0.00019109536"
        "0.00020351382" "0.00021673929" "0.00023082423" "0.00024582449" "0.00026179955" "0.00027881276" "0.00029693158" "0.00031622787"
        "0.00033677814" "0.00035866388" "0.00038197188" "0.00040679456" "0.00043323036" "0.00046138411" "0.00049136745" "0.00052329927"
        "0.00055730621" "0.00059352311" "0.00063209358" "0.00067317058" "0.00071691700" "0.00076350630" "0.00081312324" "0.00086596457"
        "0.00092223983" "0.00098217216" "0.0010459992" "0.0011139742" "0.0011863665" "0.0012634633" "0.0013455702" "0.0014330129"
        "0.0015261382" "0.0016253153" "0.0017309374" "0.0018434235" "0.0019632195" "0.0020908006" "0.0022266726" "0.0023713743"
        "0.0025254795" "0.0026895994" "0.0028643847" "0.0030505286" "0.0032487691" "0.0034598925" "0.0036847358" "0.0039241906"
        "0.0041792066" "0.0044507950" "0.0047400328" "0.0050480668" "0.0053761186" "0.0057254891" "0.0060975636" "0.0064938176"
        "0.0069158225" "0.0073652516" "0.0078438871" "0.0083536271" "0.0088964928" "0.009474637" "0.010090352" "0.010746080"
        "0.011444421" "0.012188144" "0.012980198" "0.013823725" "0.014722068" "0.015678791" "0.016697687" "0.017782797"
        "0.018938423" "0.020169149" "0.021479854" "0.022875735" "0.024362330" "0.025945531" "0.027631618" "0.029427276"
        "0.031339626" "0.033376252" "0.035545228" "0.037855157" "0.040315199" "0.042935108" "0.045725273" "0.048696758"
        "0.051861348" "0.055231591" "0.058820850" "0.062643361" "0.066714279" "0.071049749" "0.075666962" "0.080584227"
        "0.085821044" "0.091398179" "0.097337747" "0.10366330" "0.11039993" "0.11757434" "0.12521498" "0.13335215"
        "0.14201813" "0.15124727" "0.16107617" "0.17154380" "0.18269168" "0.19456402" "0.20720788" "0.22067342"
        "0.23501402" "0.25028656" "0.26655159" "0.28387361" "0.30232132" "0.32196786" "0.34289114" "0.36517414"
        "0.38890521" "0.41417847" "0.44109412" "0.46975890" "0.50028648" "0.53279791" "0.56742212" "0.60429640"
        "0.64356699" "0.68538959" "0.72993007" "0.77736504" "0.82788260" "0.88168307" "0.9389798" "1.0")))

(def %db ())

; The table as 256 doubles, read the first time a stream is decoded.
(def %db!
  (fn (_)
    (when (null? %db)
      ((fn (_ b)
         ((fn (self l i) (when (pair? l) (do (%double! (%addr b) i (Float from (first l))) (self (rest l) (int+ i 1))))) %db-table 0)
         (set! %db b))
       (%doubles 256)))
    %db))

; --- The kernels' trial ------------------------------------------------------

(def %values (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%word b i) acc)))) (int- n 1) ())))
(def %dvalues (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (ptr-ref-word (str->ptr b) (int* i 8)) acc)))) (int- n 1) ())))
(def %bytes-of (fn (_ b n) ((fn (self i acc) (if (int< i 0) acc (self (int- i 1) (pair (%u8 (str->ptr b) i) acc)))) (int- n 1) ())))
(def %zeroed (fn (_ b) (do (mem-set (str->ptr b) 0 (str-byte-len b)) b)))

; Every kernel of K run on bytes made from SEED, and what each wrote.
(def %trial
  (fn (_ k seed)
    (def kr (fn (_ i) (Vector ref i k)))
    (def src (str-make 257))
    ((fn (self i x) (when (int< i 256) (do ((fn (_ v) (mem-set (%at (str->ptr src) i) v 1)) (int& (int>> x 7) 255)) (self (int+ i 1) (int& (int+ (int* x 1103515245) seed) 2147483647)))))
     0 seed)
    (def p (%addr src))
    (def reads (list ((kr 0) p 5 2000 13 0 0) ((kr 0) p 1990 2000 20 0 0)))
    (def lens (%words 8))
    ((fn (self l i) (when (pair? l) (do (%word! lens i (first l)) (self (rest l) (int+ i 1))))) (lit (2 3 3 0 2 4 4 3)) 0)
    (def t (%zeroed (%words 43)))
    (def av (%words 33))
    ((fn (self i) (when (int< i 33) (do (%word! av i (if (int= i 0) 0 -1)) (self (int+ i 1))))) 0)
    (def cells ((kr 2) (%addr lens) 8 (%addr t) (%addr av) 1 0 0 0 0 0))
    (def cur (%words 2))
    (def entries
      ((fn (self i pos acc)
         (if (int< i 12)
           ((fn (_ e) (self (int+ i 1) (%word cur 0) (pair e acc)))
            ((kr 1) p pos 2000 (%addr t) (%word t 0) (%addr cur)))
           acc))
       0 3 ()))
    (def mult (%words 16))
    ((fn (self i) (when (int< i 16) (do (%word! mult i (int% (int* i 7) 5)) (self (int+ i 1))))) 0)
    (def vq1 (%doubles 16))
    ((kr 3) (%addr vq1) (%addr mult) 2 2 1 1 (%bits (Float / -3 2)) (%bits (Float / 1 4)) 0 8 0 1 (%bits 0))
    (def vq2 (%doubles 16))
    ((kr 3) (%addr vq2) (%addr mult) 2 16 2 0 (%bits (Float / 1 3)) (%bits 2) 0 8 0 1 (%bits 0))
    (def out (%zeroed (%doubles 32)))
    (def wbuf
      (fn (_ l)
        ((fn (_ b) ((fn (self l i) (when (pair? l) (do (%word! b i (first l)) (self (rest l) (int+ i 1))))) l 0) b)
         (%words (%max (List length l) 1)))))
    (def out2 (%zeroed (%doubles 32)))
    (def btab (wbuf (list 0 -1 -1 -1 -1 -1 -1 -1  1 0 -1 -1 -1 -1 -1 -1  -1 -1 1 -1 -1 -1 -1 -1)))
    (def bdesc (wbuf (list (%addr t) (%word t 0) (%addr vq1) 2 (%addr t) (%word t 0) (%addr vq2) 2)))
    (def vecs (wbuf (list (%addr out) 0 (%addr out2))))
    (def cls (%zeroed (%words 15)))
    (def run-res
      (fn (_ pos lim fmt)
        ((fn (_ blk) ((kr 4) (%addr blk) pos 0 0 0 0 0 0 0 0 0))
         (wbuf (list p lim (%addr t) (%word t 0) 2 3 (%addr cls) 5 (%addr vecs) 3 2 4 3 (%addr btab) (%addr bdesc) fmt)))))
    (def vq-ends (list (run-res 7 2000 1) (run-res 300 2000 0) (run-res 1990 2000 1) (%values cls 15)))
    (def fys (%zeroed (%words 8)))
    (%word! fys 0 40)
    (%word! fys 1 90)
    (def fclassof (%wbuf (list 0 1)))
    (def fclasses (%wbuf (list 2 1 0 1 -1 -1 -1 -1 -1 -1 -1  3 0 -1 0 -1 -1 -1 -1 -1 -1 -1)))
    (def fblk (%wbuf (list p 2000 (%addr fys) (%addr bdesc) 2 (%addr fclassof) (%addr fclasses))))
    (def floor-end ((kr 5) (%addr fblk) 11 0 0 2 0 0 0 0 0))
    (def fxs (Vector of 0 128 64 32 96 16 112))
    (def fnb (%neighbours fxs 7))
    (def fw (List map (fn (_ l) (%wbuf l)) (list (Vector ->list fxs) (Vector ->list (List ref 1 fnb)) (Vector ->list (List ref 2 fnb)) (Vector ->list (first fnb)))))
    (def v (%zeroed (%words 64)))
    (def ffy (%zeroed (%words 8)))
    (def fflag (%zeroed (%words 8)))
    (def cblk (%wbuf (list (%addr fys) (%addr ffy) (%addr fflag) (%addr (first fw)) (%addr (List ref 1 fw)) (%addr (List ref 2 fw)) (%addr (List ref 3 fw)) 7 128 2 (%addr v) 64)))
    ((kr 15) (%addr cblk) 0 0 0 0 0 0 0 0 0 0 0 0)
    (def tab (%doubles 256))
    ((fn (self i) (when (int< i 256) (do (%double! (%addr tab) i (Float / i 7)) (self (int+ i 1))))) 0)
    ((kr 6) (%addr out) (%addr v) (%addr tab) 0 32)
    (def m (%doubles 16))
    (mem-copy (str->ptr m) (str->ptr vq1) 128)
    ((kr 7) (%addr m) (%addr vq2) 0 16 0 0 0)
    (def one (%doubles 8))
    ((kr 8) (%addr out) 3 1 (%addr one) 0 8)
    (def tb (%tables kr 32))
    (def x (%doubles 16))
    (mem-copy (str->ptr x) (str->ptr out) 128)
    (def z (%doubles 16))
    ((kr 9) (%addr x) (%addr z) (%addr (List ref 1 tb)) (%addr (List ref 0 tb)) 16 8 0)
    ((kr 10) (%addr z) (%addr (List ref 3 tb)) 8 1 0 0 0 0 0)
    ((kr 11) (%addr z) (%addr (List ref 2 tb)) (%addr x) 16 8 0)
    (def y (%doubles 32))
    ((kr 12) (%addr x) (%addr y) 16 4 12 20 28 (%addr (List ref 4 tb)) (%addr (List ref 4 tb)) 0)
    (def acc (%zeroed (%doubles 16)))
    ((kr 13) (%addr acc) (%addr y) 32 (%addr out) 32 0 16 -4)
    (def pcm (%zeroed (str-make 33)))
    ((kr 14) (%addr pcm) 5 (%addr acc) 0 16 7 18 (%bits 40000) 0 0)
    (list reads cells (%values t 43) entries (%dvalues vq1 16) (%dvalues vq2 16) vq-ends floor-end (%values fys 8) (%values ffy 8) (%values fflag 8) (%values v 64)
          (%dvalues out 32) (%dvalues out2 32) (%dvalues m 16) (%dvalues vq2 16) (%dvalues one 8) (%dvalues z 16) (%dvalues x 16)
          (%dvalues y 32) (%dvalues acc 16) (%bytes-of pcm 32))))

(def %agrees?
  (fn (_ engine) (equal? (%trial (Vector from-list %pure) 12345) (%trial (Vector from-list engine) 12345))))

(def %entry ())

; The compiled kernels, built and adopted the first time a stream is
; read, where the toolchain has a backend and they agree.
(def %jit!
  (fn (_)
    (when (null? %entry)
      (set! %entry
        (Compiled make-on-demand (lit vorbis) %pure
          (fn (_)
            (import x/tool/word-form-jit)
            ((prim-ref (lit word-form) (lit jit-make)) %forms %agrees?))
          (fn (_ ks) (set! %k (Vector from-list ks))))))
    ((fn (_ entry) (when (eq? (entry state) (lit interpreted)) (entry compile!))) %entry)))

; --- The Ogg stream ----------------------------------------------------------

(def %ogg-s? (fn (_ p i) (if (int= (%u8 p i) 79) (if (int= (%u8 p (int+ i 1)) 103) (if (int= (%u8 p (int+ i 2)) 103) (int= (%u8 p (int+ i 3)) 83) #f) #f) #f)))

; The granule position at byte AT, -1 when it is all ones.
(def %granule
  (fn (_ p at)
    (if ((fn (self i) (if (int< i 8) (if (int= (%u8 p (int+ at i)) 255) (self (int+ i 1)) #f) #t)) 0)
      -1
      ((fn (_ lo hi)
         (match
           ((int= hi 0) lo)
           ((int= %word-size 8) (int+ lo (int<< hi 32)))
           (#t (%fail "a granule position past 32 bits"))))
       (%u32le p (int+ at 6)) (%u32le p (int+ at 10))))))

; A buffer of N words holding the first KEEP words of OLD.
(def %grown
  (fn (_ old keep n)
    ((fn (_ new) (do (mem-copy (str->ptr new) (str->ptr old) (int* keep %word-size)) new))
     (%words n))))

; The first logical stream's packets in the Ogg stream at P, LEN bytes:
; (DATA STARTS COUNT LAST FIRST-GRANULE FIRST-COUNT), DATA the packets'
; bytes end to end and STARTS COUNT + 1 words, packet I from byte word I to
; word I + 1 of DATA; LAST the last granule position, -1 when no page has
; one; FIRST-GRANULE the granule position of the first page that ends an
; audio packet, and FIRST-COUNT the packets through it, 0 when none does.
(def %ogg
  (fn (_ p len)
    (unless (if (int< 27 len) (%ogg-s? p 0) #f) (%fail "not an Ogg stream: no OggS page"))
    (def data (str-make (int+ len 1)))
    (def d (%addr data))
    ((fn (self at serial out np starts cap last fgran fcount)
       (if (int< len (int+ at 27))
         (list data starts np last fgran fcount)
         (do (unless (%ogg-s? p at) (%fail "a page with no OggS capture pattern"))
             (unless (int= (%u8 p (int+ at 4)) 0) (%fail "an Ogg version other than 0"))
             (def nseg (%u8 p (int+ at 26)))
             (def body (int+ (int+ at 27) nseg))
             (when (int< len body) (%fail "the stream ends early"))
             (def size ((fn (self j s) (if (int< j nseg) (self (int+ j 1) (int+ s (%u8 p (int+ (int+ at 27) j)))) s)) 0 0))
             (when (int< len (int+ body size)) (%fail "the stream ends early"))
             (def ser (%u32le p (int+ at 14)))
             (def ours (if (null? serial) ser serial))
             (if (not (int= ser ours))
               (self (int+ body size) ours out np starts cap last fgran fcount)
               ((fn (self2 j pos out np starts cap)
                  (if (int< j nseg)
                    ((fn (_ l)
                       (mem-copy (int->ptr (int+ d out)) (%at p pos) l)
                       (if (int< l 255)
                         ((fn (_ st cp)
                            (%word! st (int+ np 1) (int+ out l))
                            (self2 (int+ j 1) (int+ pos l) (int+ out l) (int+ np 1) st cp))
                          (if (int< (int+ np 2) cap) starts (%grown starts (int+ np 1) (int* 2 cap)))
                          (if (int< (int+ np 2) cap) cap (int* 2 cap)))
                         (self2 (int+ j 1) (int+ pos l) (int+ out l) np starts cap)))
                     (%u8 p (int+ (int+ at 27) j)))
                    ((fn (_ g)
                       (def first? (if (int= fcount 0) (if (int< g 0) #f (int< 3 np)) #f))
                       (if (int= (int& (%u8 p (int+ at 5)) 4) 0)
                         (self (int+ body size) ours out np starts cap (if (int< g 0) last g)
                               (if first? g fgran) (if first? np fcount))
                         (list data starts np (if (int< g 0) last g) (if first? g fgran) (if first? np fcount))))
                     (%granule p at))))
                0 body out np starts cap)))))
     0 () 0 0 ((fn (_ s) (do (%word! s 0 0) s)) (%words 64)) 64 -1 0 0)))

; --- Reading bits ------------------------------------------------------------
;
; A cursor is four words: the bit read next, the packet's length in bits,
; its address, and 1 once a read has passed its end.

(def %take
  (fn (_ cur n)
    ((fn (_ pos lim)
       (%word! cur 0 (int+ pos n))
       (when (int< lim (int+ pos n)) (%word! cur 3 1))
       ((%kr 0) (%word cur 2) pos lim n 0 0))
     (%word cur 0) (%word cur 1))))

(def %eop? (fn (_ cur) (int= (%word cur 3) 1)))

; The entry of codebook BOOK coded at the cursor, -1 past the packet's end.
(def %decode
  (fn (_ cur book)
    (when (int= (Vector ref 2 book) 0) (%fail "a codebook with no codewords used"))
    ((fn (_ e) (when (int< e 0) (%word! cur 3 1)) e)
     ((%kr 1) (%word cur 2) (%word cur 0) (%word cur 1) (%addr (Vector ref 3 book)) (Vector ref 2 book) (%addr cur)))))

; (F) called N times in turn, its answers as a list.
(def %repeat
  (fn (_ n f) ((fn (self i acc) (if (int< i n) (self (int+ i 1) (pair (f) acc)) (List reverse acc))) 0 ())))

; --- The headers -------------------------------------------------------------

; A header's type byte, TYPE, and "vorbis".
(def %header!
  (fn (_ cur type what)
    (unless (int= (%take cur 8) type) (%fail what))
    ((fn (self l) (when (pair? l) (do (unless (int= (%take cur 8) (first l)) (%fail what)) (self (rest l)))))
     (lit (118 111 114 98 105 115)))))

; The identification header: (CHANNELS RATE BLOCK0 BLOCK1).
(def %ident
  (fn (_ cur)
    (%header! cur 1 "no identification header first")
    (unless (int= (%take cur 32) 0) (%fail "a Vorbis version other than 0"))
    (def channels (%take cur 8))
    (def rate (%take cur 32))
    (%take cur 32)
    (%take cur 32)
    (%take cur 32)
    (def b0 (int<< 1 (%take cur 4)))
    (def b1 (int<< 1 (%take cur 4)))
    (unless (int= (%take cur 1) 1) (%fail "an identification header with no framing bit"))
    (when (int= channels 0) (%fail "no channels"))
    (when (int< rate 1) (%fail "a rate of 0"))
    (when (if (int< b0 64) #t (if (int< 8192 b1) #t (int< b1 b0))) (%fail "block sizes outside 64 to 8192, or the short one longer"))
    (list channels rate b0 b1)))

(def %power-le?
  (fn (_ b d lim) ((fn (self k v) (if (int< k d) (if (int< lim (int* v b)) #f (self (int+ k 1) (int* v b))) #t)) 0 1)))

; The greatest R whose DIMS-th power is no more than ENTRIES (section 9.2.3).
(def %lookup1
  (fn (_ entries dims) ((fn (self r) (if (%power-le? (int+ r 1) dims entries) (self (int+ r 1)) r)) 0)))

; A packed float (section 9.2.2), as a double's bits: a 21-bit mantissa M,
; a 10-bit exponent E biased by 788, a sign; M x 2^(E - 788) is a double
; exactly, its exponent T - 1 + E - 788 when M has T bits, so the bits are
; made directly.  The mantissa's bits below its top one fall in the high
; word, the low word 0.
(def %float32
  (fn (_ cur)
    (def m (%take cur 21))
    (def e (%take cur 10))
    (def s (%take cur 1))
    (if (int= m 0)
      (%bits 0)
      ((fn (_ t)
         ((fn (_ high) (if (int= %word-size 8) (int<< high 32) (Vector of 0 high)))
          (int+ (int<< s 31)
                (int+ (int<< (int+ (int- e 788) (int+ (int- t 1) 1023)) 20)
                      (int<< (int- m (int<< 1 (int- t 1))) (int- 21 t))))))
       (%ilog m)))))

; A codebook's vectors, lookup TYPE 1 or 2, as ENTRIES x DIMS doubles.
(def %lookup
  (fn (_ cur type entries dims)
    (def mn (%float32 cur))
    (def dl (%float32 cur))
    (def vbits (int+ (%take cur 4) 1))
    (def seq (%take cur 1))
    (def lv (if (int= type 1) (%lookup1 entries dims) (int* entries dims)))
    (def mult (%words (%max lv 1)))
    ((fn (self i) (when (int< i lv) (do (%word! mult i (%take cur vbits)) (self (int+ i 1))))) 0)
    (def out (%doubles (%max (int* entries dims) 1)))
    ((%kr 3) (%addr out) (%addr mult) dims lv type seq mn dl 0 entries 0 1 (%bits 0))
    out))

; A codebook (section 3.2.1): (DIMS ENTRIES ROOT TREE VQ), ROOT 0 when no
; entry has a codeword, VQ nil when it has no vectors.
(def %codebook
  (fn (_ cur)
    ; 0x564342, "BCV" read least significant byte first.
    (unless (int= (%take cur 24) 5653314) (%fail "a codebook with no sync pattern"))
    (def dims (%take cur 16))
    (def entries (%take cur 24))
    (def lens (%words (%max entries 1)))
    (def sum
      (if (int= (%take cur 1) 0)
        ((fn (_ sparse)
           ((fn (self i sum)
              (if (int< i entries)
                (if (if (int= sparse 0) #t (int= (%take cur 1) 1))
                  ((fn (_ l) (%word! lens i l) (self (int+ i 1) (int+ sum l))) (int+ (%take cur 5) 1))
                  (do (%word! lens i 0) (self (int+ i 1) sum)))
                sum))
            0 0))
         (%take cur 1))
        ((fn (self at l sum)
           (if (int< at entries)
             ((fn (_ num)
                (when (if (int< entries (int+ at num)) #t (int< 32 l)) (%fail "an ordered codebook whose lengths do not fit"))
                ((fn (self2 i) (when (int< i (int+ at num)) (do (%word! lens i l) (self2 (int+ i 1))))) at)
                (self (int+ at num) (int+ l 1) (int+ sum (int* num l))))
              (%take cur (%ilog (int- entries at))))
             sum))
         0 (int+ (%take cur 5) 1) 0)))
    (when (%eop? cur) (%fail "the setup header ends early"))
    (def tree (%words (int+ (int* 2 sum) 1)))
    (%word! tree 0 0)
    (def av (%words 33))
    ((fn (self i) (when (int< i 33) (do (%word! av i (if (int= i 0) 0 -1)) (self (int+ i 1))))) 0)
    (when (int< ((%kr 2) (%addr lens) entries (%addr tree) (%addr av) 1 0 0 0 0 0) 0)
      (%fail "a codebook whose codeword lengths overflow its tree"))
    (def type (%take cur 4))
    (def vq
      (match
        ((int= type 0) ())
        ((int< type 3) (%lookup cur type entries dims))
        (#t (%fail "a codebook lookup type other than 0, 1 or 2"))))
    (Vector of dims entries (%word tree 0) tree vq)))

; The X values' order, low to high, and each one's neighbours (section
; 9.2.4, 9.2.5): (ORDER LOW HIGH) as vectors of indices.
(def %neighbours
  (fn (_ xs n)
    (def x (fn (_ i) (Vector ref i xs)))
    (def order
      ((fn (self i acc)
         (if (int< i n)
           (self (int+ i 1)
                 ((fn (self2 l) (if (if (pair? l) (int< (x (first l)) (x i)) #f) (pair (first l) (self2 (rest l))) (pair i l))) acc))
           acc))
       0 ()))
    (def near
      (fn (_ i lower?)
        ((fn (self j best)
           (if (int< j i)
             (self (int+ j 1)
                   (if (if lower? (int< (x j) (x i)) (int< (x i) (x j)))
                     (if (int< best 0) j (if (if lower? (int< (x best) (x j)) (int< (x j) (x best))) j best))
                     best))
             best))
         0 -1)))
    (list (Vector from-list order)
          (Vector build n (fn (_ i) (if (int< i 2) 0 (near i #t))))
          (Vector build n (fn (_ i) (if (int< i 2) 0 (near i #f)))))))

; A floor (section 7.2.2): (CLASSES-OF CLASSES MULT XS VALUES ORDER LOW
; HIGH WORDS), each class (DIMS SUBCLASS-BITS MASTER SUBBOOKS).
(def %floor
  (fn (_ cur books)
    (def type (%take cur 16))
    (when (int= type 0) (%fail "floor type 0, which this decoder does not read"))
    (unless (int= type 1) (%fail "a floor type other than 0 or 1"))
    (def parts (%take cur 5))
    (def classes-of (%repeat parts (fn (_) (%take cur 4))))
    (def nclass (int+ ((fn (self l mx) (if (pair? l) (self (rest l) (%max mx (first l))) mx)) classes-of -1) 1))
    (def classes
      (Vector from-list
        (%repeat nclass
          (fn (_)
            (def dims (int+ (%take cur 3) 1))
            (def sub (%take cur 2))
            (def master (if (int< 0 sub) (%take cur 8) -1))
            (list dims sub master (Vector from-list (%repeat (int<< 1 sub) (fn (_) (int- (%take cur 8) 1)))))))))
    (def mult (int+ (%take cur 2) 1))
    (def rb (%take cur 4))
    (def xs
      (Vector from-list
        (pair 0 (pair (int<< 1 rb)
          (List flat-map (fn (_ c) (%repeat (first (Vector ref c classes)) (fn (_) (%take cur rb)))) classes-of)))))
    (def n (Vector length xs))
    (when (int< 65 n) (%fail "a floor of more than 65 points"))
    (def nb (%neighbours xs n))
    (List for-each
      (fn (_ c)
        (List for-each
          (fn (_ b)
            (unless (int< b 0)
              (when (if (int< b (Vector length books)) (int= (Vector ref 2 (Vector ref b books)) 0) #t)
                (%fail "a floor book past the setup's, or with no codewords"))))
          (pair (List ref 2 c) (Vector ->list (List ref 3 c)))))
      (Vector ->list classes))
    ; The same as words for the floor kernels: each partition's class; each
    ; class's dimensions, subclass bits, master and eight subclass books;
    ; the X values, their low and high neighbours, and their order.
    (def w
      (Vector of
        (%wbuf classes-of)
        (%wbuf (List flat-map
                 (fn (_ c) (List append (list (first c) (List ref 1 c) (List ref 2 c)) (Vector ->list (List ref 3 c))
                                        (%repeat (int- 8 (Vector length (List ref 3 c))) (fn (_) -1))))
                 (Vector ->list classes)))
        (%wbuf (Vector ->list xs))
        (%wbuf (Vector ->list (List ref 1 nb)))
        (%wbuf (Vector ->list (List ref 2 nb)))
        (%wbuf (Vector ->list (first nb)))))
    (list (Vector from-list classes-of) classes mult xs n (first nb) (List ref 1 nb) (List ref 2 nb) w)))

; A residue (section 8.6.1): (TYPE BEGIN END SIZE CLASSES CLASSBOOK BOOKS BTAB),
; BOOKS each class's eight books, a pass each, -1 for none, and BTAB the
; same as words, eight a class, for the residue kernel.
(def %residue
  (fn (_ cur)
    (def type (%take cur 16))
    (when (int< 2 type) (%fail "a residue type other than 0, 1 or 2"))
    (def begin (%take cur 24))
    (def end (%take cur 24))
    (def size (int+ (%take cur 24) 1))
    (def classes (int+ (%take cur 6) 1))
    (def classbook (%take cur 8))
    (def cascades
      (%repeat classes
        (fn (_)
          (def low (%take cur 3))
          (def high (if (int= (%take cur 1) 1) (%take cur 5) 0))
          (int+ (int* high 8) low))))
    (def books
      (Vector from-list
        (List map (fn (_ c) (Vector from-list ((fn (self j acc) (if (int< j 8) (self (int+ j 1) (pair (if (int= (int& (int>> c j) 1) 1) (%take cur 8) -1) acc)) (List reverse acc))) 0 ())))
                  cascades)))
    (def btab (%words (int* classes 8)))
    ((fn (self c) (when (int< c classes) (do ((fn (self2 j) (when (int< j 8) (do (%word! btab (int+ (int* c 8) j) (Vector ref j (Vector ref c books))) (self2 (int+ j 1))))) 0) (self (int+ c 1))))) 0)
    (Vector of type begin end size classes classbook books btab)))

; A mapping (section 4.2.4): (STEPS MUX SUBMAPS), STEPS the coupled pairs
; (MAGNITUDE . ANGLE), MUX each channel's submap, each submap (FLOOR .
; RESIDUE).
(def %mapping
  (fn (_ cur channels)
    (unless (int= (%take cur 16) 0) (%fail "a mapping type other than 0"))
    (def submaps (if (int= (%take cur 1) 1) (int+ (%take cur 4) 1) 1))
    (def cb (%ilog (int- channels 1)))
    (def steps
      (if (int= (%take cur 1) 1)
        (%repeat (int+ (%take cur 8) 1)
          (fn (_)
            (def m (%take cur cb))
            (def a (%take cur cb))
            (when (if (int= m a) #t (if (int< m channels) (not (int< a channels)) #t)) (%fail "a coupling step whose channels are not two of the stream's"))
            (pair m a)))
        ()))
    (unless (int= (%take cur 2) 0) (%fail "a mapping whose reserved bits are set"))
    (def mux
      (if (int< 1 submaps)
        (Vector from-list (%repeat channels (fn (_) ((fn (_ s) (if (int< s submaps) s (%fail "a channel's submap past the mapping's"))) (%take cur 4)))))
        (Vector make channels 0)))
    (def subs
      (Vector from-list
        (%repeat submaps
          (fn (_)
            (%take cur 8)
            (def f (%take cur 8))
            (pair f (%take cur 8))))))
    (Vector of steps mux subs)))

; The setup header: (BOOKS FLOORS RESIDUES MAPPINGS MODES), each a vector,
; each mode (BLOCKFLAG . MAPPING).
(def %setup
  (fn (_ cur channels)
    (%header! cur 5 "no setup header third")
    (def books (Vector from-list (%repeat (int+ (%take cur 8) 1) (fn (_) (%codebook cur)))))
    (%repeat (int+ (%take cur 6) 1) (fn (_) (unless (int= (%take cur 16) 0) (%fail "a time-domain transform other than 0"))))
    (def floors (Vector from-list (%repeat (int+ (%take cur 6) 1) (fn (_) (%floor cur books)))))
    (def residues (Vector from-list (%repeat (int+ (%take cur 6) 1) (fn (_) (%residue cur)))))
    (def mappings (Vector from-list (%repeat (int+ (%take cur 6) 1) (fn (_) (%mapping cur channels)))))
    (def modes
      (Vector from-list
        (%repeat (int+ (%take cur 6) 1)
          (fn (_)
            (def flag (%take cur 1))
            (unless (int= (%take cur 16) 0) (%fail "a window type other than 0"))
            (unless (int= (%take cur 16) 0) (%fail "a transform type other than 0"))
            (def m (%take cur 8))
            (unless (int< m (Vector length mappings)) (%fail "a mode's mapping past the setup's"))
            (pair flag m)))))
    (unless (int= (%take cur 1) 1) (%fail "a setup header with no framing bit"))
    (when (%eop? cur) (%fail "the setup header ends early"))
    (Vector of books floors residues mappings modes)))

; --- A block of audio --------------------------------------------------------

; Floor 1's values for one channel at the cursor (section 7.2.3) into the
; words YS: #f when the channel is unused here, or the packet ends first.
(def %floor-read
  (fn (_ cur fl bdesc ys)
    (if (int= (%take cur 1) 0)
      #f
      (do (def range (List ref (int- (List ref 2 fl) 1) (lit (256 128 86 64))))
          (def bits (%ilog (int- range 1)))
          (%word! ys 0 (%take cur bits))
          (%word! ys 1 (%take cur bits))
          (def w (List ref 8 fl))
          (def blk (%wbuf (list (%word cur 2) (%word cur 1) (%addr ys) bdesc (Vector length (List ref 0 fl))
                                (%addr (Vector ref 0 w)) (%addr (Vector ref 1 w)))))
          ((fn (_ pos) (if (int< pos 0) (do (%word! cur 0 (%word cur 1)) (%word! cur 3 1)) (%word! cur 0 pos)))
           (if (%eop? cur) -1 ((%kr 5) (%addr blk) (%word cur 0) 0 0 2 0 0 0 0 0)))
          (not (%eop? cur))))))

; Floor 1's curve from the values YS (section 7.2.4) into the N2 words at
; address V, each an index of the decibel table; FY and FLAG are room for
; the curve kernel.
(def %floor-curve!
  (fn (_ fl ys fy flag v n2)
    (def mult (List ref 2 fl))
    (def w (List ref 8 fl))
    (def blk (%wbuf (list (%addr ys) (%addr fy) (%addr flag) (%addr (Vector ref 2 w)) (%addr (Vector ref 3 w)) (%addr (Vector ref 4 w))
                          (%addr (Vector ref 5 w)) (List ref 4 fl) (List ref (int- mult 1) (lit (256 128 86 64))) mult v n2)))
    ((%kr 15) (%addr blk) 0 0 0 0 0 0 0 0 0 0 0 0)))

; The residue R's vectors at the cursor (section 8.6.2), by the residue
; kernel: VECS the addresses of the doubles each is added into, 0 for one
; not decoded, SIZE values long; BDESC each book's tree, root, vectors and
; dimensions; FMT 0 each partition's vectors interleaved, as residue 0
; codes them, else one after the other.
(def %partitions!
  (fn (_ cur r books bdesc vecs size fmt)
    (def begin (%min (Vector ref 1 r) size))
    (def end (%min (Vector ref 2 r) size))
    (def psize (Vector ref 3 r))
    (def cbook (Vector ref (Vector ref 5 r) books))
    (def cpw (Vector ref 0 cbook))
    (def parts (if (int< begin end) (int/ (int- end begin) psize) 0))
    (when (int= (Vector ref 2 cbook) 0) (%fail "a codebook with no codewords used"))
    (when (int< 0 parts)
      (def nv (List length vecs))
      (def row (int+ parts cpw))
      (def cls (%words (int* nv row)))
      (def vb (%words nv))
      ((fn (self l i) (when (pair? l) (do (%word! vb i (first l)) (self (rest l) (int+ i 1))))) vecs 0)
      (def blk (%words 16))
      ((fn (self l i) (when (pair? l) (do (%word! blk i (first l)) (self (rest l) (int+ i 1)))))
       (list (%word cur 2) (%word cur 1) (%addr (Vector ref 3 cbook)) (Vector ref 2 cbook) cpw (Vector ref 4 r)
             (%addr cls) row (%addr vb) nv begin psize parts (%addr (Vector ref 7 r)) bdesc fmt)
       0)
      ((fn (_ pos) (if (int< pos 0) (do (%word! cur 0 (%word cur 1)) (%word! cur 3 1)) (%word! cur 0 pos)))
       ((%kr 4) (%addr blk) (%word cur 0) 0 0 0 0 0 0 0 0 0)))))

; The residue R for the channels CHANS of a submap: USED says which have a
; floor, RES the address of the channels' doubles, STRIDE apart, N2 a
; channel, and BIG the address of room for them interleaved.
(def %residue!
  (fn (_ cur r books bdesc chans used res stride n2 big)
    (def at (fn (_ c) (int+ res (int* (int* c stride) 8))))
    (if (int= (Vector ref 0 r) 2)
      (when (List any? (fn (_ c) (Vector ref c used)) chans)
        (def m (List length chans))
        (mem-set (int->ptr big) 0 (int* (int* m n2) 8))
        (%partitions! cur r books bdesc (list big) (int* m n2) 1)
        ((fn (self l j) (when (pair? l) (do ((%kr 8) big m j (at (first l)) 0 n2) (self (rest l) (int+ j 1))))) chans 0))
      (%partitions! cur r books bdesc (List map (fn (_ c) (if (Vector ref c used) (at c) 0)) chans) n2 (Vector ref 0 r)))))

; --- The stream --------------------------------------------------------------

; The stream at P, LEN bytes, decoded: (RATE FRAMES PCM).
(def %run
  (fn (_ p len)
    (guard (_ ()) (%jit!))
    (def og (%ogg p len))
    (def d (%addr (List ref 0 og)))
    (def starts (List ref 1 og))
    (def count (List ref 2 og))
    (when (int< count 3) (%fail "fewer than three header packets"))
    (def cur (%words 4))
    (def open!
      (fn (_ i)
        (%word! cur 0 0)
        (%word! cur 1 (int* 8 (int- (%word starts (int+ i 1)) (%word starts i))))
        (%word! cur 2 (int+ d (%word starts i)))
        (%word! cur 3 0)))
    (open! 0)
    (def id (%ident cur))
    (open! 1)
    (%header! cur 3 "no comment header second")
    (open! 2)
    (def channels (List ref 0 id))
    (def b0 (List ref 2 id))
    (def b1 (List ref 3 id))
    (def setup (%setup cur channels))
    (def books (Vector ref 0 setup))
    (def floors (Vector ref 1 setup))
    (def residues (Vector ref 2 setup))
    (def mappings (Vector ref 3 setup))
    ; Each book as the residue kernel reads it: its tree, root, vectors
    ; (0 for none) and dimensions; a residue's book must have vectors.
    (def bdesc (%words (int* 4 (%max (Vector length books) 1))))
    ((fn (self b)
       (when (int< b (Vector length books))
         ((fn (_ bk)
            (%word! bdesc (int* 4 b) (%addr (Vector ref 3 bk)))
            (%word! bdesc (int+ (int* 4 b) 1) (Vector ref 2 bk))
            (%word! bdesc (int+ (int* 4 b) 2) (if (null? (Vector ref 4 bk)) 0 (%addr (Vector ref 4 bk))))
            (%word! bdesc (int+ (int* 4 b) 3) (Vector ref 0 bk)))
          (Vector ref b books))
         (self (int+ b 1))))
     0)
    ((fn (self i)
       (when (int< i (Vector length residues))
         ((fn (_ r)
            ((fn (self2 l) (when (pair? l) (do (List for-each (fn (_ b) (unless (int< b 0) (do (unless (int< b (Vector length books)) (%fail "a residue book past the setup's")) (when (null? (Vector ref 4 (Vector ref b books))) (%fail "a residue book with no vectors"))))) (Vector ->list (first l))) (self2 (rest l)))))
             (Vector ->list (Vector ref 6 r)))
            (unless (int< (Vector ref 5 r) (Vector length books)) (%fail "a residue classbook past the setup's")))
          (Vector ref i residues))
         (self (int+ i 1))))
     0)
    (def modes (Vector ref 4 setup))
    (def mbits (%ilog (int- (Vector length modes) 1)))
    ; A packet's mode, or nil when it is not audio.
    (def mode-of
      (fn (_ i)
        (open! i)
        (if (int= (%word cur 1) 0) ()
          (if (int= (%take cur 1) 1) ()
            ((fn (_ m) (if (int< m (Vector length modes)) (Vector ref m modes) ())) (%take cur mbits))))))
    ; The frames each packet finishes: (TOTAL . THROUGH), THROUGH those by
    ; the end of the first page with a granule position.
    (def counted
      ((fn (self i pn total through)
         (if (int< i count)
           ((fn (_ md)
              (if (null? md)
                (self (int+ i 1) pn total (if (int< i (List ref 5 og)) total through))
                ((fn (_ n)
                   ((fn (_ t) (self (int+ i 1) n t (if (int< i (List ref 5 og)) t through)))
                    (if (int= pn 0) total (int+ total (int+ (int>> pn 2) (int>> n 2))))))
                 (if (int= (first md) 1) b1 b0))))
            (mode-of i))
           (pair total through)))
       3 0 0 0))
    (def total (first counted))
    (def shift (if (int= (List ref 5 og) 0) 0 (int- (rest counted) (List ref 4 og))))
    (def lo (%max shift 0))
    (def hi (if (int< (List ref 3 og) 0) total (%min total (int+ (List ref 3 og) shift))))
    (def frames (%max (int- hi lo) 0))
    (def half (int>> b1 1))
    (def res (%doubles (int* channels half)))
    (def big (%doubles (int* channels half)))
    (def fv (%words half))
    (def ysw (Vector build channels (fn (_ c) (%words 65))))
    (def fy (%words 65))
    (def flag (%words 65))
    (def z (%doubles half))
    (def acc (%zeroed (%doubles half)))
    (def ya (%doubles (int* channels b1)))
    (def yb (%doubles (int* channels b1)))
    (def pcm (%zeroed (str-make (int+ (int* 2 frames) 1))))
    (def tb0 (%tables %kr b0))
    (def tb1 (if (int= b1 b0) tb0 (%tables %kr b1)))
    (def db (%addr (%db!)))
    (def sc (%bits (Float / 32768 channels)))
    (def chans (fn (_ c) (int+ (%addr res) (int* (int* c half) 8))))
    ; The block at the cursor, N samples, windowed into the doubles at
    ; address Y, a channel every B1.
    (def block!
      (fn (_ n prevf nextf mapping y)
        (def n2 (int>> n 1))
        (def steps (Vector ref 0 mapping))
        (def mux (Vector ref 1 mapping))
        (def subs (Vector ref 2 mapping))
        (def used
          (Vector from-list
            ((fn (self c acc)
               (if (int< c channels)
                 (self (int+ c 1)
                       (pair (%floor-read cur (Vector ref (first (Vector ref (Vector ref c mux) subs)) floors) (%addr bdesc) (Vector ref c ysw)) acc))
                 (List reverse acc)))
             0 ())))
        ((fn (self l) (when (pair? l) (do (when (if (Vector ref (first (first l)) used) #t (Vector ref (rest (first l)) used)) (do (Vector set! (first (first l)) #t used) (Vector set! (rest (first l)) #t used))) (self (rest l))))) steps)
        (mem-set (str->ptr res) 0 (int* (int* channels half) 8))
        ((fn (self s)
           (when (int< s (Vector length subs))
             (%residue! cur (Vector ref (rest (Vector ref s subs)) residues) books (%addr bdesc)
                        ((fn (self2 c acc) (if (int< c 0) acc (self2 (int- c 1) (if (int= (Vector ref c mux) s) (pair c acc) acc)))) (int- channels 1) ())
                        used (%addr res) half n2 (%addr big))
             (self (int+ s 1))))
         0)
        ((fn (self l) (when (pair? l) (do ((%kr 7) (chans (first (first l))) (chans (rest (first l))) 0 n2 0 0 0) (self (rest l))))) (List reverse steps))
        (def tb (if (int= n b0) tb0 tb1))
        (def q (int>> n 2))
        (def long? (int= n b1))
        (def lshort? (if long? (int= prevf 0) #f))
        (def rshort? (if long? (int= nextf 0) #f))
        (def ls (if lshort? (int- (int>> n 2) (int>> b0 2)) 0))
        (def le (if lshort? (int+ (int>> n 2) (int>> b0 2)) n2))
        (def rs (if rshort? (int- (int* 3 (int>> n 2)) (int>> b0 2)) n2))
        (def re (if rshort? (int+ (int* 3 (int>> n 2)) (int>> b0 2)) n))
        (def lw (%addr (List ref 4 (if lshort? tb0 tb))))
        (def rw (%addr (List ref 4 (if rshort? tb0 tb))))
        ((fn (self c)
           (when (int< c channels)
             (def s (chans c))
             (if (Vector ref c used)
               (do (%floor-curve! (Vector ref (first (Vector ref (Vector ref c mux) subs)) floors) (Vector ref c ysw) fy flag (%addr fv) n2)
                   ((%kr 6) s (%addr fv) db 0 n2))
               (mem-set (int->ptr s) 0 (int* n2 8)))
             ((%kr 9) s (%addr z) (%addr (List ref 1 tb)) (%addr (List ref 0 tb)) n2 q 0)
             ((%kr 10) (%addr z) (%addr (List ref 3 tb)) q 1 0 0 0 0 0)
             ((%kr 11) (%addr z) (%addr (List ref 2 tb)) s n2 q 0)
             ((%kr 12) s (int+ y (int* (int* c b1) 8)) n2 ls le rs re lw rw 0)
             (self (int+ c 1))))
         0)))
    (Heap collect)
    ((fn (self i pn at ya yb)
       (when (int< i count)
         ; x collects only where told: a sweep every 64 packets keeps a long
         ; stream's garbage bounded; the buffers are all held here.
         (when (int= (int& i 63) 0) (Heap collect))
         ((fn (_ md)
            (if (null? md)
              (self (int+ i 1) pn at ya yb)
              (do (def n (if (int= (first md) 1) b1 b0))
                  (def prevf (if (int= (first md) 1) (%take cur 1) 0))
                  (def nextf (if (int= (first md) 1) (%take cur 1) 0))
                  (block! n prevf nextf (Vector ref (rest md) mappings) (%addr ya))
                  (if (int= pn 0)
                    (self (int+ i 1) n at yb ya)
                    ((fn (_ cnt)
                       ((fn (self2 c)
                          (when (int< c channels)
                            ((%kr 13) (%addr acc) (int+ (%addr yb) (int* (int* c b1) 8)) pn (int+ (%addr ya) (int* (int* c b1) 8)) n 0 cnt (int- (int>> n 2) (int>> pn 2)))
                            (self2 (int+ c 1))))
                        0)
                       ((%kr 14) (%addr pcm) (int- at lo) (%addr acc) 0 cnt 0 frames sc 0 0)
                       (self (int+ i 1) n (int+ at cnt) yb ya))
                     (int+ (int>> pn 2) (int>> n 2)))))))
          (mode-of i))))
     3 0 0 ya yb)
    (Heap collect)
    (list (List ref 1 id) frames pcm)))

(def-class Vorbis ()
  (doc "Ogg Vorbis files read in pure x-lang (Vorbis I, floor 1): any channels and block sizes, every residue type and channel coupling, as one channel of signed 16-bit samples for x/audio/mixer, as (Wav decode) answers."
    (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"4f67675300020000000000000000010000000000000000000000011e01766f72626973000000000244ac0000000000000000000000000000b801\")) (Vorbis format (first r) 0 (List ref 2 r)))" "(44100 2 0)")
    (see decode))
  (static
    (method format (self (param s STRING "Bytes holding an Ogg Vorbis stream")
                         . (param span INTEGER "START, then LENGTH: which bytes of s; default all of s"))
      (doc "The stream's frames a second, channels, and frames a channel by the last page's granule position, from the identification header, without decoding; frames is 0 when no page names one. Give LENGTH for a stream held in a buffer: s's own length is measured to its first NUL, and an Ogg stream has many. Raises a label 'value when the bytes are not Ogg Vorbis."
        (returns LIST "(RATE CHANNELS FRAMES)")
        (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"4f67675300020000000000000000010000000000000000000000011e01766f72626973000000000244ac0000000000000000000000000000b801\")) (Vorbis format (first r) 0 (List ref 2 r)))" "(44100 2 0)"))
      (def sp (%span s span))
      (def og (%ogg (%at (str->ptr s) (first sp)) (first (rest sp))))
      (when (int< (List ref 2 og) 1) (%fail "no identification header"))
      (def starts (List ref 1 og))
      (def cur (%words 4))
      (%word! cur 0 0)
      (%word! cur 1 (int* 8 (%word starts 1)))
      (%word! cur 2 (%addr (List ref 0 og)))
      (%word! cur 3 0)
      (def id (%ident cur))
      (list (List ref 1 id) (List ref 0 id) (%max (List ref 3 og) 0)))
    (method decode (self (param s STRING "Bytes holding an Ogg Vorbis stream")
                         . (param span INTEGER "START, then LENGTH, as for format"))
      (doc "The sound as one channel: each frame the mean of its channels times 32768, rounded down and held to -32768 to 32767, signed, little-endian, the form (Mixer sample!) takes, cut to the frames the granule positions name. Vorbis names no loop or root note, so both are nil. Raises a label 'value naming what is wrong with a stream that is not Ogg Vorbis, ends early, or uses floor type 0."
        (returns LIST "(RATE FRAMES PCM LOOP ROOT): PCM a buffer of FRAMES x 2 bytes; LOOP and ROOT nil")
        (example "(guard (e (Err label e)) (Vorbis decode \"not a stream at all, too short\"))" "'value"))
      (def sp (%span s span))
      (def r (%run (%at (str->ptr s) (first sp)) (first (rest sp))))
      (list (first r) (List ref 1 r) (List ref 2 r) () ()))))

(doc (provide audio/vorbis Vorbis)
  (example "(do (import x/codec/bytes) (let ((r (Bytes of-hex \"4f67675300020000000000000000010000000000000000000000011e01766f72626973000000000244ac0000000000000000000000000000b801\"))) (Vorbis format (first r) 0 (List ref 2 r))))" "(44100 2 0)")
  "Ogg Vorbis files read in pure x-lang: (Vorbis decode s) answers the sound as one channel of signed 16-bit samples, as (Wav decode) does, and (Vorbis format s) its rate, channels and frames.")
