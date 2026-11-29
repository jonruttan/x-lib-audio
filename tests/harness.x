; # x-lib-audio -- audio on x-lang
;
; ## tests/harness.x -- what the spec harness adds to the dialect
;
; @author [Jon Ruttan](jonruttan@gmail.com)
; @copyright 2026 Jon Ruttan
; @license MIT No Attribution (MIT-0)
;
; The bundle kit's generator writes tests/lib/harness.gen.x: the dialect
; bundle.xon declares, the bundle's lib/ on the import path, then this
; file.  Each spec imports the modules it tests.  Specs run from the
; bundle's root, so a fixture is named from there.

(import x/sys/file)
(import x/sys/gc)
(import x/core/doors int& str-byte-ref)

; The bytes of the file at PATH and how many: (BYTES . LENGTH).
(def %spec-file (fn (_ path) (pair (File read-all path) (Assoc get (lit size) (File stat path)))))

; For the FLAC fixture at PATH: whether the MD5 of (Flac samples) is
; STREAMINFO's, and whether (Flac decode) answers as many frames as
; (Flac samples).
(def %spec-flac-check
  (fn (_ path)
    (import audio/flac)
    (import x/codec/md5)
    (def f (%spec-file path))
    (def info (Flac format (first f) 0 (rest f)))
    (def r (Flac samples (first f) 0 (rest f)))
    (def d (Flac decode (first f) 0 (rest f)))
    (list (str=? (Md5 hex-n (List ref 1 r) (* (first r) (* (List ref 1 info) (/ (+ (List ref 2 info) 7) 8)))) (Flac md5 (first f) 0 (rest f)))
          (= (first r) (List ref 1 d)))))

; Sample I of PCM, signed 16-bit little-endian.
(def %spec-sample
  (fn (_ pcm i)
    ((fn (_ v) (if (< v 32768) v (- v 65536)))
     (+ (str-byte-ref pcm (* 2 i)) (* 256 (str-byte-ref pcm (+ 1 (* 2 i))))))))

; How many times samples FROM to TO (not TO) of PCM rise through zero.  The
; walks here make garbage a sample, so each collects as it goes.
(def %spec-rises
  (fn (_ pcm from to)
    ((fn (self i prev count)
       (if (< i to)
         ((fn (_ s) (when (= (int& i 32767) 0) (Heap collect)) (self (+ i 1) s (if (< prev 0) (if (< s 0) count (+ count 1)) count)))
          (%spec-sample pcm i))
         count))
     from 0 0)))

; The frames among the N samples of PCM where a sound starts: a sample past
; LEVEL either way after GAP frames that were not.
(def %spec-onsets
  (fn (_ pcm n level gap)
    ((fn (self i quiet acc)
       (if (< i n)
         ((fn (_ s) (when (= (int& i 32767) 0) (Heap collect))
            (if (if (< level s) #t (< s (- 0 level)))
              (self (+ i 1) 0 (if (< quiet gap) acc (pair i acc)))
              (self (+ i 1) (+ quiet 1) acc)))
          (%spec-sample pcm i))
         (List reverse acc)))
     0 gap ())))
