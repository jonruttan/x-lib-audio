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
