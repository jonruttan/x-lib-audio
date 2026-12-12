; sound.x -- Sound: a sound file read by the decoder its first bytes name.
;
; Each format opens with its own mark: "RIFF" and "WAVE" at 8 a WAV file
; (x/codec/wav), "FORM" and "AIFF" or "AIFC" at 8 an AIFF file, "fLaC" a
; FLAC stream, "OggS" an Ogg Vorbis stream, and eleven ones (an MPEG
; audio frame's sync) an MP3 file.  An ID3v2 tag ("ID3", then its size)
; may come first: past it, "fLaC" is a FLAC stream, and anything else an
; MP3 file, whose decoder skips the tag itself.  Each decoder is imported
; the first time a file of its kind is read.
;
; Out comes what that decoder answers, (RATE FRAMES PCM LOOP ROOT), as
; (Wav decode) does.  Bytes no decoder here reads raise a label 'value.
(module audio/sound)

(import x/core/doors int& int+ int- int< int<< int= str-byte-len str-byte-ref)

(def %span
  (fn (_ s span)
    (match
      ((null? span) (list 0 (str-byte-len s)))
      ((null? (rest span)) (list (first span) (int- (str-byte-len s) (first span))))
      (#t (list (first span) (first (rest span)))))))

; The LEN bytes of S from AT hold the bytes of ID at I.
(def %id?
  (fn (_ s at len i id)
    (if (int< len (int+ i (str-byte-len id))) #f
      ((fn (self k)
         (match ((int= k (str-byte-len id)) #t)
                ((int= (str-byte-ref s (int+ at (int+ i k))) (str-byte-ref id k)) (self (int+ k 1)))
                (#t #f)))
       0))))

; Where the bytes past an ID3v2 tag start (section 3.1 of ID3v2.4): ten
; bytes of header, a size in four bytes of seven bits each, and ten more
; when the footer flag is set; 0 when there is no tag.
(def %past-id3
  (fn (_ s at len)
    (def b (fn (_ i) (str-byte-ref s (int+ at i))))
    (if (if (int< 9 len) (%id? s at len 0 "ID3") #f)
      (int+ (int+ 10 (if (int= (int& (b 5) 16) 0) 0 10))
            (int+ (int<< (int& (b 6) 127) 21) (int+ (int<< (int& (b 7) 127) 14) (int+ (int<< (int& (b 8) 127) 7) (int& (b 9) 127)))))
      0)))

; The decoder of the LEN bytes of S from AT: wav, aiff, flac, vorbis or
; mp3, and where the decoder's bytes start.
(def %kind
  (fn (_ s at len)
    (def tag (%past-id3 s at len))
    (match
      ((if (%id? s at len 0 "RIFF") (%id? s at len 8 "WAVE") #f) (list (lit wav) 0))
      ((if (%id? s at len 0 "FORM") (if (%id? s at len 8 "AIFF") #t (%id? s at len 8 "AIFC")) #f) (list (lit aiff) 0))
      ((%id? s at len tag "fLaC") (list (lit flac) tag))
      ((%id? s at len 0 "OggS") (list (lit vorbis) 0))
      ((int< 0 tag) (list (lit mp3) 0))
      ((if (int< 1 len) (if (int= (str-byte-ref s at) 255) (int= (int& (str-byte-ref s (int+ at 1)) 224) 224) #f) #f) (list (lit mp3) 0))
      (#t (Err raise (lit value) "Sound: not a WAV, AIFF, FLAC, Ogg Vorbis or MP3 file" ())))))

(def-class Sound ()
  (doc "A sound file read by the decoder its first bytes name: WAV, AIFF or AIFF-C, FLAC, Ogg Vorbis or MP3, as one channel of signed 16-bit samples for x/audio/mixer, as (Wav decode) answers."
    (example "(do (import x/codec/bytes) (def r (Bytes of-hex \"524946462800000057415645666d74201000000001000100401f0000803e00000200100064617461040000000100ffff\")) (def d (Sound decode (first r) 0 (List ref 2 r))) (list (first d) (List ref 1 d)))" "(8000 2)")
    (see decode))
  (static
    (method kind (self (param s STRING "Bytes holding a sound file")
                       . (param span INTEGER "START, then LENGTH: which bytes of s; default all of s"))
      (doc "Which decoder reads the bytes: wav, aiff, flac, vorbis or mp3, from the first bytes alone. Give LENGTH for a file held in a buffer: s's own length is measured to its first NUL, and a sound file has many. Raises a label 'value when no decoder here reads them."
        (returns SYMBOL "wav, aiff, flac, vorbis or mp3")
        (example "(Sound kind \"fLaC\" 0 4)" "'flac"))
      (def sp (%span s span))
      (first (%kind s (first sp) (first (rest sp)))))
    (method decode (self (param s STRING "Bytes holding a sound file")
                         . (param span INTEGER "START, then LENGTH, as for kind"))
      (doc "The sound, as the decoder its first bytes name answers it: (Wav decode), (Aiff decode), (Flac decode), (Vorbis decode) or (Mp3 decode). Raises a label 'value when no decoder here reads the bytes, or the one that does finds them wrong."
        (returns LIST "(RATE FRAMES PCM LOOP ROOT): PCM a buffer of FRAMES x 2 bytes")
        (example "(guard (e (Err label e)) (Sound decode \"neither a sound file nor long\"))" "'value"))
      (def sp (%span s span))
      (def at (first sp))
      (def len (first (rest sp)))
      (def k (%kind s at len))
      (def from (int+ at (List ref 1 k)))
      (def n (int- len (List ref 1 k)))
      ; Each import starts its own line: the linter reads the imports a
      ; file makes from the lines that open with one.
      (match
        ((eq? (first k) (lit wav))
          (do
            (import x/codec/wav)
            (Wav decode s from n)))
        ((eq? (first k) (lit aiff))
          (do
            (import audio/aiff)
            (Aiff decode s from n)))
        ((eq? (first k) (lit flac))
          (do
            (import audio/flac)
            (Flac decode s from n)))
        ((eq? (first k) (lit vorbis))
          (do
            (import audio/vorbis)
            (Vorbis decode s from n)))
        (#t
          (do
            (import audio/mp3)
            (Mp3 decode s from n)))))))

(doc (provide audio/sound Sound)
  (example "(Sound kind \"OggS\" 0 4)" "'vorbis")
  "A sound file read by the decoder its first bytes name: (Sound decode s) answers what (Wav decode), (Aiff decode), (Flac decode), (Vorbis decode) or (Mp3 decode) does, and (Sound kind s) which of them reads it.")
