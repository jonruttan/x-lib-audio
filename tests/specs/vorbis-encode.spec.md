# Vorbis encode: a sound written as an Ogg Vorbis stream, and read back
# @weight 2

A sound in the form decode answers, written as an Ogg Vorbis stream of one
channel (Vorbis I) and read back with decode.  Vorbis is lossy, so the
cases check what the stream holds and where its sound falls, not each
sample.  FFmpeg 9.1 decodes the streams these cases make with no warning,
to within a least significant bit of decode's samples.

## encode

### three samples: the header names the rate, one channel and three frames

The last page's granule position is the frames, 3, and decode cuts the
sound to it.

```x
(do (import audio/vorbis) (import x/codec/bytes)
  (def r (Vorbis encode 8000 3 (first (Bytes of-hex "010002000300")) () ()))
  (def d (Vorbis decode (first r) 0 (List ref 2 r)))
  (list (Vorbis format (first r) 0 (List ref 2 r)) (List ref 0 d) (List ref 1 d)))
```
---
    ((8000 1 3) 8000 3)

### a loop and a root note go in the comments and read back

300 frames of silence: a loop from 100 to 250 is LOOPSTART=100 and
LOOPLENGTH=150, and a loop over every frame, from 0 to 300, still fits.

```x
(do (import audio/vorbis) (import x/codec/bytes)
  (def pcm (first (Bytes zeros 600)))
  (def back (fn (_ r) ((fn (_ d) (list (List ref 1 d) (List ref 3 d) (List ref 4 d))) (Vorbis decode (first r) 0 (List ref 2 r)))))
  (list (back (Vorbis encode 44100 300 pcm (list 100 250) 60))
        (back (Vorbis encode 44100 300 pcm (list 0 300) ()))
        (back (Vorbis encode 44100 300 pcm () 72))
        (back (Vorbis encode 44100 300 pcm () ()))))
```
---
    ((300 (100 250) 60) (300 (0 300) ()) (300 () 72) (300 () ()))

### a rate below 1, a loop outside the frames, a root past 127, a quality past 10 and floating point raise

```x
(do (import audio/vorbis)
  (def try (fn (_ f) (guard (e (Err text e)) (f))))
  (list (try (fn (_) (Vorbis encode 0 1 "ab" () ())))
        (try (fn (_) (Vorbis encode 8000 4 "abcdefgh" (list 2 9) ())))
        (try (fn (_) (Vorbis encode 8000 4 "abcdefgh" () 128)))
        (try (fn (_) (Vorbis encode 8000 4 "abcdefgh" () () 'quality 11)))
        (try (fn (_) (Vorbis encode 8000 4 "abcdefgh" () () 'float)))
        (try (fn (_) (Vorbis encode 8000 4 "abcdefgh" () () 'bitrate 96)))))
```
---
    ("Vorbis: a rate below 1" "Vorbis: a loop outside the frames" "Vorbis: a root note outside 0 to 127" "Vorbis: a quality outside 0 to 10" "Vorbis: an option 'float: the encoder takes 16-bit samples" "Vorbis: an option other than 'quality Q")
