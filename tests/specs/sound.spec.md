# Sound: the decoder a file's first bytes name
# @weight 2

The fixtures are the other specs' (each folder's README.md names their
sources). The WAV and AIFF files are written here, each one channel of
two 16-bit frames: the WAV at 8000 a second (1 and -1), the AIFF at 44100.

## kind

### each format by its first bytes

```x
(do (import audio/sound) (import x/codec/bytes)
  (def hex (fn (_ h) ((fn (_ r) (Sound kind (first r) 0 (List ref 2 r))) (Bytes of-hex h))))
  (def file (fn (_ path) ((fn (_ f) (Sound kind (first f) 0 (rest f))) (%spec-file path))))
  (list (hex "524946462800000057415645666d74201000000001000100401f0000803e00000200100064617461040000000100ffff")
        (hex "464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff")
        (file "tests/fixtures/flac/60-mono.flac")
        (file "tests/fixtures/vorbis/clicks-mono-88k.ogg")
        (file "tests/fixtures/mp3/sine-440.mp3")))
```
---
    ('wav 'aiff 'flac 'vorbis 'mp3)

### an ID3v2 tag, then a FLAC stream or MPEG audio

The tag is ten bytes of header holding a size of 0. After it, "fLaC" is a
FLAC stream; a frame sync is MP3.

```x
(do (import audio/sound) (import x/codec/bytes)
  (def hex (fn (_ h) ((fn (_ r) (Sound kind (first r) 0 (List ref 2 r))) (Bytes of-hex h))))
  (list (hex "49443304000000000000664c6143")
        (hex "49443304000000000000fffb90c4")))
```
---
    ('flac 'mp3)

### bytes no decoder here reads

```x
(do (import audio/sound)
  (guard (e (list (Err label e) (Err text e)))
    (Sound kind "MThd: a MIDI file" 0 17)))
```
---
    ('value "Sound: not a WAV, AIFF, FLAC, Ogg Vorbis or MP3 file")

## decode

### each file as its own decoder answers it

The rate and frames, and two samples, of what (Sound decode) answers,
beside the same from the decoder of that kind: the same each time.  The
MP3 is the tone's first 20000 bytes.

```x
(do (import audio/sound) (import audio/flac) (import audio/vorbis) (import audio/mp3)
  (def gist (fn (_ d) (list (first d) (List ref 1 d) (%spec-sample (List ref 2 d) 0) (%spec-sample (List ref 2 d) (- (List ref 1 d) 1)))))
  (def same (fn (_ path n codec) ((fn (_ f) (equal? (gist (Sound decode (first f) 0 n)) (gist (codec (first f) n)))) (%spec-file path))))
  (list (same "tests/fixtures/flac/60-mono.flac" 47782 (fn (_ s n) (Flac decode s 0 n)))
        (same "tests/fixtures/vorbis/clicks-mono-88k.ogg" 7640 (fn (_ s n) (Vorbis decode s 0 n)))
        (same "tests/fixtures/mp3/sine-440.mp3" 20000 (fn (_ s n) (Mp3 decode s 0 n)))))
```
---
    (#t #t #t)

### a WAV file through x/codec/wav

```x
(do (import audio/sound) (import x/codec/bytes)
  ((fn (_ r) ((fn (_ d) (list (first d) (List ref 1 d) (%spec-sample (List ref 2 d) 0) (%spec-sample (List ref 2 d) 1)))
              (Sound decode (first r) 0 (List ref 2 r))))
   (Bytes of-hex "524946462800000057415645666d74201000000001000100401f0000803e00000200100064617461040000000100ffff")))
```
---
    (8000 2 1 -1)
