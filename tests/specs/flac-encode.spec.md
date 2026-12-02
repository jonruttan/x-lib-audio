# Flac encode: a sound written as a FLAC stream, and read back
# @weight 2

A sound in the form decode answers, written as a stream of one channel of
16-bit samples in blocks of 4096 (RFC 9639).  Each case reads the stream
back with decode.  flac 1.5.0's `flac -t` passes the streams these cases
make, which checks every frame's CRC-8 and CRC-16 and STREAMINFO's MD5;
its `-d --keep-foreign-metadata` writes back the WAV file the "riff"
blocks describe, sampler chunk and all.

## encode

### three equal samples: one frame, its subframe a constant

STREAMINFO with its header is 42 bytes; the frame is 13: a 4-byte header,
frame number 0 in one byte, the block size less one in two (code 7), the
CRC-8, the constant subframe (a byte and the sample), and the CRC-16.  The
MD5 is of the six bytes given, 740ebc95abda44781b3854467564a6f3 by macOS's
md5(1).

```x
(do (import audio/flac) (import x/codec/bytes)
  (def r (Flac encode 8000 3 (first (Bytes of-hex "010001000100")) () ()))
  (def d (Flac decode (first r) 0 (List ref 2 r)))
  (list (List ref 2 r) (Flac format (first r) 0 (List ref 2 r)) (Flac md5 (first r) 0 (List ref 2 r)) (Bytes hex (list (List ref 2 d) 0 6))))
```
---
    (55 (8000 1 16 3) "740ebc95abda44781b3854467564a6f3" "010001000100")

### a block of silence, one of noise and one of a ramp, then a short block

The three ways a subframe is written: the silence a constant, the noise
verbatim, as no predictor makes it shorter, and the ramp a fixed
predictor whose residual is all but nothing.  The last block holds 10
samples.  Read back, every sample is the one written.

```x
(do (import audio/flac) (import x/codec/bytes)
  (def w (Bytes writer))
  (Bytes put w (Bytes zeros 8192))
  ((fn (self i x) (when (< i 4096) (Bytes put-u16 w (& (>> x 7) 65535)) (self (+ i 1) (& (+ (* x 1103515245) 12345) 2147483647)))) 0 1)
  ((fn (self i) (when (< i 4106) (Bytes put-u16 w (& (* i 7) 65535)) (self (+ i 1)))) 0)
  (def pcm (Bytes written w))
  (def r (Flac encode 44100 12298 (first pcm) () ()))
  (def d (Flac decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (Bytes same? (list (List ref 2 d) 0 24596) pcm)))
```
---
    (12298 #t)

### more than 128 frames: the frame numbers take two bytes

129 blocks of silence and one sample: frame numbers past 127 are written
in UTF-8's two-byte form.

```x
(do (import audio/flac) (import x/codec/bytes) (import x/core/doors mem-cmp str->ptr)
  (def pcm (Bytes zeros 1056770))
  (def r (Flac encode 44100 528385 (first pcm) () ()))
  (def d (Flac decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (= 0 (mem-cmp (str->ptr (List ref 2 d)) (str->ptr (first pcm)) 1056770))))
```
---
    (528385 #t)

### a FLAC file read back: the same samples, and STREAMINFO's MD5 the file's own

60-mono.flac (tests/fixtures/flac/README.md) decoded and written again:
227247 frames, as its STREAMINFO says; the samples read back the same,
and the MD5, which the file's own encoder made, is the one written.

```x
(do (import audio/flac) (import x/core/doors mem-cmp str->ptr)
  (def f (%spec-file "tests/fixtures/flac/60-mono.flac"))
  (def d (Flac decode (first f) 0 (rest f)))
  (def r (Flac encode (first d) (List ref 1 d) (List ref 2 d) () ()))
  (def e (Flac decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 e)
        (= 0 (mem-cmp (str->ptr (List ref 2 d)) (str->ptr (List ref 2 e)) 454494))
        (equal? (Flac md5 (first f) 0 (rest f)) (Flac md5 (first r) 0 (List ref 2 r)))))
```
---
    (227247 #t #t)

### a loop and a root note go in a sampler chunk and read back

A loop with no root writes root 60, which the chunk cannot leave out; a
root with no loop writes no loop.

```x
(do (import audio/flac) (import x/codec/bytes)
  (def pcm (first (Bytes of-hex "0100020003000400")))
  (def back (fn (_ r) ((fn (_ d) (list (List ref 1 d) (List ref 3 d) (List ref 4 d))) (Flac decode (first r) 0 (List ref 2 r)))))
  (list (back (Flac encode 44100 4 pcm (list 1 3) 60))
        (back (Flac encode 44100 4 pcm (list 0 4) ()))
        (back (Flac encode 44100 4 pcm () 72))
        (back (Flac encode 44100 4 pcm () ()))))
```
---
    ((4 (1 3) 60) (4 (0 4) 60) (4 () 72) (4 () ()))

### a rate out of range, a loop outside the frames, a root past 127 and floating point raise

```x
(do (import audio/flac)
  (def try (fn (_ f) (guard (e (Err text e)) (f))))
  (list (try (fn (_) (Flac encode 0 1 "ab" () ())))
        (try (fn (_) (Flac encode 1048576 1 "ab" () ())))
        (try (fn (_) (Flac encode 8000 4 "abcdefgh" (list 2 9) ())))
        (try (fn (_) (Flac encode 8000 4 "abcdefgh" () 128)))
        (try (fn (_) (Flac encode 8000 4 "abcdefgh" () () 'float)))))
```
---
    ("Flac: a rate below 1" "Flac: a rate of 2^20 frames a second or more" "Flac: a loop outside the frames" "Flac: a root note outside 0 to 127" "Flac: an option: FLAC holds no floating point")
