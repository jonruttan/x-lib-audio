# Flac: FLAC streams read as one channel of signed 16-bit samples
# @weight 3

The streams are the IETF CELLAR working group's FLAC test files
(tests/fixtures/flac/README.md names each, its source and its licence).
Every one carries, in STREAMINFO, the MD5 of its samples as the encoder
made them; each case decodes every sample and compares. The expected rates,
channels, bits and frames are read by hand from the STREAMINFO bytes.

## format

### STREAMINFO's rate, channels, bits and frames

```x
(do (import audio/flac)
  (List map (fn (_ name) ((fn (_ f) (Flac format (first f) 0 (rest f))) (%spec-file (Str8 append "tests/fixtures/flac/" name ".flac"))))
            (list "60-mono" "38-3-channels" "22-12-bit")))
```
---
    ((44100 1 16 227247) (44100 3 16 168210) (44100 2 12 218666))

## samples

Each answers whether the MD5 of (Flac samples) is STREAMINFO's, and whether
(Flac decode) answers as many frames.

### mono audio

```x
(%spec-flac-check "tests/fixtures/flac/60-mono.flac")
```
---
    (#t #t)

### three channels

```x
(%spec-flac-check "tests/fixtures/flac/38-3-channels.flac")
```
---
    (#t #t)

### Rice partitions escaped to zero bits

```x
(%spec-flac-check "tests/fixtures/flac/64-rice-escape-zero.flac")
```
---
    (#t #t)

### a 16-bit predictor whose sum passes 32 bits

```x
(%spec-flac-check "tests/fixtures/flac/61-predictor-overflow-16.flac")
```
---
    (#t #t)

### 8 bits a sample

```x
(%spec-flac-check "tests/fixtures/flac/23-8-bit.flac")
```
---
    (#t #t)

### subframes with wasted bits

```x
(%spec-flac-check "tests/fixtures/flac/14-wasted-bits.flac")
```
---
    (#t #t)

### 12 bits a sample

```x
(%spec-flac-check "tests/fixtures/flac/22-12-bit.flac")
```
---
    (#t #t)

## what it refuses

### bytes that are not FLAC, and a stream that ends early, raise

```x
(do (import audio/flac) (import x/codec/bytes)
  (def try (fn (_ r) (guard (e (Err text e)) (Flac decode (first r) 0 (List ref 2 r)))))
  (def f (%spec-file "tests/fixtures/flac/60-mono.flac"))
  (list (try (Bytes of-hex "524946462800000057415645666d74201000000001000100"))
        (try (list (first f) 0 9000))))
```
---
    ("Flac: not a FLAC stream: no fLaC header" "Flac: the stream ends early")
