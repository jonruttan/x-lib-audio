# Aiff: AIFF and AIFF-C files read as one channel of signed 16-bit samples
# @weight 1

Each file is written out in hex, chunk by chunk, as Apple's Audio
Interchange File Format 1.3 (1989) and its AIFF-C draft (1991) lay them
out: the FORM header with its size, a COMM chunk (in AIFF-C with its
compression and an empty name), an SSND chunk with a zero offset and block
size, and in one case MARK and INST chunks. Every rate is 44100, the
80-bit extended number 400eac44000000000000.

## format

### a 16-bit mono file's rate, channels, bits and frames

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff"))
  (Aiff format (first r) 0 (List ref 2 r)))
```
---
    (44100 1 16 2)

## decode

### big-endian 16-bit samples come out little-endian

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff"))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (first d) (List ref 1 d) (Bytes hex (list (List ref 2 d) 0 4)) (List ref 3 d) (List ref 4 d)))
```
---
    (44100 2 "0040ff7f" () ())

### 8-bit samples are signed, raised to 16 bits, and each frame its channels' mean

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000003041494646434f4d4d000000120002000000010008400eac4400000000000053534e440000000a00000000000000007f01"))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (Bytes hex (list (List ref 2 d) 0 2))))
```
---
    (1 "0040")

### AIFF-C sowt samples are little-endian

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000003841494643434f4d4d000000180001000000020010400eac44000000000000736f7774000053534e440000000c00000000000000000040ff7f"))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (Bytes hex (list (List ref 2 d) 0 4)))
```
---
    "0040ff7f"

### AIFF-C fl32 stereo: each frame the mean times 32768, held to full scale

The frames are (0.25 -0.75) and (1 1).

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000004441494643434f4d4d000000180002000000020020400eac44000000000000666c3332000053534e440000001800000000000000003e800000bf4000003f8000003f800000"))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (Aiff format (first r) 0 (List ref 2 r)) (Bytes hex (list (List ref 2 d) 0 4))))
```
---
    ((44100 2 32 2) "00e0ff7f")

### AIFF-C fl64: a NaN is 0

The frames are 0.5 and a NaN.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex "464f524d0000004441494643434f4d4d000000180001000000020040400eac44000000000000666c3634000053534e440000001800000000000000003fe00000000000007ff8000000000000"))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (Bytes hex (list (List ref 2 d) 0 4)))
```
---
    "00400000"

### the INST chunk's sustain loop, by its MARK markers, and its base note

Markers 1 and 2 sit before frames 1 and 3; the sustain loop runs from
marker 1 to marker 2, forward; the base note is 60.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Bytes of-hex (Str8 append "464f524d0000006c41494646434f4d4d000000120001000000040010400eac4400000000000053534e440000001000000000000000000001000200030004"
                                    "4d41524b00000012000200010000000100000002000000030000494e5354000000143c00007f017f0000000100010002000000000000")))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (List ref 3 d) (List ref 4 d)))
```
---
    (4 (1 3) 60)

### a long file reads as a short one does

8192 frames of big-endian 16-bit samples, alternately 0x4000 and 0xC000:
long enough that the kernel is compiled where the toolchain has a
backend.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def w (Bytes writer))
  (Bytes put w (Bytes of-hex "464f524d0000402e41494646434f4d4d000000120001000020000010400eac4400000000000053534e4400004008"))
  (Bytes put-u32 w 0) (Bytes put-u32 w 0)
  (def e (Bytes writer))
  ((fn (self i) (when (< i 4096) (Bytes put-u16 w 16384) (Bytes put-u16 w 49152) (Bytes put-u16 e 64) (Bytes put-u16 e 192) (self (+ i 1)))) 0)
  (def r (Bytes written w))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (Bytes same? (list (List ref 2 d) 0 16384) (Bytes written e))))
```
---
    (8192 #t)

## what it refuses

### bytes that are not AIFF, a compression it does not read, and a file that ends early raise

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def try (fn (_ hex) (guard (e (Err text e)) ((fn (_ r) (Aiff decode (first r) 0 (List ref 2 r))) (Bytes of-hex hex)))))
  (list (try "524946462800000057415645")
        (try "464f524d0000003841494643434f4d4d000000180001000000020010400eac44000000000000756c6177000053534e440000000c00000000000000000040ff7f")
        (try "464f524d0000003241494646434f4d4d000000120001000000080010400eac4400000000000053534e440000000c000000000000000040007fff")))
```
---
    ("Aiff: not an AIFF file: no FORM AIFF or AIFC header" "Aiff: a compression other than NONE, twos, sowt, fl32 or fl64" "Aiff: the file ends early")

## encode

A sound in the form decode answers, written as a file: an AIFF file of
16-bit big-endian integers, or an AIFF-C file of singles (fl32), with the
FVER chunk AIFF-C asks for first.

### 16-bit samples are written big-endian

The file is the one the decode cases read.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (Bytes hex (Aiff encode 44100 2 (first (Bytes of-hex "0040ff7f")) () ())))
```
---
    "464f524d0000003241494646434f4d4d000000120001000000020010400eac4400000000000053534e440000000c000000000000000040007fff"

### floating point: AIFF-C fl32, each sample over 32768 as a big-endian single

The samples are 16384, -32768 and -1: 0.5, -1 and -2^-15, the singles
3f000000, bf800000 and b8000000.  FVER's timestamp is a2805140; the rate,
8000, is the extended number 400bfa00000000000000; fl32 has an empty name.
Read back, the samples are the ones written.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def r (Aiff encode 8000 3 (first (Bytes of-hex "00400080ffff")) () () 'float))
  (def d (Aiff decode (first r) 0 (List ref 2 r)))
  (list (Bytes hex r) (Aiff format (first r) 0 (List ref 2 r)) (Bytes hex (list (List ref 2 d) 0 6))))
```
---
    ("464f524d0000004c414946434656455200000004a2805140434f4d4d000000180001000000030020400bfa00000000000000666c3332000053534e440000001400000000000000003f000000bf800000b8000000" (8000 1 32 3) "00400080ffff")

### a loop and a root note go in the MARK and INST chunks and read back

A loop with no root writes root 60, which the chunk cannot leave out; a
root with no loop writes no MARK chunk.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def pcm (first (Bytes of-hex "0100020003000400")))
  (def back (fn (_ r) ((fn (_ d) (list (List ref 1 d) (List ref 3 d) (List ref 4 d))) (Aiff decode (first r) 0 (List ref 2 r)))))
  (list (back (Aiff encode 44100 4 pcm (list 1 3) 60))
        (back (Aiff encode 44100 4 pcm (list 0 4) ()))
        (back (Aiff encode 44100 4 pcm () 72))
        (back (Aiff encode 44100 4 pcm (list 1 3) 48 'float))))
```
---
    ((4 (1 3) 60) (4 (0 4) 60) (4 () 72) (4 (1 3) 48))

### a long sound reads back as it was written, as integers and as floating point

8192 frames: long enough that the kernels are compiled where the toolchain
has a backend.

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def w (Bytes writer))
  ((fn (self i) (when (< i 8192) (Bytes put-u16 w (& (* i 4099) 65535)) (self (+ i 1)))) 0)
  (def pcm (Bytes written w))
  (def same (fn (_ r) ((fn (_ d) (list (List ref 1 d) (Bytes same? (list (List ref 2 d) 0 16384) pcm))) (Aiff decode (first r) 0 (List ref 2 r)))))
  (list (same (Aiff encode 44100 8192 (first pcm) () ())) (same (Aiff encode 44100 8192 (first pcm) () () 'float))))
```
---
    ((8192 #t) (8192 #t))

### rates: 1, 2^30 - 1, and each in between that is a power of two or one less, read back

```x
(do (import audio/aiff) (import x/codec/bytes)
  (def rate (fn (_ r) ((fn (_ f) (Aiff format (first f) 0 (List ref 2 f))) (Aiff encode r 1 "ab" () ()))))
  (List map (fn (_ r) (first (rate r))) (list 1 2 3 4 7 8 8000 11025 22050 44100 48000 96000 192000 1073741823)))
```
---
    (1 2 3 4 7 8 8000 11025 22050 44100 48000 96000 192000 1073741823)

### a rate out of range, a loop outside the frames, a root past 127 and another option raise

```x
(do (import audio/aiff)
  (def try (fn (_ f) (guard (e (Err text e)) (f))))
  (list (try (fn (_) (Aiff encode 0 1 "ab" () ())))
        (try (fn (_) (Aiff encode 1073741824 1 "ab" () ())))
        (try (fn (_) (Aiff encode 8000 4 "abcdefgh" (list 2 9) ())))
        (try (fn (_) (Aiff encode 8000 4 "abcdefgh" () 128)))
        (try (fn (_) (Aiff encode 8000 4 "abcdefgh" () () 'mp3)))))
```
---
    ("Aiff: a rate below 1" "Aiff: a rate of 2^30 frames a second or more" "Aiff: a loop outside the frames" "Aiff: a root note outside 0 to 127" "Aiff: an option other than float")
