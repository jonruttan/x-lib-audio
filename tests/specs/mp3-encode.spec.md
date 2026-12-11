# MP3 encode: a sound written as MPEG-1 Layer III, and read back
# @weight 2

A sound in the form decode answers, written as one channel of MPEG-1
Layer III at a constant bit rate and read back with decode.  MP3 is
lossy, so the cases check what the file holds and where its sound falls,
not each sample.  mpg123 1.33 decodes the files these cases make with no
warning, to exactly the frames written, and its samples differ from the
source's by 79 dB under a sine's level at 32 kbps, 92 at 96 and 100 at
320.

## encode

### the Info frame names the bit rate, the frames, this encoder, its delay and its padding

300 frames at 44100 Hz and 96 kbps take two audio frames: 300 + 528 (the
encoder's delay) + 529 (the decoder's) is 1357, past 1152.  Each frame is
144000 x 96 / 44100 = 313 bytes rounded down, and the remainders, 20700
a frame, do not reach 44100 in two frames, so none is padded; the file
is three frames, 939 bytes.  The header is FF FB, then bit rate index 7
(96 kbps) at 44100 Hz (index 0) with no padding, 0x70, and a single
channel, 0xC0.  The Info header follows the 17 bytes of side information,
at 21, "Info" in ASCII, with the frames, 2, at 29; the LAME tag starts at
141 with this encoder's name, "audio/mp3", and holds the delay, 528, and
the padding, 2304 - 528 - 300 = 1476, in 12 bits each at 162: 0x210
and 0x5C4, bytes 0x21, 0x05 and 0xC4.

```x
(do (import audio/mp3) (import x/codec/bytes)
  (def r (Mp3 encode 44100 300 (first (Bytes zeros 600)) () ()))
  (def b (first r))
  (def at (fn (_ l) (List map (fn (_ i) (+ 0 (str-byte-ref b i))) l)))
  (list (List ref 2 r) (Mp3 format b 0 (List ref 2 r))
        (at (list 0 1 2 3)) (at (list 21 22 23 24)) (at (list 29 30 31 32)) (at (list 141 142 143 144 145 146 147 148 149)) (at (list 162 163 164))))
```
---
    (939 (44100 1 300) (255 251 112 192) (73 110 102 111) (0 0 0 2) (97 117 100 105 111 47 109 112 51) (33 5 196))

### at 32 kbps the Info frame takes the least bit rate that holds it

A 32 kbps frame at 44100 Hz is 104 bytes, short of the 177 that Xing's
header and the LAME tag take; 48 kbps is 156 bytes, and 56 kbps (182
bytes) the least that holds them: index 4, 0x40.  The audio frames
that follow are at 32 kbps, index 1.  Decode still answers the frames
written.

```x
(do (import audio/mp3) (import x/codec/bytes)
  (def r (Mp3 encode 44100 300 (first (Bytes zeros 600)) () () 'bitrate 32))
  (def b (first r))
  (list (+ 0 (str-byte-ref b 2)) (+ 0 (str-byte-ref b 182)) (+ 0 (str-byte-ref b 183)) (List ref 1 (Mp3 decode b 0 (List ref 2 r)))))
```
---
    (64 255 251 300)

### a loop and a root note go in an ID3v2.4 tag and read back

300 frames of silence: a loop from 100 to 250 is LOOPSTART 100 and
LOOPLENGTH 150, and a loop over every frame, from 0 to 300, still fits.
With neither the file starts at the frame header, FF.

```x
(do (import audio/mp3) (import x/codec/bytes)
  (def pcm (first (Bytes zeros 600)))
  (def back (fn (_ r) ((fn (_ d) (list (+ 0 (str-byte-ref (first r) 0)) (List ref 1 d) (List ref 3 d) (List ref 4 d))) (Mp3 decode (first r) 0 (List ref 2 r)))))
  (list (back (Mp3 encode 44100 300 pcm (list 100 250) 60))
        (back (Mp3 encode 48000 300 pcm (list 0 300) ()))
        (back (Mp3 encode 32000 300 pcm () 72))
        (back (Mp3 encode 44100 300 pcm () ()))))
```
---
    ((73 300 (100 250) 60) (73 300 (0 300) ()) (73 300 () 72) (255 300 () ()))

### a 440 Hz tone comes back at its pitch

A second of a sine at half of full scale, at 96 kbps.  From frame 4000
to 40000 the tone rises through zero at cycles 40 to 399 (cycle K at
frame 100.227K), 360 times.

```x
(do (import audio/mp3) (import x/codec/bytes) (import x/core/doors mem-set str->ptr ptr->int int->ptr)
  (def n 44100)
  (def pcm (first (Bytes zeros (* 2 n))))
  (def p (ptr->int (str->ptr pcm)))
  (def w (Float / (Float * (Float * 2 (Float pi)) 440) 44100))
  ((fn (self i)
     (when (< i n)
       (when (= (int& i 16383) 0) (Heap collect))
       ((fn (_ v) (mem-set (int->ptr (+ p (* 2 i))) (int& v 255) 1) (mem-set (int->ptr (+ p (+ 1 (* 2 i)))) (int& (/ (+ v 65536) 256) 255) 1))
        (Float ->int (Float floor (Float * 16384 (Float sin (Float * w i))))))
       (self (+ i 1))))
   0)
  (def r (Mp3 encode 44100 n pcm () ()))
  (def d (Mp3 decode (first r) 0 (List ref 2 r)))
  (list (List ref 1 d) (%spec-rises (List ref 2 d) 4000 40000)))
```
---
    (44100 360)

### a rate other than 32, 44.1 or 48 kHz, a loop outside the frames, a root past 127, a bit rate Layer III has not and floating point raise

```x
(do (import audio/mp3)
  (def try (fn (_ f) (guard (e (Err text e)) (f))))
  (list (try (fn (_) (Mp3 encode 8000 1 "ab" () ())))
        (try (fn (_) (Mp3 encode 44100 4 "abcdefgh" (list 2 9) ())))
        (try (fn (_) (Mp3 encode 44100 4 "abcdefgh" () 128)))
        (try (fn (_) (Mp3 encode 44100 4 "abcdefgh" () () 'bitrate 100)))
        (try (fn (_) (Mp3 encode 44100 4 "abcdefgh" () () 'float)))
        (try (fn (_) (Mp3 encode 44100 4 "abcdefgh" () () 'quality 3)))))
```
---
    ("Mp3: a rate other than 32000, 44100 or 48000" "Mp3: a loop outside the frames" "Mp3: a root note outside 0 to 127" "Mp3: a bit rate other than 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256 or 320" "Mp3: an option 'float: the encoder takes 16-bit samples" "Mp3: an option other than 'bitrate KBPS")
