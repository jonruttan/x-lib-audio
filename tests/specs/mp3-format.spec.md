# MP3: the frames and what is not MPEG-1 Layer III
# @weight 1

The files are from Wikimedia Commons (tests/fixtures/mp3/README.md names
each, its page and its licence). Each is MPEG-1 Layer III at 44.1 kHz,
two channels, a Xing frame first. The frames a channel are read by hand
from each Xing header's frame count N and its LAME tag's delay D and
padding P: N x 1152 - D - P, but no more than N x 1152 - D - 529, the
decoder's own delay. D is 576 in each; P is 0 but in left-right, 1408.

## format

### the rate, the channels, and the frames the Xing and LAME headers name

N is 385, 308, 615 and 424.

```x
(do (import audio/mp3)
  (List map (fn (_ name) ((fn (_ f) (Mp3 format (first f) 0 (rest f))) (%spec-file (Str8 append "tests/fixtures/mp3/" name ".mp3"))))
            (list "sine-440" "clicks-mono-88k" "beat-438-442" "left-right")))
```
---
    ((44100 2 442415) (44100 2 353711) (44100 2 707375) (44100 2 486464))

## errors

### bytes with no frame

```x
(do (import audio/mp3)
  (guard (e (Err text e))
    (Mp3 decode "RIFF....WAVEfmt " 0 16)))
```
---
    "Mp3: no MPEG audio frame"

### an MPEG-2 Layer III frame header

```x
(do (import audio/mp3) (import x/codec/bytes)
  (guard (e (Err text e))
    ((fn (_ r) (Mp3 format (first r) 0 (List ref 2 r)))
     (Bytes of-hex "fff314c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"))))
```
---
    "Mp3: an MPEG version or layer other than MPEG-1 Layer III"

### an MPEG-1 Layer II frame header

```x
(do (import audio/mp3) (import x/codec/bytes)
  (guard (e (Err text e))
    ((fn (_ r) (Mp3 format (first r) 0 (List ref 2 r)))
     (Bytes of-hex "fffd14c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"))))
```
---
    "Mp3: an MPEG version or layer other than MPEG-1 Layer III"
