# Vorbis: Ogg Vorbis streams read as one channel of signed 16-bit samples
# @weight 3

The streams are from Wikimedia Commons (tests/fixtures/vorbis/README.md
names each, its page and its licence). A Vorbis stream carries no
checksum of its samples, so each case checks what the sound is. The
expected rates and channels are read by hand from each identification
header, and the frames from the granule position of each stream's last
page.

## format

### the identification header's rate and channels, and the last granule

```x
(do (import audio/vorbis)
  (List map (fn (_ name) ((fn (_ f) (Vorbis format (first f) 0 (rest f))) (%spec-file (Str8 append "tests/fixtures/vorbis/" name ".ogg"))))
            (list "sine-440" "clicks-mono-88k" "beat-438-442" "left-right")))
```
---
    ((44100 2 441000) (88200 1 705600) (44100 2 705601) (44100 2 485475))

## decode

### every frame the granule positions name

```x
(do (import audio/vorbis)
  (List map (fn (_ name) ((fn (_ f) ((fn (_ d) (list (first d) (List ref 1 d))) (Vorbis decode (first f) 0 (rest f)))) (%spec-file (Str8 append "tests/fixtures/vorbis/" name ".ogg"))))
            (list "sine-440" "clicks-mono-88k" "beat-438-442" "left-right")))
```
---
    ((44100 441000) (88200 705600) (44100 705601) (44100 485475))

### a 440 Hz tone rises through zero 440 times a second

Ten seconds of the tone hold 4400 cycles; a walk that counts a rise only
after a negative sample can miss the one at the first frame, so the count
is 4399 or 4400.

```x
(do (import audio/vorbis)
  ((fn (_ f) ((fn (_ d) ((fn (_ r) (if (< 4398 r) (< r 4401) #f)) (%spec-rises (List ref 2 d) (List ref 1 d)))) (Vorbis decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/vorbis/sine-440.ogg")))
```
---
    #t

### a click track's clicks one second apart

Where each click starts, in frames at 88200 a second: eight clicks, each
within two frames of a whole second.

```x
(do (import audio/vorbis)
  ((fn (_ f) ((fn (_ d) (%spec-onsets (List ref 2 d) (List ref 1 d) 1000 8820)) (Vorbis decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/vorbis/clicks-mono-88k.ogg")))
```
---
    (1 88201 176402 264601 352801 441001 529200 617401)

### no loop and no root note

```x
(do (import audio/vorbis)
  ((fn (_ f) (rest (rest (rest (Vorbis decode (first f) 0 (rest f))))))
   (%spec-file "tests/fixtures/vorbis/sine-440.ogg")))
```
---
    (() ())

## errors

### bytes that are not an Ogg stream

```x
(do (import audio/vorbis)
  (guard (e (Err text e))
    (Vorbis decode "RIFF....WAVEfmt " 0 16)))
```
---
    "Vorbis: not an Ogg stream: no OggS page"
