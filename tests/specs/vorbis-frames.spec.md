# Vorbis decode: every frame of each stream
# @weight 3

The streams are from Wikimedia Commons (tests/fixtures/vorbis/README.md
names each, its page and its licence). A Vorbis stream carries no
checksum of its samples, so each case checks what the sound is. The
expected rates and channels are read by hand from each identification
header, and the frames from the granule position of each stream's last
page.

## decode

### every frame the granule positions name

```x
(do (import audio/vorbis)
  (List map (fn (_ name) ((fn (_ f) ((fn (_ d) (list (first d) (List ref 1 d))) (Vorbis decode (first f) 0 (rest f)))) (%spec-file (Str8 append "tests/fixtures/vorbis/" name ".ogg"))))
            (list "sine-440" "clicks-mono-88k" "beat-438-442" "left-right")))
```
---
    ((44100 441000) (88200 705600) (44100 705601) (44100 485475))

### no loop and no root note

```x
(do (import audio/vorbis)
  ((fn (_ f) (rest (rest (rest (Vorbis decode (first f) 0 (rest f))))))
   (%spec-file "tests/fixtures/vorbis/sine-440.ogg")))
```
---
    (() ())

