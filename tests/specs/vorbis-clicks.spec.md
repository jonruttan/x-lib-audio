# Vorbis decode: a click track's timing
# @weight 3

The streams are from Wikimedia Commons (tests/fixtures/vorbis/README.md
names each, its page and its licence). A Vorbis stream carries no
checksum of its samples, so the case checks what the sound is.

## decode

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

