# MP3 decode: a click track's timing
# @weight 3

The files are from Wikimedia Commons (tests/fixtures/mp3/README.md names
each, its page and its licence). An MP3 file carries no checksum of its
samples, so the case checks what the sound is.

## decode

### a click track's clicks one second apart

Where each click starts, in frames at 44100 a second: eight clicks, each
on a whole second.

```x
(do (import audio/mp3)
  ((fn (_ f) ((fn (_ d) (%spec-onsets (List ref 2 d) (List ref 1 d) 1000 4410)) (Mp3 decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/mp3/clicks-mono-88k.mp3")))
```
---
    (1 44101 88201 132301 176401 220501 264601 308701)
