# Vorbis decode: a tone's pitch
# @weight 3

The streams are from Wikimedia Commons (tests/fixtures/vorbis/README.md
names each, its page and its licence). A Vorbis stream carries no
checksum of its samples, so the case checks what the sound is.

## decode

### a 440 Hz tone rises through zero 440 times a second

Ten seconds of the tone hold 4400 cycles; a walk that counts a rise only
after a negative sample can miss the one at the first frame, so the count
is 4399 or 4400.

```x
(do (import audio/vorbis)
  ((fn (_ f) ((fn (_ d) ((fn (_ r) (if (< 4398 r) (< r 4401) #f)) (%spec-rises (List ref 2 d) 0 (List ref 1 d)))) (Vorbis decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/vorbis/sine-440.ogg")))
```
---
    #t

