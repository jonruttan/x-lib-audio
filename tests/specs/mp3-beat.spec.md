# MP3 decode: two tones beating
# @weight 3

The files are from Wikimedia Commons (tests/fixtures/mp3/README.md names
each, its page and its licence). An MP3 file carries no checksum of its
samples, so the case checks what the sound is.

## decode

### 438 Hz on the left and 442 Hz on the right beat four times a second

The sound is the left tone alone, the right tone alone, then both, about
three seconds each.  In one channel the two together swell and fade four
times a second.  The first 72000 bytes, about nine and a half seconds,
are decoded: where a sound starts after 100 quiet frames, in frames at
44100 a second, is near 0, 3 s and 6 s, then every 11025 frames or so.

```x
(do (import audio/mp3)
  ((fn (_ f) ((fn (_ d) (%spec-onsets (List ref 2 d) (List ref 1 d) 1000 100)) (Mp3 decode (first f) 0 72000)))
   (%spec-file "tests/fixtures/mp3/beat-438-442.mp3")))
```
---
    (17 132314 264610 270229 281259 292280 303308 314331 325357 336382 347409 358430 369459 380478 391461 402532 413555)
