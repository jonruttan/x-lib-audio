# MP3 decode: two channels to one
# @weight 3

The files are from Wikimedia Commons (tests/fixtures/mp3/README.md names
each, its page and its licence). An MP3 file carries no checksum of its
samples, so the case checks what the sound is.

## decode

### a sound in one channel comes out at half its level

Frame 100000 sounds in the left channel only and frame 300000 in the right
only: macOS's own decoder (afconvert) answers -8216 and 0 for the first,
0 and 8103 for the second.  Each frame decoded is the mean of its
channels, so within one of -4108 and 4051.

```x
(do (import audio/mp3)
  ((fn (_ f) ((fn (_ d) (list (List ref 1 d)
                              ((fn (_ s) (if (< -4110 s) (< s -4106) #f)) (%spec-sample (List ref 2 d) 100000))
                              ((fn (_ s) (if (< 4049 s) (< s 4053) #f)) (%spec-sample (List ref 2 d) 300000))))
              (Mp3 decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/mp3/left-right.mp3")))
```
---
    (486464 #t #t)
