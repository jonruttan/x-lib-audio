# MP3 decode: a tone's pitch and samples
# @weight 3

The files are from Wikimedia Commons (tests/fixtures/mp3/README.md names
each, its page and its licence). An MP3 file carries no checksum of its
samples, so the cases check what the sound is, and a few samples against
the ones macOS's own decoder (afconvert) answers for the same file.

## decode

### a 440 Hz tone rises through zero 440 times a second

Between seconds 1 and 9 the tone holds 3520 cycles; a walk that starts
mid-cycle can miss one, so the count is 3519 or 3520.  The first and last
second are left out: near the file's ends the encoder's noise crosses
zero too.

```x
(do (import audio/mp3)
  ((fn (_ f) ((fn (_ d) (list (first d) (List ref 1 d) ((fn (_ r) (if (< 3518 r) (< r 3521) #f)) (%spec-rises (List ref 2 d) 44100 396900))
                              (%spec-sample (List ref 2 d) 5000) (%spec-sample (List ref 2 d) 300000)
                              (rest (rest (rest d)))))
              (Mp3 decode (first f) 0 (rest f))))
   (%spec-file "tests/fixtures/mp3/sine-440.mp3")))
```
---
    (44100 442415 #t -10835 15676 (() ()))
