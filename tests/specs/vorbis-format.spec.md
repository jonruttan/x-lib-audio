# Vorbis: the header and what is not a stream
# @weight 1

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

## errors

### bytes that are not an Ogg stream

```x
(do (import audio/vorbis)
  (guard (e (Err text e))
    (Vorbis decode "RIFF....WAVEfmt " 0 16)))
```
---
    "Vorbis: not an Ogg stream: no OggS page"
