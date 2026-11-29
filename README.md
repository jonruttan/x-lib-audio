# x-lib-audio

Audio for [x-lang](https://github.com/jonruttan/x-lang), written in x: sound
files read as the samples x/audio/mixer plays: AIFF, AIFF-C, FLAC, Ogg
Vorbis and MP3.

x-lib-audio holds the bundle `audio`. It is a library: it has modules and no
entry, so there is nothing to start with `x -l`. A program imports what it
uses.

```x
(import audio/aiff)
(Aiff decode bytes 0 length)
```

## Modules

| Module | Class | |
|---|---|---|
| `audio/aiff` | `Aiff` | AIFF and AIFF-C files: integer PCM of 1 to 32 bits, big- or little-endian (`sowt`), and `fl32`/`fl64` floating point, with the sustain loop and base note |
| `audio/flac` | `Flac` | FLAC streams (RFC 9639): any channels, 4 to 32 bits a sample, every subframe and residual coding; `samples` and `md5` check a stream against STREAMINFO's MD5 |
| `audio/mp3` | `Mp3` | MPEG-1 Layer III files: 32, 44.1 and 48 kHz, one or two channels, every bit rate, long, short and mixed blocks, middle/side and intensity stereo, trimmed to the encoder delay and padding a LAME tag names; MPEG-2, 2.5 and free format are refused |
| `audio/vorbis` | `Vorbis` | Ogg Vorbis streams (Vorbis I): any channels and block sizes, floor 1, every residue type and channel coupling, trimmed to the frames the granule positions name |

Every decoder answers what x-lang's `(Wav decode)` answers,
`(RATE FRAMES PCM LOOP ROOT)`: the sound as one channel of signed 16-bit
little-endian samples, each frame the mean of its channels; the loop as
`(START END)`, `END` past its last frame; and the MIDI note the sound is at.
Either is nil when the file names none.

## Tests

```sh
make test X=/path/to/x
```
