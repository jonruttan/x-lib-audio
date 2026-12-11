# x-lib-audio

Audio for [x-lang](https://github.com/jonruttan/x-lang), written in x: sound
files read as the samples x/audio/mixer plays: AIFF, AIFF-C, FLAC, Ogg
Vorbis and MP3.

x-lib-audio holds the bundle `audio`. It is a library: it has modules and no
entry, so there is nothing to start with `x -l`. A program imports what it
uses: `audio/sound` reads any of them, picking the decoder by the file's
first bytes, and each decoder can be imported on its own.

```x
(import audio/sound)
(Sound decode bytes 0 length)
```

## Modules

| Module | Class | |
|---|---|---|
| `audio/aiff` | `Aiff` | AIFF and AIFF-C files: integer PCM of 1 to 32 bits, big- or little-endian (`sowt`), and `fl32`/`fl64` floating point, with the sustain loop and base note; `encode` writes a sound as AIFF (16-bit) or AIFF-C (`fl32`) |
| `audio/flac` | `Flac` | FLAC streams (RFC 9639): any channels, 4 to 32 bits a sample, every subframe and residual coding; `samples` and `md5` check a stream against STREAMINFO's MD5; `encode` writes a sound as one channel of 16-bit samples, fixed predictors and Rice coding, a loop and root kept as a WAV `smpl` chunk |
| `audio/mp3` | `Mp3` | MPEG-1 Layer III files: 32, 44.1 and 48 kHz, one or two channels, every bit rate, long, short and mixed blocks, middle/side and intensity stereo, trimmed to the encoder delay and padding a LAME tag names, the loop and root from ID3v2 TXXX frames LOOPSTART, LOOPLENGTH and ROOT; MPEG-2, 2.5 and free format are refused; `encode` writes a sound as one channel at a constant `'bitrate`, long blocks, one global gain a granule, the bit reservoir, an Info frame whose LAME tag names the delay and padding, a loop and root kept as those TXXX frames |
| `audio/sound` | `Sound` | Any of these, and WAV through x-lang's `x/codec/wav`: the decoder is the one the first bytes name (an ID3v2 tag skipped first); `kind` answers which |
| `audio/vorbis` | `Vorbis` | Ogg Vorbis streams (Vorbis I): any channels and block sizes, floor 1, every residue type and channel coupling, trimmed to the frames the granule positions name, the loop and root from the comments LOOPSTART, LOOPLENGTH and ROOT; `encode` writes a sound as one channel, long and short blocks, steps a psychoacoustic model sets, `'quality` 0 to 10, a loop and root kept as those comments |

Every decoder answers what x-lang's `(Wav decode)` answers,
`(RATE FRAMES PCM LOOP ROOT)`: the sound as one channel of signed 16-bit
little-endian samples, each frame the mean of its channels; the loop as
`(START END)`, `END` past its last frame; and the MIDI note the sound is at.
Either is nil when the file names none.

## Tests

```sh
make test X=/path/to/x
```
