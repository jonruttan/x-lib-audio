# MP3 test files

Wikimedia Commons' own MP3 versions of the four sounds in
tests/fixtures/vorbis/, as the Commons API lists them among each file's
derivatives. Each is renamed here to a short name; the bytes are
unchanged. An MP3 version carries its source file's licence, and each
source page names its author and licence.

| File | Source page | Licence | Bytes |
|---|---|---|---|
| `clicks-mono-88k.mp3` | [Audacity click track one per second for eight seconds mono88khz32bitfloat.ogg](https://commons.wikimedia.org/wiki/File:Audacity_click_track_one_per_second_for_eight_seconds_mono88khz32bitfloat.ogg) | Public domain (PD-self), by 84user | 38449 |
| `sine-440.mp3` | [440 Hz.ogg](https://commons.wikimedia.org/wiki/File:440_Hz.ogg) | Public domain (PD-user), by Pracchia-78 | 88295 |
| `beat-438-442.mp3` | [Beat L438 R442.ogg](https://commons.wikimedia.org/wiki/File:Beat_L438_R442.ogg) | CC0 1.0, by MBAM | 140572 |
| `left-right.mp3` | [Left and right test.ogg](https://commons.wikimedia.org/wiki/File:Left_and_right_test.ogg) | Public domain (PD-ineligible), by Atomicdragon136 | 50882 |

Each was fetched from
`https://upload.wikimedia.org/wikipedia/commons/transcoded/<hash>/<name>.ogg/<name>.ogg.mp3`.
Like Vorbis, MP3 carries no checksum of its samples, so the specs check
what each sound is: a tone's pitch by its zero crossings, and where the
clicks fall.
