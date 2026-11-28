# Vorbis test files

From Wikimedia Commons, each renamed here to a short name; the bytes are
unchanged. Each file's page names its author and licence.

| File | Commons page | Licence | Bytes |
|---|---|---|---|
| `clicks-mono-88k.ogg` | [Audacity click track one per second for eight seconds mono88khz32bitfloat.ogg](https://commons.wikimedia.org/wiki/File:Audacity_click_track_one_per_second_for_eight_seconds_mono88khz32bitfloat.ogg) | Public domain (PD-self), by 84user | 7640 |
| `sine-440.ogg` | [440 Hz.ogg](https://commons.wikimedia.org/wiki/File:440_Hz.ogg) | Public domain (PD-user), by Pracchia-78 | 38073 |
| `beat-438-442.ogg` | [Beat L438 R442.ogg](https://commons.wikimedia.org/wiki/File:Beat_L438_R442.ogg) | CC0 1.0, by MBAM | 42074 |
| `left-right.ogg` | [Left and right test.ogg](https://commons.wikimedia.org/wiki/File:Left_and_right_test.ogg) | Public domain (PD-ineligible), by Atomicdragon136 | 27229 |

A Vorbis stream carries no checksum of its samples, and decoders may
differ in their last bits, so the specs check what each sound is: its
frames against the last page's granule position, a tone's pitch by its
zero crossings, and where the clicks fall.
