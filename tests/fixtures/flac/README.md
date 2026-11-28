# FLAC test files

From the IETF CELLAR working group's FLAC test files,
<https://github.com/ietf-wg-cellar/flac-test-files>, directory `subset/`, at
commit aa7b0c6cf32994c106ae517a08134c28a96ff5b2. Licence: CC0-1.0, as that
repository states. Each is renamed here to a short name without spaces; the
bytes are unchanged.

| File | Name in `subset/` |
|---|---|
| `14-wasted-bits.flac` | 14 - wasted bits.flac |
| `22-12-bit.flac` | 22 - 12 bit per sample.flac |
| `23-8-bit.flac` | 23 - 8 bit per sample.flac |
| `38-3-channels.flac` | 38 - 3 channels (3.0).flac |
| `60-mono.flac` | 60 - mono audio.flac |
| `61-predictor-overflow-16.flac` | 61 - predictor overflow check, 16-bit.flac |
| `64-rice-escape-zero.flac` | 64 - rice partitions with escape code zero.flac |

Every file's STREAMINFO block carries an MD5 of its decoded samples; the
specs compare `(Flac samples)` with it.
