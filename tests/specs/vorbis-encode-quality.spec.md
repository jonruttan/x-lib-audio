# Vorbis encode: 'quality
# @weight 2

A sound written as an Ogg Vorbis stream with encode and read back with
decode, as vorbis-encode.spec.md does, at the ends of 'quality.

## encode

### 'quality 0 and 10 are taken

```x
(do (import audio/vorbis) (import x/codec/bytes)
  (def pcm (first (Bytes zeros 600)))
  (List map (fn (_ q) ((fn (_ r) (List ref 1 (Vorbis decode (first r) 0 (List ref 2 r)))) (Vorbis encode 44100 300 pcm () () 'quality q))) (list 0 10)))
```
---
    (300 300)

