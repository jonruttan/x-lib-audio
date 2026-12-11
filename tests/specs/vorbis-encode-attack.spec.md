# Vorbis encode: an impulse and the short blocks
# @weight 2

A sound written as an Ogg Vorbis stream with encode and read back with
decode, as vorbis-encode.spec.md does: here a sound with an attack, which
short blocks keep from spreading.

## encode

### an impulse in silence: short blocks keep its noise within 256 frames

20000 frames of silence but frame 10000, 16384.  Its segment of 128
frames, from 9984, has more than four times the energy of the four before
it, so no long block's window may hold it: the last long block's window
ends by 9984, and the short blocks' windows are 256 frames.  A block whose
window holds only silence decodes to zeros, so only the short windows
holding frame 10000, centred after 9872, sound: every frame before 9744
is 0, and some frame from 9744 to 10255 is not.

```x
(do (import audio/vorbis) (import x/codec/bytes)
  (def w (Bytes writer))
  (Bytes put w (Bytes zeros 20000))
  (Bytes put-u16 w 16384)
  (Bytes put w (Bytes zeros 19998))
  (def pcm (Bytes written w))
  (def r (Vorbis encode 44100 20000 (first pcm) () ()))
  (def d (Vorbis decode (first r) 0 (List ref 2 r)))
  (def at (fn (_ i) (+ (Bytes ref (list (List ref 2 d) 0 40000) (* 2 i)) (Bytes ref (list (List ref 2 d) 0 40000) (+ (* 2 i) 1)))))
  (def any? (fn (self i end) (if (< i end) (if (= (at i) 0) (self (+ i 1) end) #t) #f)))
  (list (List ref 1 d) (any? 0 9744) (any? 9744 10256)))
```
---
    (20000 #f #t)

