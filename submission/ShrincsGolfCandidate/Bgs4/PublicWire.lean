import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Transmitted signature format (`2,881 B`)

For `bgs9l5-2883` + gate carry (`2,881 B`), `PUB_BYTES = S_BYTES = 2,881` directly: there is no hole or compaction stub.
The identity transforms `widen` and `compact` are kept so `PublicScheme` and `PublicSecure`
instantiate uniformly with `Normalized _ := True`.

* `widen w`: `id w` (transmitted signature equals internal wire).
* `compact s`: `id s` (internal wire equals transmitted signature).
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- Transmitted signature equals the internal `2,881 B` wire. -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES := w

/-- Transmitted form of the internal `2,881 B` wire. -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES := s

/-- Every `2,881 B` wire is already normalized (`PUB_BYTES = S_BYTES`). -/
def Normalized (_s : Bytes S_BYTES) : Prop := True

theorem widen_getLsbD (w : Bytes PUB_BYTES) (i : Nat) :
    (widen w).getLsbD i = w.getLsbD i := rfl

theorem compact_getLsbD (s : Bytes S_BYTES) (i : Nat) :
    (compact s).getLsbD i = s.getLsbD i := rfl

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := rfl

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := trivial

theorem widen_compact (s : Bytes S_BYTES) (_hs : Normalized s) : widen (compact s) = s := rfl

theorem widen_injective : Function.Injective widen := fun _ _ h => h

end ShrincsGolfCandidate.Bgs4.PublicWire
