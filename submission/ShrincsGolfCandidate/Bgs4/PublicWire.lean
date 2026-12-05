import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Transmitted signature format (`2,882 B`)

In V5, `PUB_BYTES = S_BYTES = 2,882`, so the transmitted signature format is identical to the internal
wire format of `SchemeCodec` (`widen = id`, `compact = id`, `Normalized _ = True`).
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- Identity widening (`PUB_BYTES = S_BYTES = 2,882`). -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES := w

/-- Identity compaction (`PUB_BYTES = S_BYTES = 2,882`). -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES := s

/-- Every wire is normalized (no hole compaction needed). -/
def Normalized (_s : Bytes S_BYTES) : Prop := True

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := rfl

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := trivial

theorem widen_compact (s : Bytes S_BYTES) (_hs : Normalized s) : widen (compact s) = s := rfl

theorem widen_injective : Function.Injective widen := fun _ _ h => h

end ShrincsGolfCandidate.Bgs4.PublicWire
