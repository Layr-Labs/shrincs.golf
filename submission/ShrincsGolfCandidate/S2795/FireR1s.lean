-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.FireR1

/-! # Firewall: the steps of round 1 (`FireR1s.lean`) -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

theorem blk_small {d x k : Nat} (hd : k ≤ d) (h : blk 4 d x) : x < 2 ^ (4 - k) :=
  lt_of_lt_of_le (blk_lt h) (Nat.pow_le_pow_right (by decide) (by omega))

/-- A level that the target's owner meets can be marked so. -/
theorem St.mark {U c e0 e1 e0' e1' : Nat} {H : ι → Choice} (h : St U t c e0 e1 H)
    (hm : ∀ r < 14, ∀ d < roundL r, ao e0' e1' r d → ao e0 e1 r d ∨ Amet U t H r d) : St U t c e0' e1' H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · by_cases ha : ao e0' e1' r d
    · exact .inr (.inl ((hm r hr d hd ha).resolve_left h1))
    · exact .inr (.inr ⟨ha, h2⟩)

end ShrincsGolfCandidate.S2795.Fire
