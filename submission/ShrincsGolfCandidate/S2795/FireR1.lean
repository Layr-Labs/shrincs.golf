-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.FireYs

/-! # Firewall: siblings of round 1 (`FireR1.lean`)

Sibling `B` of round 1 (not 0 or 8) is known but not opened. If no group below `B % 8` is full, eight signatures open its children, and
they can be shifted as in later rounds. Otherwise give up round 1 and add a signature that agrees with the target there. -/

namespace ShrincsGolfCandidate.S2795.Fire

open ShrincsGolfCandidate.S2795

theorem agr_fin : ∀ (l : Fin 16) (a : Fin 4) (d : Fin 5), l.val % 4 = 0 → l.val ≠ 0 →
    (0 / 2 ^ (4 - d.val) = (a.val ^^^ l.val) / 2 ^ (4 - d.val) ↔ 0 / 2 ^ (4 - d.val) = l.val / 2 ^ (4 - d.val)) := by decide +kernel
theorem agr_shift (l : Nat) (hl : l < 16) (h4 : l % 4 = 0) (h0 : l ≠ 0) (a : Nat) (ha : a < 4) (d : Nat) (hd : d < 5) :
    agr 4 d 0 (a ^^^ l) ↔ agr 4 d 0 l := agr_fin ⟨l, hl⟩ ⟨a, ha⟩ ⟨d, hd⟩ h4 h0

open Finset
open scoped Classical

variable {j : Nat} {t : Choice}

theorem Kp.mono {U : Nat} {HL HL' Rel Rel' : Nat → Nat → Prop} {c c' : Choice} (h : Kp U t HL Rel c c') (h1 : ∀ r d, HL r d → HL' r d)
    (h2 : ∀ r o, Rel' r o → Rel r o) : Kp U t HL' Rel' c c' :=
  ⟨fun r o a b hr => h.rel r o a b (h2 r o hr), fun r hr d hd hl => h.a r hr d hd fun x => hl (h1 r d x), h.a14, h.l14, h.wd⟩

theorem meets_same {r d : Nat} {f : Choice} (ht : Zt t) (hr : r < 15) (hl : f.leaf r = 0) (hw : f.wd ⟨r, hr⟩ = t.wd ⟨r, hr⟩) : meets r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  unfold Choice.digit Choice.digits; rw [dif_pos hr, dif_pos hr, hw]

end ShrincsGolfCandidate.S2795.Fire
