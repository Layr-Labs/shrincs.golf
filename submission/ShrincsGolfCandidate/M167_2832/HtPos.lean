import ShrincsGolfCandidate.M167_2832.ParamsFts
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Hypertree position (`HtPos.lean`)
-/

namespace ShrincsGolfCandidate.M167_2832

/-! ### Hypertree position -/

/-- Hypertree leaf coordinates `(lf0, lf1, lf2, lf3) ∈ 960 × 960 × 512 × 422`. -/
abbrev HTPos := Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × Fin (htN 3)

/-- Packed 38-bit integer representation `lf0 | (lf1 << 10) | (lf2 << 20) | (lf3 << 29)`. -/
def htPosToNat (p : HTPos) : Nat :=
  p.1.val + p.2.1.val * 2 ^ 10 + p.2.2.1.val * 2 ^ 20 + p.2.2.2.val * 2 ^ 29

def htPosToBV (p : HTPos) : BitVec 38 := BitVec.ofNat 38 (htPosToNat p)

theorem htPosToNat_lt (p : HTPos) : htPosToNat p < 2 ^ 38 := by
  have h0 : p.1.val < 960 := p.1.isLt
  have h1 : p.2.1.val < 960 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  have h3 : p.2.2.2.val < 422 := p.2.2.2.isLt
  unfold htPosToNat; omega

theorem htPosToBV_toNat (p : HTPos) : (htPosToBV p).toNat = htPosToNat p := by
  unfold htPosToBV; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (htPosToNat_lt p)]

theorem htLeaf_htPosToNat_0 (p : HTPos) : htLeaf 0 (htPosToNat p) = p.1.val := by
  have h0 : p.1.val < 960 := p.1.isLt
  change (htPosToNat p / 2 ^ 0) % 2 ^ 10 = p.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_1 (p : HTPos) : htLeaf 1 (htPosToNat p) = p.2.1.val := by
  have h0 : p.1.val < 960 := p.1.isLt
  have h1 : p.2.1.val < 960 := p.2.1.isLt
  change (htPosToNat p / 2 ^ 10) % 2 ^ 10 = p.2.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_2 (p : HTPos) : htLeaf 2 (htPosToNat p) = p.2.2.1.val := by
  have h0 : p.1.val < 960 := p.1.isLt
  have h1 : p.2.1.val < 960 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  change (htPosToNat p / 2 ^ 20) % 2 ^ 9 = p.2.2.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_3 (p : HTPos) : htLeaf 3 (htPosToNat p) = p.2.2.2.val := by
  have h0 : p.1.val < 960 := p.1.isLt
  have h1 : p.2.1.val < 960 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  have h3 : p.2.2.2.val < 422 := p.2.2.2.isLt
  change (htPosToNat p / 2 ^ 29) % 2 ^ 9 = p.2.2.2.val
  unfold htPosToNat; omega

theorem htPosToNat_inj {p q : HTPos} (h : htPosToNat p = htPosToNat q) : p = q := by
  have h0 : p.1.val = q.1.val := by rw [← htLeaf_htPosToNat_0 p, ← htLeaf_htPosToNat_0 q, h]
  have h1 : p.2.1.val = q.2.1.val := by rw [← htLeaf_htPosToNat_1 p, ← htLeaf_htPosToNat_1 q, h]
  have h2 : p.2.2.1.val = q.2.2.1.val := by rw [← htLeaf_htPosToNat_2 p, ← htLeaf_htPosToNat_2 q, h]
  have h3 : p.2.2.2.val = q.2.2.2.val := by rw [← htLeaf_htPosToNat_3 p, ← htLeaf_htPosToNat_3 q, h]
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))

theorem card_htPos : Fintype.card HTPos = HT_INST := by
  simp only [Fintype.card_prod, Fintype.card_fin, htN, HT_INST]

end ShrincsGolfCandidate.M167_2832
