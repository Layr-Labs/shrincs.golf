import ShrincsGolfCandidate.M167_2832.SplitDefs

/-!
# Heavy-path split: bucket law of one round (`SplitLaw.lean`)

The covered fraction `f` of a round goes to the bucket `b = ⌊20 log2 (1 / f)⌋`. `KLaw K` says that the natural number
`K is0 z m j` packs the mean of `f` over `j` hits and bucket `b`, scaled by `2 ^ (77 + 4 z)`, in slot `DM - b` of
width `2 ^ 320`.
-/

namespace ShrincsGolfCandidate.M167_2832.SplitLaw

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPBridge (covProbZ)

/-- Buckets per bit. -/
abbrev RB : Nat := 20
/-- Largest bucket. -/
abbrev DM : Nat := 220
/-- Slots of the value functions: `24 * RB`, because the price is `2 ^ 24`. -/
abbrev JS : Nat := 480
/-- Slot base. -/
abbrev XB : Nat := 2 ^ 320

section
attribute [local instance] Classical.propDecidable

/-- `f` lies in bucket `b`. -/
def InB (f : ℚ) (b : Nat) : Prop := f ^ RB * 2 ^ b ≤ 1 ∧ 1 < f ^ RB * 2 ^ (b + 1)

/-- Mean of the covered fraction over `j` hits and bucket `b`. -/
noncomputable def wgt (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble) (j b : Nat) : ℚ :=
  umean (Z → Nibble) fun r => umean (M → Rk) fun wi =>
    if (Finset.univ.filter fun i : Z => r i = l).card = j ∧ InB (covProbZ is0 word M l r wi) b
    then covProbZ is0 word M l r wi else 0

/-- `n` packs the bucket law of `z` signatures at the node, `m ≤ 6` of them with the target's owner. -/
def KLaw1 (is0 : Bool) {Rk : Type} [Fintype Rk] (word : Rk → ValidCW (if is0 then shape0 else shapeM))
    (z m j n : Nat) : Prop :=
  ∃ w : Nat → Nat, n = ∑ b ∈ Finset.range (DM + 1), w b * XB ^ (DM - b) ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Nibble), Fintype.card Z = z → M.card = m →
      (∀ b, b ≤ DM → wgt is0 word M l j b = (w b : ℚ) / 2 ^ (77 + 4 * z)) ∧
      ∀ b, DM < b → wgt is0 word M l j b = 0

/-- Both round types, loads up to 20. -/
def KLaw (K : Bool → Nat → Nat → Nat → Nat) : Prop :=
  ∀ z m j, z ≤ 20 → m ≤ z → m ≤ 6 → j ≤ z →
    KLaw1 true rkWord0 z m j (K true z m j) ∧ KLaw1 false rkWordM z m j (K false z m j)

end
end ShrincsGolfCandidate.M167_2832.SplitLaw
