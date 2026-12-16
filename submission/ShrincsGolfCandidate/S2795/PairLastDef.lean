-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairDef
import ShrincsGolfCandidate.S2795.Cover
/-!
# The last round of the few-time layer: 4 leaves, code (9,14,19)/20 with the guard (`LDef.lean`)

`cL p t h` is the share of the last round's targets (4 leaves, 143 words) at owner `t` that the signatures with owner `t` cover. `LReal.lean` links it to
`coveredLast` of `Cover.lean`. All owner loads are read from three maxima (`U`): a word is covered exactly if each digit is below its maximum (`meet_iff`).
-/
namespace P512L
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open ShrincsGolfCandidate.S2795 (agr digitsOf cap words words_spec words_length)
open Finset

/-- Last leaf and word of a signature or target. -/
abbrev SigL := Fin 4 × Fin 143
/-- Digit `d` of word `k`. -/
def dg (k : Fin 143) (d : ℕ) : ℕ := (digitsOf 14 k.val).getD d 0
/-- Signature `y` with the target's owner gives what target `x` needs at level `d` (2 is the guard): `meets` or `leafSent` of `Cover.lean`. -/
def meetL (d : ℕ) (x y : SigL) : Prop :=
  (agr 2 d x.1.val y.1.val ∧ (¬ agr 2 (d + 1) x.1.val y.1.val ∨ dg x.2 d ≤ dg y.2 d)) ∨ d = 2 ∧ dg x.2 2 = 0 ∧ agr 2 1 x.1.val y.1.val ∧ dg y.2 1 = cap 14 1

variable {I : Type} [Fintype I] [DecidableEq I]
section
attribute [local instance 10] Classical.propDecidable
/-- **The last-round value**: covered share at owner `t`; `p` are the owners of the signatures, `h` their last leaves and words. -/
noncomputable def cL (p : I → Owner) (t : Owner) (h : I → SigL) : ℚ := umean SigL fun x => if ∀ d < 3, ∃ i, p i = t ∧ meetL d x (h i) then 1 else 0
end
/-- **`Φ` after the middle rounds** (`midV cL 0` of `R0Chain.lean`). -/
noncomputable def lastP (p : I → Owner) (t t' : Owner) : ℚ := umean (I → SigL) fun h => cL p t h * cL p t' h
/-- **`Ψ` after the middle rounds** (`midX cL 0`): no other path is left. -/
def lastO (_ : I → Owner) (_ : Owner) : ℚ := 0

/-! ### Words -/
theorem dg_spec (k : Fin 143) : dg k 0 ≤ 9 ∧ dg k 1 ≤ 14 ∧ dg k 2 ≤ 19 ∧ dg k 0 + dg k 1 + dg k 2 = 20 := by
  revert k; unfold dg; decide +kernel

/-- Words with digits below `a`, `b`, `c`. -/
def nQ (a b c : ℕ) : ℕ := ∑ k : Fin 143, if dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c then 1 else 0

/-- Largest level-0 digit plus one that `y` gives to targets at leaf `l`; same for level 1 and the guard. -/
def u0 (l : Fin 4) (y : SigL) : ℕ := if l.val / 2 = y.1.val / 2 then dg y.2 0 + 1 else 10
def u1 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 1 + 1 else if l.val / 2 = y.1.val / 2 then 15 else 0
def u2 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 2 + 1 else if l.val / 2 = y.1.val / 2 ∧ dg y.2 1 = 14 then 1 else 0

theorem meet_iff (l : Fin 4) (k : Fin 143) (y : SigL) : (meetL 0 (l, k) y ↔ dg k 0 < u0 l y) ∧ (meetL 1 (l, k) y ↔ dg k 1 < u1 l y) ∧ (meetL 2 (l, k) y ↔ dg k 2 < u2 l y) := by
  obtain ⟨m, v⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := dg_spec k
  obtain ⟨b1, b2, b3, b4⟩ := dg_spec v
  have hl := l.isLt
  have hm := m.isLt
  have c : cap 14 1 = 14 := by decide
  unfold meetL agr u0 u1 u2
  simp only [c, Fin.ext_iff]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The three maxima over the signatures `M`. -/
def U0 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u0 l (h i)
def U1 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u1 l (h i)
def U2 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u2 l (h i)
/-- Covered words at leaf `l`. -/
def nU (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := nQ (U0 M h l) (U1 M h l) (U2 M h l)

theorem cL_eq (p : I → Owner) (t : Owner) (h : I → SigL) : cL p t h = (∑ l, (nU (clA p t) h l : ℚ)) / 572 := by
  have e : ∀ l k, (∀ d < 3, ∃ i, p i = t ∧ meetL d (l, k) (h i)) ↔ dg k 0 < U0 (clA p t) h l ∧ dg k 1 < U1 (clA p t) h l ∧ dg k 2 < U2 (clA p t) h l := fun l k => by
    unfold U0 U1 U2
    simp only [Finset.lt_sup_iff, clA, mem_filter, mem_univ, true_and]
    simp only [← (meet_iff l k _).1, ← (meet_iff l k _).2.1, ← (meet_iff l k _).2.2]
    constructor
    · exact fun H => ⟨H 0 (by omega), H 1 (by omega), H 2 (by omega)⟩
    · rintro ⟨a, b, c⟩ d hd
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [a, b, c]
  unfold cL umean nU nQ
  simp only [Fintype.sum_prod_type, e, Fintype.card_prod, Fintype.card_fin]
  norm_num
end P512L
