-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairLinkA
import ShrincsGolfCandidate.S2795.Cover
/-! # Smaller loads and weights (`PairLinkB.lean`): the part of `PairLinkAll.lean` that needs no table. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000
namespace P512P
set_option linter.unusedSectionVars false
open Finset
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_nonneg)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.S2795 (PairLe)

/-! ### Smaller loads and weights -/
section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
end

/-! ### The weights at round 2 -/
/-- `S` has weights below those of the local tables. -/
structure WtOk (S : St) : Prop where
  e2 : S.e2 ≤ 262144
  e1 : S.e1 ≤ 82688
  b1 : S.n1.be ≤ 168761
  f1 : S.n1.e1 ≤ 90080
  o1 : S.n1.e0 ≤ 67664
  b2 : S.n2.be ≤ 233984
  f2 : S.n2.e1 ≤ 90112
  o2 : S.n2.e0 ≤ 65536
  p : 0 < S.f1.e0 ∧ 0 < S.f2.e0 ∧ 0 < S.n1.e0 ∧ 0 < S.n2.e0
/-- The two families of a pair are different. -/
def Dif (f f' : PD0.FamL) (g g' : ℕ) : Prop := f.be ≠ f'.be ∨ g = g' ∧ ∃ x < 3, ∃ y < 3, nth 0 (nth [] f.E x) y ≠ nth 0 (nth [] f'.E x) y
noncomputable instance (f f' : PD0.FamL) (g g' : ℕ) : Decidable (Dif f f' g g') := inferInstanceAs (Decidable (_ ∨ _))
theorem Dif.ne {f f' : PD0.FamL} {g g' : ℕ} (h : Dif f f' g g') : famQ f g ≠ famQ f' g' := fun e => by
  rcases h with h | ⟨rfl, x, -, y, -, h⟩
  · have := congrArg Fam.be e
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
  · have := congrFun (congrFun (congrArg Fam.E e) x) y
    simp only [famQ] at this
    exact h (by exact_mod_cast (div_left_inj' (by positivity)).mp this)
/-! ### Round 1 -/
variable {I : Type} [Fintype I] [DecidableEq I] {n q : ℕ}
theorem st_le (hI : Fintype.card I = q) (p : I → Owner) (t : Owner) : sA p t + sB p t + sH p t ≤ q := by
  have a := card_le_card (clA_sub p t); have b := card_le_card (clG_sub p t)
  have c : (clL p t).card ≤ q := hI ▸ card_le_univ _
  unfold sA sB sH; omega
end P512P
