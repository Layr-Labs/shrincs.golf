-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0

/-!
# Step M2: two targets in one group with different owners, one middle round (definitions)

State: `a`, `a'` signatures with the owner of `t`, `t'`; `c` more in the group; `H` more with the same last leaf. `s = a + a' + c`.
-/
namespace P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Joint law of two owners of one group at the same leaf `l`, with `x` hits at `l`. -/
def TJOK (q : ℕ) (TJ : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M M' : Finset Z) (l : Leaf) (x : ℕ), Disjoint M M' → Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) ≤
      TJ M.card M'.card (Fintype.card Z - M.card - M'.card) x

/-- Second-moment law of one target: the coverage is averaged over the words, then squared. -/
def KSOK (q : ℕ) (KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x y : ℕ), l ≠ m → Fintype.card Z ≤ q → x + y ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then
      (umean (M → Wd) fun v => frZ M l r v) ^ 2 else 0) ≤ KS (dvl l m) M.card (Fintype.card Z - M.card) x y

/-- Sum over the seven other leaves. -/
def ks7 (KS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (a b x y : ℕ) : ℚ := 4 * KS 0 a b x y + 2 * KS 1 a b x y + KS 2 a b x y

/-- `w a a' c x u` is at least the root of the product of the two second moments. -/
def RootOK (q : ℕ) (KS w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop := ∀ a a' c x u, a + a' + c ≤ q → x + u ≤ a + a' + c →
  0 ≤ w a a' c x u ∧ ks7 KS a (a' + c) x u * ks7 KS a' (a + c) u x ≤ w a a' c x u ^ 2

/-- A one-target table that increases in the last two coordinates. -/
structure YOk (q : ℕ) (Y : Tab) : Prop where
  nn : ∀ a b h, a + b + h ≤ q → 0 ≤ Y a b h
  mb : ∀ a b h, a + b + h + 1 ≤ q → Y a b h ≤ Y a (b + 1) h
  mh : ∀ a b h, a + b + h + 1 ≤ q → Y a b h ≤ Y a b (h + 1)

/-- `Φ` obeys the bound M: the two targets have the same owner. -/
def MOK (Φ : (I → Owner) → Owner → Owner → ℚ) (VX : Tab) : Prop := ∀ p t, Φ p t t ≤ VX (sA p t) (sB p t) (sH p t)
/-- `Φ` obeys the bound M2: same group, different owners. -/
def M2OK (Φ : (I → Owner) → Owner → Owner → ℚ) (B : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ p t t', t.2 = t'.2 → t ≠ t' → Φ p t t' ≤ B (sA p t) (sA p t') ((clG p t).card - sA p t - sA p t') (sH p t)

/-- Value of step M2: same next leaf (joint table), different next leaves (roots of second moments). -/
def m2V (TJ : ℕ → ℕ → ℕ → ℕ → ℚ) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (VX Y : Tab) (q a a' c H : ℕ) : ℚ :=
  ∑ x ∈ range (a + a' + c + 1), TJ a a' c x * barK 1 VX x H (q - (a + a' + c) - H) +
  ∑ x ∈ range (a + a' + c + 1), ∑ u ∈ range (a + a' + c - x + 1),
    w a a' c x u * (barK 1 Y x H (q - (a + a' + c) - H) * barK 1 Y u H (q - (a + a' + c) - H))
end
end P512S
