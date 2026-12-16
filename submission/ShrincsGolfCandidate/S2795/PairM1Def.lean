-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairM2Step

/-!
# Step M1: two targets with the same last leaf and different groups, one middle round (definitions)

State: `a`, `b` for `t` and `a'`, `b'` for `t'` (owner, rest of the group); `H` signatures with the same last leaf in neither group; `C` others.
-/
namespace P512S
open Finset

/-- A one-target table for step M1: increasing in the last two coordinates, at most a factor `κ` per step in the middle one. -/
structure YClo (q : ℕ) (κ : ℚ) (Y : Tab) : Prop extends YOk q Y where
  k1 : 1 ≤ κ
  clo : ∀ a b h, a + b + h + 1 ≤ q → Y a (b + 1) h ≤ κ * Y a b h

/-- One target, different next leaves that part at level `d`: weight `κ` for each hit of its group at the other leaf. -/
def alM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (κ : ℚ) (Y : Tab) (q d a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), mK KD κ d a b x * barK 1 Y x h (q - a - b - h)

/-- `N` absorbs the seven other leaves (Cauchy-Schwarz over the levels 0, 1, 2). -/
def NextM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (q : ℕ) (κ : ℚ) (Y N : Tab) : Prop := ∀ a b h, a + b + h ≤ q → 0 ≤ N a b h ∧
  4 * alM KD κ Y q 0 a b h ^ 2 + 2 * alM KD κ Y q 1 a b h ^ 2 + alM KD κ Y q 2 a b h ^ 2 ≤ N a b h ^ 2

/-- Same next leaf: hits of the two groups. -/
def mgM (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), ∑ y ∈ range (a' + b' + 1), K1 a b x * K1 a' b' y * E0 x y

/-- Value of step M1 before the fit. -/
def m1V (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (N : Tab) (a b a' b' H C : ℕ) : ℚ :=
  mgM K1 E0 a b a' b' * ((7 + e2) / 8) ^ H * ((7 + e1) / 8) ^ C + N a b H * N a' b' H

/-- The family `f` covers the same next leaf. -/
structure FitS (q : ℕ) (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (f : Fam) : Prop where
  fit : ∀ a b a' b', a + b + (a' + b') ≤ q → mgM K1 E0 a b a' b' ≤ f.E a a' * f.be ^ (b + b')
  h1 : (7 + e2) / 8 ≤ f.e1
  h0 : (7 + e1) / 8 ≤ f.e0

/-- The family `f` covers the different next leaves, through `N a b h ≤ g a * β ^ b * γ ^ h`. -/
structure FitD (q : ℕ) (N : Tab) (g : ℕ → ℚ) (γ : ℚ) (f : Fam) : Prop where
  fit : ∀ a b h, a + b + h ≤ q → N a b h ≤ g a * f.be ^ b * γ ^ h
  E : ∀ a a', a + a' ≤ q → g a * g a' ≤ f.E a a'
  g0 : ∀ a, 0 ≤ g a
  be0 : 0 ≤ f.be
  y0 : 0 ≤ γ
  h1 : γ ^ 2 ≤ f.e1
  h0 : 1 ≤ f.e0
end P512S
