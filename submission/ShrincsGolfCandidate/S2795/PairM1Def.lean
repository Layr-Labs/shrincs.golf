-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairM2Step

namespace P512S
open Finset

structure YClo (q : ℕ) (κ : ℚ) (Y : Tab) : Prop extends YOk q Y where
  k1 : 1 ≤ κ
  clo : ∀ a b h, a + b + h + 1 ≤ q → Y a (b + 1) h ≤ κ * Y a b h

def alM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (κ : ℚ) (Y : Tab) (q d a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), mK KD κ d a b x * barK 1 Y x h (q - a - b - h)

def NextM (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (q : ℕ) (κ : ℚ) (Y N : Tab) : Prop := ∀ a b h, a + b + h ≤ q → 0 ≤ N a b h ∧
  4 * alM KD κ Y q 0 a b h ^ 2 + 2 * alM KD κ Y q 1 a b h ^ 2 + alM KD κ Y q 2 a b h ^ 2 ≤ N a b h ^ 2

def mgM (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (a b a' b' : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), ∑ y ∈ range (a' + b' + 1), K1 a b x * K1 a' b' y * E0 x y

def m1V (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (N : Tab) (a b a' b' H C : ℕ) : ℚ :=
  mgM K1 E0 a b a' b' * ((7 + e2) / 8) ^ H * ((7 + e1) / 8) ^ C + N a b H * N a' b' H

structure FitS (q : ℕ) (K1 : ℕ → ℕ → ℕ → ℚ) (E0 : ℕ → ℕ → ℚ) (e2 e1 : ℚ) (f : Fam) : Prop where
  fit : ∀ a b a' b', a + b + (a' + b') ≤ q → mgM K1 E0 a b a' b' ≤ f.E a a' * f.be ^ (b + b')
  h1 : (7 + e2) / 8 ≤ f.e1
  h0 : (7 + e1) / 8 ≤ f.e0

structure FitD (q : ℕ) (N : Tab) (g : ℕ → ℚ) (γ : ℚ) (f : Fam) : Prop where
  fit : ∀ a b h, a + b + h ≤ q → N a b h ≤ g a * f.be ^ b * γ ^ h
  E : ∀ a a', a + a' ≤ q → g a * g a' ≤ f.E a a'
  g0 : ∀ a, 0 ≤ g a
  be0 : 0 ≤ f.be
  y0 : 0 ≤ γ
  h1 : γ ^ 2 ≤ f.e1
  h0 : 1 ≤ f.e0
end P512S
