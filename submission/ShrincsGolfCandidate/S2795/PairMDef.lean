-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairM2Step

namespace P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

def K2OKm (q : ℕ) (K2 : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x : ℕ), Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v * frZ M l r v else 0) ≤
      K2 M.card (Fintype.card Z - M.card) x

def TSOK (q : ℕ) (TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x z : ℕ), l ≠ m → Fintype.card Z ≤ q → x + z ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = z then frZ M l r v * frZ M m r v else 0) ≤
      TS (dvl l m) M.card (Fintype.card Z - M.card) x z

noncomputable def ownRound (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) (p : I → Owner) (t : Owner) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf, frc p t l r v * frc p t m r v *
    if m = l then Ψ (fun i => shift (p i) (r i)) (shift t l) else Φ (fun i => shift (p i) (r i)) (shift t l) (shift t m)

def OwnOK (Ψ : (I → Owner) → Owner → ℚ) (V : Tab) : Prop := ∀ p t, Ψ p t ≤ V (sA p t) (sB p t) (sH p t)

def cMg (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) (x z H : ℕ) : ℚ := ∑ j ∈ range (H + 1), ∑ k ∈ range (H - j + 1),
  (H.choose j * (H - j).choose k : ℕ) * (6 * f.u) ^ (H - j - k) / 8 ^ H * mrg K1 f x j z k

def mD (K1 : ℕ → ℕ → ℕ → ℚ) (Ws : List Tab) (fs : List Fam) (s x z H O : ℕ) : ℚ :=
  (Ws.map fun W => barK 1 W x H O * barK 1 W z H O).sum +
    (fs.map fun f => cMg K1 f x z H * f.u ^ (s - x - z) * ((6 * f.u + 2 * f.v) / 8) ^ O).sum

def mV (K2 : ℕ → ℕ → ℕ → ℚ) (TS : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (K1 : ℕ → ℕ → ℕ → ℚ) (Ws : List Tab) (fs : List Fam) (V : Tab) (q a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), K2 a b x * barK 1 V x h (q - a - b - h) +
  ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), ks7 TS a b x z * mD K1 Ws fs (a + b) x z h (q - a - b - h)
end
end P512S
