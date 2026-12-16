-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairModel
import ShrincsGolfCandidate.S2795.PairCross

/-!
# Two parted targets in one middle round: definitions shared by the model proof and the kernel program (`Def.lean`)

`I` indexes the `q` signatures. State of a target: `a` signatures with its owner, `b` more in its group, `h` more with its last leaf.
-/
namespace P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open Finset

section
attribute [local instance 10] Classical.propDecidable

/-- First level (0, 1, 2) at which two different leaves part. -/
def dvl (l m : Leaf) : ℕ := if l.val / 4 ≠ m.val / 4 then 0 else if l.val / 2 ≠ m.val / 2 then 1 else 2

variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable def sA (p : I → Owner) (t : Owner) : ℕ := (clA p t).card
noncomputable def sB (p : I → Owner) (t : Owner) : ℕ := (clG p t).card - (clA p t).card
noncomputable def sH (p : I → Owner) (t : Owner) : ℕ := (clL p t).card - (clG p t).card

/-- One middle round for two targets with different owners: mean over the signatures and over the leaf of `t`, sum over the leaf of `t'`.
`Φ` is the value of the later rounds. -/
noncomputable def pairRound (Φ : (I → Owner) → Owner → Owner → ℚ) (p : I → Owner) (t t' : Owner) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean Leaf fun l => ∑ m : Leaf,
    frc p t l r v * frc p t' m r v * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)

/-- Local law of one target: `x` hits at its leaf. -/
def K1OK (q : ℕ) (K1 : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x : ℕ), Fintype.card Z ≤ q → x ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v => if (univ.filter fun i => r i = l).card = x then frZ M l r v else 0) ≤
      K1 M.card (Fintype.card Z - M.card) x

/-- Local law of one target at `l`: `x` hits at `l` and `y` hits at another leaf `m`, which parts from `l` at level `d`. -/
def KDOK (q : ℕ) (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : Leaf) (x y : ℕ), l ≠ m → Fintype.card Z ≤ q → x + y ≤ Fintype.card Z →
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ (univ.filter fun i => r i = m).card = y then frZ M l r v else 0) ≤
      KD (dvl l m) M.card (Fintype.card Z - M.card) x y

/-- Exponential family for two targets with the same last leaf and different groups. -/
structure Fam where
  E : ℕ → ℕ → ℚ
  be : ℚ
  e1 : ℚ
  e0 : ℚ

structure Fam.Ok (q : ℕ) (f : Fam) : Prop where
  E0 : ∀ x y, x + y ≤ q → 0 ≤ f.E x y
  be0 : 0 ≤ f.be
  e10 : 0 ≤ f.e1
  e00 : 0 < f.e0

/-- Bound M1: `H` signatures share the last leaf but neither group, `C` have another last leaf. -/
def m1B (fs : List Fam) (a b a' b' H C : ℕ) : ℚ := (fs.map fun f => f.E a a' * f.be ^ (b + b') * f.e1 ^ H * f.e0 ^ C).sum

/-- Merge term: both targets choose the same leaf. -/
def mrg (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) (a b a' b' : ℕ) : ℚ := ∑ x ∈ range (a + b + 1), ∑ y ∈ range (a' + b' + 1),
  K1 a b x * K1 a' b' y * f.E x y * f.e0 ^ (a + b - x + (a' + b' - y))
/-- Weight of a signature in the last-leaf class of one target, and of one in no class. -/
def Fam.v (f : Fam) : ℚ := (7 * f.e0 + f.be) / 8
def Fam.u (f : Fam) : ℚ := (7 * f.e0 + f.e1) / 8

abbrev Tab := ℕ → ℕ → ℕ → ℚ
/-- Bound D0: products of one-target tables plus merge terms. `C` signatures are in no class of either target. -/
def d0B (K1 : ℕ → ℕ → ℕ → ℚ) (Ws : List Tab) (fs : List Fam) (a b h a' b' h' C : ℕ) : ℚ :=
  (Ws.map fun W => W a b h * W a' b' h').sum + (fs.map fun f => mrg K1 f a b a' b' * f.v ^ (h + h') * f.u ^ C).sum

/-- `Φ` obeys the bound D0 for all pairs with different last leaves (so the two classes of same last leaf are disjoint). -/
def D0OK (q : ℕ) (Φ : (I → Owner) → Owner → Owner → ℚ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ p t t', t.2.2 ≠ t'.2.2 → Φ p t t' ≤
    B (sA p t) (sB p t) (sH p t) (sA p t') (sB p t') (sH p t') (q - (clL p t).card - (clL p t').card)
/-- `Φ` obeys the bound M1 for all pairs with the same last leaf and different groups. -/
def M1OK (q : ℕ) (Φ : (I → Owner) → Owner → Owner → ℚ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ p t t', t.2.2 = t'.2.2 → t.2 ≠ t'.2 → Φ p t t' ≤
    B (sA p t) (sB p t) (sA p t') (sB p t') ((clL p t).card - (clG p t).card - (clG p t').card) (q - (clL p t).card)

/-! ### One-target sums -/
/-- Local table with weight `κ` for each hit at the other leaf. -/
def mK (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (κ : ℚ) (d a b x : ℕ) : ℚ := ∑ y ∈ range (a + b - x + 1), κ ^ y * KD d a b x y
/-- Mean over the `h` signatures with the target's last leaf (weight `κ` at the other leaf) and the `o` others. -/
def barK (κ : ℚ) (F : Tab) (x h o : ℕ) : ℚ := ∑ j ∈ range (h + 1), (h.choose j : ℚ) * (6 + κ) ^ (h - j) / 8 ^ h *
  ∑ k ∈ range (o + 1), (bw o k : ℚ) / 8 ^ o * F x j k
def alK (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (κ : ℚ) (F : Tab) (q d a b h : ℕ) : ℚ :=
  ∑ x ∈ range (a + b + 1), mK KD κ d a b x * barK κ F x h (q - a - b - h)

/-- A one-target table for load `q`: nonnegative, increasing in the last coordinate, at most a factor `κ` per step there. -/
structure TabOk (q : ℕ) (κ : ℚ) (F : Tab) : Prop where
  k1 : 1 ≤ κ
  nn : ∀ a b h, a + b + h ≤ q → 0 ≤ F a b h
  mono : ∀ a b h, a + b + h + 1 ≤ q → F a b h ≤ F a b (h + 1)
  clo : ∀ a b h, a + b + h + 1 ≤ q → F a b (h + 1) ≤ κ * F a b h

/-- `N` is the next table: Cauchy-Schwarz over the levels 0, 1, 2 at which the two leaves part (4, 2, 1 leaves). -/
def NextOk (KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (q : ℕ) (κ : ℚ) (F N : Tab) : Prop := ∀ a b h, a + b + h ≤ q → 0 ≤ N a b h ∧
  4 * alK KD κ F q 0 a b h ^ 2 + 2 * alK KD κ F q 1 a b h ^ 2 + alK KD κ F q 2 a b h ^ 2 ≤ N a b h ^ 2
end
end P512S
