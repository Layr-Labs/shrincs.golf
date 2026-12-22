-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel

open scoped ENNReal NNReal

noncomputable def fr (a b : ℕ) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)

theorem fr_eq_coe (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    fr a b = (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [fr, ENNReal.coe_div (by exact_mod_cast hb), ENNReal.coe_natCast, ENNReal.coe_natCast]

theorem fr_le_fr {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) : fr a b ≤ fr c d := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, ENNReal.coe_le_coe,
    div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb) (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast h

theorem fr_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    fr a b + fr c d = fr (a * d + b * c) (b * d) := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, fr_eq_coe _ (Nat.mul_ne_zero hb hd), ← ENNReal.coe_add,
    div_add_div _ _ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  push_cast; rfl

noncomputable def ip (n : ℕ) : ℝ≥0∞ := ((2 ^ n : ℝ≥0∞))⁻¹

theorem ip_eq_fr (n : ℕ) : ip n = fr 1 (2 ^ n) := by
  simp [ip, fr, one_div]

theorem card_fiber_mod_le (N M y : ℕ) :
    ((Finset.range N).filter (fun x => x % M = y)).card ≤ N / M + 1 := by
  refine (Finset.card_le_card_of_injOn (fun x => x / M) (t := Finset.range (N / M + 1))
    ?_ ?_).trans (Finset.card_range _).le
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
  · intro x hx z hz hxz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hz hxz
    have hx' := Nat.mod_add_div x M
    have hz' := Nat.mod_add_div z M
    rw [hx.2] at hx'
    rw [hz.2, ← hxz] at hz'
    omega

structure Widths where

  Mc : ℕ

  Ma : ℕ

  Ms : ℕ

  M1 : ℕ

  Mpk : ℕ

  Mroot : ℕ

  Mprf : ℕ

  hitNum : ℕ

  hitDen : ℕ

def Widths.Pos (W : Widths) : Prop :=
  W.Mc ≠ 0 ∧ W.Ma ≠ 0 ∧ W.Ms ≠ 0 ∧ W.M1 ≠ 0 ∧ W.Mpk ≠ 0 ∧ W.Mroot ≠ 0 ∧ W.Mprf ≠ 0 ∧ W.hitDen ≠ 0

inductive Tag

  | chainFrac

  | chainSeed

  | chainStep2

  | bgsLeaf

  | merkle

  | bgsTree

  | topRoot

  | hWots

  | prf
  deriving DecidableEq

section MaxForm

variable {ι : Type*} (s : Finset ι) (w Y : ι → ℝ)

end MaxForm

/-! ## 5. Snap-in checks for the Wave D points

Radices and hits from `POST_2937_REPORT.md` §2 / `certify.py` (`--mc`, `--ma`, `--hit`); every other width
is the S2 one (`2^128` seeds, PK, PRF; `2^129` step 1; `2^256` child roots). The cap `c` is the exact
maximum row of `certify.py`. Swapping in the numerals of `LOCK_WAVED.md` is a one-line change. -/

end ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
