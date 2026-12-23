-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def firstAccepted (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ : G) : Option G :=
  ((List.range T).find? (fun i => A (R₀ + off i))).map (fun i => R₀ + off i)

def hits (off : ℕ → G) (T : ℕ) (A : G → Bool) (r : G) : ℕ :=
  (Finset.univ.filter (fun R₀ => firstAccepted off T A R₀ = some r)).card

variable (off : ℕ → G) (T : ℕ) (wt : (G → Bool) → ℝ)

def bern (p : ℝ) (A : G → Bool) : ℝ := ∏ x, if A x then p else 1 - p

omit [AddCommGroup G] [DecidableEq G] in
theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : G → Bool) : 0 ≤ bern p A :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith

omit [AddCommGroup G] in
theorem bern_sum (p : ℝ) : ∑ A : G → Bool, bern p A = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : G) (b : Bool) => if b then p else 1 - p)]
  simp

end ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
