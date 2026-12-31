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
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def firstAccepted (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ : G) : Option G :=
  ((List.range T).find? (fun i => A (R₀ + off i))).map (fun i => R₀ + off i)
def shiftA (k : G) (A : G → Bool) : G → Bool := fun x => A (x - k)
def shiftEquiv (k : G) : (G → Bool) ≃ (G → Bool) where
  toFun := shiftA k
  invFun := shiftA (-k)
  left_inv A := funext fun x => by simp [shiftA]
  right_inv A := funext fun x => by simp [shiftA]
def hits (off : ℕ → G) (T : ℕ) (A : G → Bool) (r : G) : ℕ :=
  (Finset.univ.filter (fun R₀ => firstAccepted off T A R₀ = some r)).card
variable (off : ℕ → G) (T : ℕ) (wt : (G → Bool) → ℝ)
def weightedHits (r : G) : ℝ := ∑ A, wt A * (hits off T A r : ℝ)
def bern (p : ℝ) (A : G → Bool) : ℝ := ∏ x, if A x then p else 1 - p
omit [AddCommGroup G] [DecidableEq G] in
theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : G → Bool) : 0 ≤ bern p A :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith
omit [AddCommGroup G] in
theorem bern_sum (p : ℝ) : ∑ A : G → Bool, bern p A = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : G) (b : Bool) => if b then p else 1 - p)]
  simp
def patt (m : ℕ) : Fin 4 → Bool := fun x => m.testBit x.val
def ctr4 (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
def advQ (A : Fin 4 → Bool) (r : Fin 4) : Bool := r == 0 || (!A 0 && r == 1)
def advHits (m : ℕ) : ℕ :=
  ((List.finRange 4).filter (fun R₀ =>
    match firstAccepted ctr4 4 (patt m) R₀ with
    | some r => advQ (patt m) r
    | none => false)).length
def advQueries (m : ℕ) : ℕ := ((List.finRange 4).filter (advQ (patt m))).length
end ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
