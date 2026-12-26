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
omit [Fintype G] [DecidableEq G] in
theorem firstAccepted_shift (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ k : G) :
    firstAccepted off T (shiftA k A) (R₀ + k) = (firstAccepted off T A R₀).map (· + k) := by
  unfold firstAccepted
  have hp : (fun i => shiftA k A (R₀ + k + off i)) = (fun i => A (R₀ + off i)) := by
    funext i; simp only [shiftA]; congr 1; abel
  rw [hp, Option.map_map]
  congr 1
  funext i; simp only [Function.comp]; abel
def hits (off : ℕ → G) (T : ℕ) (A : G → Bool) (r : G) : ℕ :=
  (Finset.univ.filter (fun R₀ => firstAccepted off T A R₀ = some r)).card
theorem hits_shift (off : ℕ → G) (T : ℕ) (A : G → Bool) (r k : G) :
    hits off T (shiftA k A) (r + k) = hits off T A r := by
  unfold hits
  symm
  refine Finset.card_nbij' (· + k) (· - k) ?_ ?_ ?_ ?_
  · intro R₀ hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
    rw [firstAccepted_shift, hR]; rfl
  · intro R₀ hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
    have h := firstAccepted_shift off T A (R₀ - k) k
    rw [sub_add_cancel, hR] at h
    cases hf : firstAccepted off T A (R₀ - k) with
    | none => rw [hf] at h; simp at h
    | some r' =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq, add_left_inj] at h
      exact congrArg some h.symm
  · intro R₀ _; simp
  · intro R₀ _; simp
theorem sum_hits_le (off : ℕ → G) (T : ℕ) (A : G → Bool) :
    ∑ r, hits off T A r ≤ Fintype.card G := by
  unfold hits
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ R₀ : G, ∑ r : G, (if firstAccepted off T A R₀ = some r then 1 else 0)
      ≤ ∑ _R₀ : G, 1 := Finset.sum_le_sum fun R₀ _ => by
        cases firstAccepted off T A R₀ with
        | none => simp
        | some r₀ => simp
    _ = Fintype.card G := by simp
variable (off : ℕ → G) (T : ℕ) (wt : (G → Bool) → ℝ)
def weightedHits (r : G) : ℝ := ∑ A, wt A * (hits off T A r : ℝ)
theorem weighted_hits_shift (hwt : ∀ k A, wt (shiftA k A) = wt A) (r k : G) :
    weightedHits off T wt (r + k) = weightedHits off T wt r := by
  unfold weightedHits
  rw [← Fintype.sum_equiv (shiftEquiv k) (fun A => wt (shiftA k A) * (hits off T (shiftA k A) (r + k) : ℝ))
    (fun A => wt A * (hits off T A (r + k) : ℝ)) (fun _ => rfl)]
  exact Finset.sum_congr rfl fun A _ => by rw [hwt, hits_shift]
theorem weighted_hits_le (hwt : ∀ k A, wt (shiftA k A) = wt A) (hnn : ∀ A, 0 ≤ wt A) (r : G) :
    weightedHits off T wt r ≤ ∑ A, wt A := by
  have hall : ∀ r', weightedHits off T wt r' = weightedHits off T wt r := fun r' => by
    have := weighted_hits_shift off T wt hwt r (r' - r)
    rwa [add_sub_cancel] at this
  have hsum : ∑ r', weightedHits off T wt r' = (Fintype.card G : ℝ) * weightedHits off T wt r := by
    simp [hall]
  have hle : ∑ r', weightedHits off T wt r' ≤ (Fintype.card G : ℝ) * ∑ A, wt A := by
    unfold weightedHits
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hnn A)
    exact_mod_cast sum_hits_le off T A
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [hsum] at hle
  exact le_of_mul_le_mul_left hle hG
def bern (p : ℝ) (A : G → Bool) : ℝ := ∏ x, if A x then p else 1 - p
omit [DecidableEq G] in
theorem bern_shift (p : ℝ) (k : G) (A : G → Bool) : bern p (shiftA k A) = bern p A := by
  unfold bern shiftA
  exact Fintype.prod_equiv (Equiv.subRight k) _ _ (fun _ => rfl)
omit [AddCommGroup G] [DecidableEq G] in
theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : G → Bool) : 0 ≤ bern p A :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith
omit [AddCommGroup G] in
theorem bern_sum (p : ℝ) : ∑ A : G → Bool, bern p A = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : G) (b : Bool) => if b then p else 1 - p)]
  simp
theorem iid_hit_prob_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : G) :
    weightedHits off T (bern p) r ≤ 1 := by
  have := weighted_hits_le off T (bern p) (fun k A => bern_shift p k A) (bern_nonneg h0 h1) r
  rwa [bern_sum] at this
theorem cov_le_union {D : Type*} [DecidableEq D] (cov : Finset D → ℝ) (hmono : Monotone cov)
    {final honest learned : Finset D} (h : final ⊆ honest ∪ learned) :
    cov final ≤ cov (honest ∪ learned) :=
  hmono h
def patt (m : ℕ) : Fin 4 → Bool := fun x => m.testBit x.val
def ctr4 (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
def advQ (A : Fin 4 → Bool) (r : Fin 4) : Bool := r == 0 || (!A 0 && r == 1)
def advHits (m : ℕ) : ℕ :=
  ((List.finRange 4).filter (fun R₀ =>
    match firstAccepted ctr4 4 (patt m) R₀ with
    | some r => advQ (patt m) r
    | none => false)).length
def advQueries (m : ℕ) : ℕ := ((List.finRange 4).filter (advQ (patt m))).length
theorem adaptive_counterexample :
    ((List.range 16).map advHits).sum = 26 ∧ ((List.range 16).map advQueries).sum = 24 ∧
      ((List.range 16).map advQueries).sum < ((List.range 16).map advHits).sum := by
  decide
end ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
