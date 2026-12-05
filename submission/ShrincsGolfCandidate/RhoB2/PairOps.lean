import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# RHO-B2 · leaf-hit operators (`opA`, `opB`) and exact free-visitor sums

A free visitor lands on a tracked cell with some multiplicity and misses it otherwise.  Summing a
function of the hit count over all placements of `m` free visitors is the `m`-fold iterate of a
one-step operator:

* `sum_hits1` : `∑_{p : ι → α} g (c + #{i | P (p i)}) = (opA #¬P #P)^[card ι] g c`;
* `sum_hits2` : the same for two disjoint tracked cells with `opB`.

`op1 w = opA w 1` and `op2 w = opB w 1 1` are exactly PairDP's `step1 w` / `step2 w` on functions.
Kernel-checked; forbidden-tactic grep clean.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

/-- One free visitor, one tracked cell: miss weight `a`, hit weight `b`. -/
def opA (a b : ℚ) (g : ℕ → ℚ) : ℕ → ℚ := fun c => a * g c + b * g (c + 1)

/-- One free visitor, two disjoint tracked cells. -/
def opB (a b1 b2 : ℚ) (g : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  fun c1 c2 => a * g c1 c2 + b1 * g (c1 + 1) c2 + b2 * g c1 (c2 + 1)

/-- PairDP `step1 w` on functions. -/
def op1 (w : ℚ) : (ℕ → ℚ) → ℕ → ℚ := opA w 1

/-- PairDP `step2 w` on functions. -/
def op2 (w : ℚ) : (ℕ → ℕ → ℚ) → ℕ → ℕ → ℚ := opB w 1 1

/-- `β × (Fin n → β) ≃ (Fin (n+1) → β)` via `Fin.cons`. -/
def consEq (β : Type*) (n : ℕ) : β × (Fin n → β) ≃ (Fin (n + 1) → β) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, Fin.tail f)
  left_inv x := by simp
  right_inv f := by simp

theorem sum_cons {β M : Type*} [Fintype β] [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → β) → M) :
    ∑ f : Fin (n + 1) → β, F f = ∑ x : β, ∑ f : Fin n → β, F (Fin.cons x f) := by
  rw [← Fintype.sum_prod_type' (fun x f => F (Fin.cons x f))]
  exact (Fintype.sum_equiv (consEq β n) (fun x => F (Fin.cons x.1 x.2)) F (fun _ => rfl)).symm

section OneCell

variable {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]

theorem sum_ite_one (h : ℕ → ℚ) :
    ∑ y : α, h (if P y then 1 else 0) =
      ((univ.filter fun y => ¬ P y).card : ℚ) * h 0 + ((univ.filter P).card : ℚ) * h 1 := by
  have : ∀ y : α, h (if P y then 1 else 0) = if P y then h 1 else h 0 := by
    intro y; split_ifs <;> rfl
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_comm]

theorem sum_fin_hits1 (g : ℕ → ℚ) :
    ∀ (n c : ℕ), ∑ p : Fin n → α, g (c + ∑ i, if P (p i) then 1 else 0) =
      (opA ((univ.filter fun y => ¬ P y).card) ((univ.filter P).card))^[n] g c
  | 0, c => by simp
  | n + 1, c => by
    rw [sum_cons]
    have hstep : ∀ (y : α) (f : Fin n → α),
        g (c + ∑ i : Fin (n + 1), if P ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0) =
          g ((c + if P y then 1 else 0) + ∑ i : Fin n, if P (f i) then 1 else 0) := by
      intro y f
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring_nf
    simp_rw [hstep, sum_fin_hits1 g n]
    rw [Function.iterate_succ_apply']
    rw [sum_ite_one P (fun k => (opA ((univ.filter fun y => ¬ P y).card) ((univ.filter P).card))^[n] g (c + k))]
    simp [opA]

theorem sum_hits1 {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℕ → ℚ) (c : ℕ) :
    ∑ p : ι → α, g (c + ∑ i, if P (p i) then 1 else 0) =
      (opA ((univ.filter fun y => ¬ P y).card) ((univ.filter P).card))^[Fintype.card ι] g c := by
  rw [← sum_fin_hits1 P g (Fintype.card ι) c]
  let e := Fintype.equivFin ι
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl α)) _ _ (fun p => ?_)
  congr 2
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  simp [Equiv.arrowCongr_apply]

end OneCell

section TwoCell

variable {α : Type*} [Fintype α] (P1 P2 : α → Prop) [DecidablePred P1] [DecidablePred P2]

theorem sum_ite_two (hdis : ∀ y, P1 y → ¬ P2 y) (h : ℕ → ℕ → ℚ) :
    ∑ y : α, h (if P1 y then 1 else 0) (if P2 y then 1 else 0) =
      ((univ.filter fun y => ¬ P1 y ∧ ¬ P2 y).card : ℚ) * h 0 0 +
        ((univ.filter P1).card : ℚ) * h 1 0 + ((univ.filter P2).card : ℚ) * h 0 1 := by
  have : ∀ y : α, h (if P1 y then 1 else 0) (if P2 y then 1 else 0) =
      if P1 y then h 1 0 else (if P2 y then h 0 1 else h 0 0) := by
    intro y
    by_cases h1 : P1 y
    · simp [h1, hdis y h1]
    · by_cases h2 : P2 y <;> simp [h1, h2]
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Finset.filter_filter, Finset.filter_filter]
  have e1 : (univ.filter fun y => ¬ P1 y ∧ P2 y) = univ.filter P2 := by
    apply Finset.filter_congr; intro y _
    exact ⟨fun h => h.2, fun h => ⟨fun h1 => hdis y h1 h, h⟩⟩
  rw [e1]; ring

theorem sum_fin_hits2 (hdis : ∀ y, P1 y → ¬ P2 y) (g : ℕ → ℕ → ℚ) :
    ∀ (n c1 c2 : ℕ), ∑ p : Fin n → α,
        g (c1 + ∑ i, if P1 (p i) then 1 else 0) (c2 + ∑ i, if P2 (p i) then 1 else 0) =
      (opB ((univ.filter fun y => ¬ P1 y ∧ ¬ P2 y).card) ((univ.filter P1).card)
        ((univ.filter P2).card))^[n] g c1 c2
  | 0, c1, c2 => by simp
  | n + 1, c1, c2 => by
    rw [sum_cons]
    have hstep : ∀ (y : α) (f : Fin n → α),
        g (c1 + ∑ i : Fin (n + 1), if P1 ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0)
          (c2 + ∑ i : Fin (n + 1), if P2 ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0) =
          g ((c1 + if P1 y then 1 else 0) + ∑ i : Fin n, if P1 (f i) then 1 else 0)
            ((c2 + if P2 y then 1 else 0) + ∑ i : Fin n, if P2 (f i) then 1 else 0) := by
      intro y f
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring_nf
    simp_rw [hstep, sum_fin_hits2 hdis g n]
    rw [Function.iterate_succ_apply']
    rw [sum_ite_two P1 P2 hdis (fun k1 k2 => (opB ((univ.filter fun y => ¬ P1 y ∧ ¬ P2 y).card)
      ((univ.filter P1).card) ((univ.filter P2).card))^[n] g (c1 + k1) (c2 + k2))]
    simp [opB]

theorem sum_hits2 (hdis : ∀ y, P1 y → ¬ P2 y) {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    ∑ p : ι → α, g (c1 + ∑ i, if P1 (p i) then 1 else 0) (c2 + ∑ i, if P2 (p i) then 1 else 0) =
      (opB ((univ.filter fun y => ¬ P1 y ∧ ¬ P2 y).card) ((univ.filter P1).card)
        ((univ.filter P2).card))^[Fintype.card ι] g c1 c2 := by
  rw [← sum_fin_hits2 P1 P2 hdis g (Fintype.card ι) c1 c2]
  let e := Fintype.equivFin ι
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl α)) _ _ (fun p => ?_)
  have h1 : (∑ i, if P1 (p i) then 1 else 0) =
      ∑ j, if P1 ((e.arrowCongr (Equiv.refl α)) p j) then 1 else 0 :=
    Fintype.sum_equiv e _ _ (fun i => by simp [Equiv.arrowCongr_apply])
  have h2 : (∑ i, if P2 (p i) then 1 else 0) =
      ∑ j, if P2 ((e.arrowCongr (Equiv.refl α)) p j) then 1 else 0 :=
    Fintype.sum_equiv e _ _ (fun i => by simp [Equiv.arrowCongr_apply])
  rw [h1, h2]

end TwoCell

/-! ### Scaling the weights -/

theorem opA_iter_scale (k a b : ℚ) (g : ℕ → ℚ) :
    ∀ (n c : ℕ), (opA (k * a) (k * b))^[n] g c = k ^ n * (opA a b)^[n] g c
  | 0, c => by simp
  | n + 1, c => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [opA]
    rw [opA_iter_scale k a b g n c, opA_iter_scale k a b g n (c + 1)]
    ring

theorem opB_iter_scale (k a b1 b2 : ℚ) (g : ℕ → ℕ → ℚ) :
    ∀ (n c1 c2 : ℕ), (opB (k * a) (k * b1) (k * b2))^[n] g c1 c2 = k ^ n * (opB a b1 b2)^[n] g c1 c2
  | 0, c1, c2 => by simp
  | n + 1, c1, c2 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [opB]
    rw [opB_iter_scale k a b1 b2 g n c1 c2, opB_iter_scale k a b1 b2 g n (c1 + 1) c2,
      opB_iter_scale k a b1 b2 g n c1 (c2 + 1)]
    ring

/-! ### Nonnegativity and monotonicity -/

theorem opA_iter_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ} (hg : ∀ c, 0 ≤ g c) :
    ∀ (n c : ℕ), 0 ≤ (opA a b)^[n] g c
  | 0, c => by simpa using hg c
  | n + 1, c => by
    rw [Function.iterate_succ_apply']
    simp only [opA]
    have h1 := opA_iter_nonneg ha hb hg n c
    have h2 := opA_iter_nonneg ha hb hg n (c + 1)
    positivity

theorem opB_iter_nonneg {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {g : ℕ → ℕ → ℚ}
    (hg : ∀ c1 c2, 0 ≤ g c1 c2) : ∀ (n c1 c2 : ℕ), 0 ≤ (opB a b1 b2)^[n] g c1 c2
  | 0, c1, c2 => by simpa using hg c1 c2
  | n + 1, c1, c2 => by
    rw [Function.iterate_succ_apply']
    simp only [opB]
    have h1 := opB_iter_nonneg ha hb1 hb2 hg n c1 c2
    have h2 := opB_iter_nonneg ha hb1 hb2 hg n (c1 + 1) c2
    have h3 := opB_iter_nonneg ha hb1 hb2 hg n c1 (c2 + 1)
    positivity

/-! ### Clamped functions stay clamped -/

/-- `g` only depends on `min c K`. -/
def Clamped1 (K : ℕ) (g : ℕ → ℚ) : Prop := ∀ c, g c = g (min c K)

def Clamped2 (K : ℕ) (g : ℕ → ℕ → ℚ) : Prop := ∀ c1 c2, g c1 c2 = g (min c1 K) (min c2 K)

theorem clamped1_opA_iter {K : ℕ} {g : ℕ → ℚ} (hg : Clamped1 K g) (a b : ℚ) :
    ∀ n, Clamped1 K ((opA a b)^[n] g)
  | 0 => by simpa using hg
  | n + 1 => by
    intro c
    have ih := clamped1_opA_iter hg a b n
    rw [Function.iterate_succ_apply']
    simp only [opA]
    have e : min (min c K + 1) K = min (c + 1) K := by omega
    have t1 : (opA a b)^[n] g c = (opA a b)^[n] g (min c K) := ih c
    have t2 : (opA a b)^[n] g (c + 1) = (opA a b)^[n] g (min c K + 1) := by
      rw [ih (c + 1), ih (min c K + 1), e]
    rw [t1, t2]

theorem clamped2_opB_iter {K : ℕ} {g : ℕ → ℕ → ℚ} (hg : Clamped2 K g) (a b1 b2 : ℚ) :
    ∀ n, Clamped2 K ((opB a b1 b2)^[n] g)
  | 0 => by simpa using hg
  | n + 1 => by
    intro c1 c2
    have ih := clamped2_opB_iter hg a b1 b2 n
    rw [Function.iterate_succ_apply']
    simp only [opB]
    have e1 : min (min c1 K) K = min c1 K := by omega
    have e2 : min (min c2 K) K = min c2 K := by omega
    have e3 : min (min c1 K + 1) K = min (c1 + 1) K := by omega
    have e4 : min (min c2 K + 1) K = min (c2 + 1) K := by omega
    have t1 : (opB a b1 b2)^[n] g c1 c2 = (opB a b1 b2)^[n] g (min c1 K) (min c2 K) := ih c1 c2
    have t2 : (opB a b1 b2)^[n] g (c1 + 1) c2 = (opB a b1 b2)^[n] g (min c1 K + 1) (min c2 K) := by
      rw [ih (c1 + 1) c2, ih (min c1 K + 1) (min c2 K), e3, e2]
    have t3 : (opB a b1 b2)^[n] g c1 (c2 + 1) = (opB a b1 b2)^[n] g (min c1 K) (min c2 K + 1) := by
      rw [ih c1 (c2 + 1), ih (min c1 K) (min c2 K + 1), e1, e4]
    rw [t1, t2, t3]

end ShrincsGolfCandidate.RhoB2
