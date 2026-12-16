-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J7Bill

/-! Known halves and roots use the full tape. Its size does not change
when the early-exception estimate selects a shorter cap. -/
namespace ShrincsGolfCandidate.J4
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769 S2769.Red
open PkJ (DigestLaw RowFailLaw rowAlive)
open S2795.Security (ofQ ofQ_add ofQ_mul ofQ_pow ofQ_pow_inv)
open S54 (rowHalfCost)
open KeyW.Security (alive_tail)
open scoped ENNReal

structure HalfFacts : Prop where
  half : ∀ {S : Finset HTPos} {P : Params}, DigestLaw S P → Match2769.Zm ≤ wgt S →
    Pr[halfEvent | Disclosure.tape P] ≤ ofQ Match2769.hb
  root : ∀ {S : Finset HTPos} {P : Params}, DigestLaw S P → Match2769.Zm ≤ wgt S →
    Pr[rootEvent | Disclosure.tape P] ≤ ofQ (1 / 2^40)

theorem halfCost_le (P : Params) : rowHalfCost P ≤ ofQ (3 / 2 * Match2769.c) := by
  rw [mul_comm, ofQ_mul (by decide +kernel : 0 ≤ Match2769.c)]
  refine mul_le_mul' le_rfl ((add_le_add (ENNReal.div_le_div_right probEvent_le_one 2)
    probEvent_le_one).trans (le_of_eq ?_))
  have h : (ofQ (3 / 2) : ℝ≥0∞) = ofQ (1 / 2 ^ 1) + ofQ (2 ^ 0) := by
    rw [← ofQ_add (by norm_num) (by norm_num)]; norm_num
  rw [h, ofQ_pow_inv, ofQ_pow]; simp

section
variable (facts : HalfFacts)
include facts

theorem halfCost_le_strong {S : Finset HTPos} {P : Params} (hP : DigestLaw S P)
    (hS : Match2769.Zm ≤ wgt S) : rowHalfCost P ≤ ofQ Match2769.half := by
  have n4 : 0 ≤ Match2769.hb := by decide +kernel
  have n5 : 0 ≤ Match2769.c := by decide +kernel
  rw [Match2769.half, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
  unfold rowHalfCost
  refine mul_le_mul' le_rfl (add_le_add ?_ (facts.root hP hS))
  have : ofQ (Match2769.hb / 2) = ofQ Match2769.hb / 2 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  exact ENNReal.div_le_div_right (facts.half hP hS) 2

theorem halfCost_mean_le_explicit {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat)) (P : Env → Params)
    (hF : RowFailLaw σ fails) (hP : ∀ e, DigestLaw (rowAlive (fails e)) (P e))
    (Q : ℕ) :
    expectedValue σ (fun e => (Q : ℝ≥0∞) * rowHalfCost (P e)) ≤
      (Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) := by
  obtain ⟨hts, -⟩ := alive_tail σ fails hF
  rw [ev_const_mul]
  refine mul_le_mul' le_rfl ?_
  have hpt : ∀ e : Env, rowHalfCost (P e) ≤
      ofQ Match2769.half + ofQ (3 / 2 * Match2769.c) * ind (wgt (rowAlive (fails e)) < Match2769.Zm) := by
    intro e
    by_cases hM : Match2769.Zm ≤ wgt (rowAlive (fails e))
    · exact (halfCost_le_strong facts (hP e) hM).trans le_self_add
    · rw [ind_of (Nat.lt_of_not_le hM), mul_one]
      exact (halfCost_le (P e)).trans le_add_self
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_const_mul, ← probEvent_eq_ev_ind, mul_comm (ofQ (3 / 2 * Match2769.c))]
  exact add_le_add le_rfl (mul_le_mul' hts le_rfl)

end
end ShrincsGolfCandidate.J4

namespace ShrincsGolfCandidate.J8
open S2795.Security (ofQ)
open J7 (earlyStrongCap)
open scoped ENNReal
noncomputable section

def earlyBill (cap Q : ℕ) :=
  (1 + 5 * ofQ (1 / 2^24)) * earlyStrongCap cap Q + ofQ (1 / 2^160)

def halfBill (Q : ℕ) :=
  (Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2^24) * ofQ (3 / 2 * Match2769.c)) + ofQ (1 / 2^366)

open S2769.Red
open J4 (nS_le_cE one_sub_pow_le_mul)
local notation "cE" => PkE.circuitCharge

/-- Pointwise comparison against the additive bill on every tape and every `Q`. -/
theorem j8_term_le_additive (Y : ℝ≥0∞) (Q : ℕ) :
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q) ≤ (Q : ℝ≥0∞) * max cE Y := by
  calc PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q)
      ≤ PkE.nS * (Q : ℝ≥0∞) + (Q : ℝ≥0∞) * (max cE Y - PkE.nS) :=
        add_le_add le_rfl (one_sub_pow_le_mul _ Q)
    _ = (Q : ℝ≥0∞) * (PkE.nS + (max cE Y - PkE.nS)) := by ring
    _ = (Q : ℝ≥0∞) * max cE Y := by rw [add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))]

end
end ShrincsGolfCandidate.J8
