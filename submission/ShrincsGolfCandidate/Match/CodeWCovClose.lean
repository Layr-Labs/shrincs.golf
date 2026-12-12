import ShrincsGolfCandidate.Match.CodeWCovFire
import ShrincsGolfCandidate.Match.CodeWCovHalf
import ShrincsGolfCandidate.Match.CodeWCovTail
/-! # The bill at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovClose.lean` (`CodeWCovClose.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

export Match2769 (Btot rateA rateB)

theorem charges_c : 0 ≤ Sheet.c ∧ Sheet.c * 2 ^ 127 ≤ 1 := by decide +kernel
theorem fireFact (H : TableFacts) : FireFact := Fire.fireFact_of H.mean H.far

/-- Fewest hash calls of keygen, and so of an attack (`RedPkKFloor`: `103 * 4 * 22 * 42 = 380,688`). -/
abbrev Q_MIN : Nat := 380688

theorem qMin_le : 0 < Match2769.qMin ∧ Match2769.qMin ≤ Q_MIN := by decide +kernel
theorem rateA_ge : Btot + 1 / 2 ^ TH_A * (1 / 2 ^ SALT_Q + 1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q) * 2 ^ 96) + (2 ^ TH_A * Cross.m2C + 1 / 2 ^ 367) / (Q_MIN : Nat) ≤ rateA := by
  decide +kernel

theorem numbers : 0 ≤ Sheet.Bs + Sheet.fire ∧ 0 ≤ Sheet.half ∧ 0 ≤ Cross.m2C ∧ 0 ≤ hb ∧ 0 ≤ Sheet.c ∧ Sheet.c * 2 ^ 127 ≤ 1 ∧
    9 / 2 * Sheet.c ≤ 5 * Btot ∧ Sheet.c * (hb / 2 + 1 / 2 ^ 40) = Sheet.half := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := Match2769.security
  exact ⟨a1, a2, a3, a4, charges_c.1, charges_c.2, a5, rfl⟩

/-- Bill of a good key as a rational number. -/
def betaQ (Q : Nat) : ℚ :=
  Q * Btot + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) + 2 ^ thE Q * Cross.m2C)

theorem betaQ_le {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) : ∃ r ∈ [rateA, rateB], betaQ Q ≤ Q * r := by
  have hm := numbers.2.2.1
  have h1' : ((Q_MIN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have h2' : (Q : ℚ) ≤ 2 ^ 127 := by exact_mod_cast h2
  have hq0 : (0 : ℚ) < (Q_MIN : Nat) := by exact Nat.cast_pos.mpr (by decide +kernel)
  have key : ∀ {x K : ℚ}, 0 ≤ x → 0 < K → K ≤ Q → x ≤ Q * (x / K) := fun {x K} hx hK hKQ => by
    rw [mul_div_assoc', le_div_iff₀ hK, mul_comm]; exact mul_le_mul_of_nonneg_right hKQ hx
  have sq : ∀ {M : ℚ}, (Q : ℚ) ≤ M → (Q : ℚ) * Q ≤ Q * M := fun h => mul_le_mul_of_nonneg_left h (by positivity)
  by_cases h : Q ≤ 2 ^ 96
  · refine ⟨rateA, by simp, ?_⟩
    have a := key (x := 2 ^ TH_A * Cross.m2C + 1 / 2 ^ 367) (by positivity) hq0 h1'
    have b := mul_le_mul_of_nonneg_left (sq (show (Q : ℚ) ≤ 2 ^ 96 by exact_mod_cast h))
      (show (0 : ℚ) ≤ 1 / 2 ^ TH_A * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q)) by positivity)
    have hstep : betaQ Q ≤ (Q : ℚ) * (Btot + 1 / 2 ^ TH_A * (1 / 2 ^ SALT_Q + 1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q) * 2 ^ 96) +
        (2 ^ TH_A * Cross.m2C + 1 / 2 ^ 367) / ((Q_MIN : Nat) : ℚ)) := by
      unfold betaQ thE; rw [if_pos h]
      generalize (2 ^ TH_A * Cross.m2C + 1 / 2 ^ 367) / ((Q_MIN : Nat) : ℚ) = y at *
      generalize Cross.m2C = m at *; generalize Btot = B at *
      generalize (1 : ℚ) / 2 ^ TH_A = c at *; generalize (1 : ℚ) / 2 ^ SALT_Q = s at *
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left rateA_ge (by positivity))
  · refine ⟨rateB, by simp, ?_⟩
    have h96 : (2 ^ 96 : ℚ) ≤ Q := by exact_mod_cast (Nat.lt_of_not_le h).le
    have a := key (x := 2 ^ TH_B * Cross.m2C + 1 / 2 ^ 367) (by positivity) (by positivity) h96
    have b := mul_le_mul_of_nonneg_left (sq h2') (show (0 : ℚ) ≤ 1 / 2 ^ TH_B * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q)) by positivity)
    unfold betaQ rateB thE; rw [if_neg h]
    generalize (2 ^ TH_B * Cross.m2C + 1 / 2 ^ 367) / (2 ^ 96 : ℚ) = y at *
    generalize Cross.m2C = m at *; generalize Btot = B at *
    generalize (1 : ℚ) / 2 ^ TH_B = c at *; generalize (1 : ℚ) / 2 ^ SALT_Q = s at *
    linarith

/-- Everything that one key costs. -/
noncomputable def keyCost (P : Prm Salt GoodDigest) (A : Adv Salt Message GoodDigest) (Q : Nat) : ℝ≥0∞ :=
  r97Cost P covL cE A Q LIFETIME + Q * halfCost P

theorem r97_le {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    {B m : ℚ} (h : MaxFormHyp P covL LIFETIME EARLY_CAPM cE (ofQ B) ∧ Cov2Hyp P covL LIFETIME EARLY_CAPM (ofQ m)) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    r97Cost P covL cE A Q LIFETIME ≤
      ofQ (Q * B + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) + 2 ^ thE Q * m)) := by
  obtain ⟨hFM, hqt, hqle, hQq⟩ := ShrincsGolfCandidate.S2769.DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q LIFETIME hQ
  replace hqle : _ ≤ ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ := hqle
  refine (ShrincsGolfCandidate.S2769.DetFMSalt.r97Cost_le_salt P covL covL_mono A Q LIFETIME h.1 hFM hqt hQq h.2 ((2 : ℝ≥0∞) ^ thE Q)⁻¹
    (ENNReal.inv_ne_zero.mpr (by simp)) (ENNReal.inv_ne_top.mpr (by positivity))).trans ?_
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  rw [ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul hQ0, ofQ_mul (by positivity), ofQ_add (by positivity) (by positivity), ofQ_mul (by positivity) (Q * (1 / 2 ^ SALT_Q)),
    ofQ_mul hQ0, ofQ_mul (by positivity) m, ofQ_nat, ofQ_pow, ofQ_pow_inv SALT_Q, ofQ_pow_inv (thE Q), inv_inv, ← sq]
  have he : ENNReal.ofReal (Real.exp (-255)) ≤ ofQ (1 / 2 ^ 367) := by
    unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le
  gcongr

theorem strong_key (H : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ ofQ (betaQ Q) := by
  obtain ⟨n1, n2, n3, n4, n5, -, -, n8⟩ := numbers
  have h1 := r97_le hP A hQ ⟨Cen.strong_value_proof H (fireFact H) S P hP hS, Cross.strong_second_cross H (fireFact H) S P hP hS⟩ n1 n3
  have h2 : halfCost P ≤ ofQ Sheet.half := by
    rw [← n8, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
    unfold halfCost cE
    refine mul_le_mul' le_rfl (add_le_add ?_ (rootBad_le S P hP hS))
    have : ofQ (hb / 2) = ofQ hb / 2 := by
      unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [this]
    exact ENNReal.div_le_div_right (halfBad_le S P hP hS) 2
  refine (add_le_add h1 (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_)
  rw [← ofQ_nat Q, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)]
  congr 1; unfold betaQ Btot; ring

theorem halfCost_le (P : Prm Salt GoodDigest) : halfCost P ≤ ofQ (3 / 2 * Sheet.c) := by
  rw [mul_comm, ofQ_mul numbers.2.2.2.2.1]
  refine mul_le_mul' le_rfl ((add_le_add (ENNReal.div_le_div_right probEvent_le_one 2) probEvent_le_one).trans (le_of_eq ?_))
  have h : (ofQ (3 / 2) : ℝ≥0∞) = ofQ (1 / 2 ^ 1) + ofQ (2 ^ 0) := by rw [← ofQ_add (by norm_num) (by norm_num)]; norm_num
  rw [h, ofQ_pow_inv, ofQ_pow]; simp

theorem weak_key (H : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ 5 * ofQ (betaQ Q) := by
  obtain ⟨n1, n2, n3, n4, n5, -, n7, -⟩ := numbers
  have h1 := r97_le hP A hQ (Cross.weak_facts_cross H (fireFact H) S P hP hS) (by positivity) (by positivity)
  refine (add_le_add h1 (mul_le_mul' le_rfl (halfCost_le P))).trans ?_
  have h5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  rw [← ofQ_nat Q, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity), h5, ← ofQ_mul (by norm_num)]
  apply ofQ_mono
  have hx : (0 : ℚ) ≤ 1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) := by positivity
  have hQB := mul_le_mul_of_nonneg_left n7 (show (0 : ℚ) ≤ Q by positivity)
  unfold betaQ
  generalize (1 : ℚ) / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) = x at *
  generalize (2 : ℚ) ^ thE Q = y at *
  have h367 : (0 : ℚ) ≤ 1 / 2 ^ 367 := by positivity
  generalize (1 : ℚ) / 2 ^ 367 = e at *
  linarith

theorem any_key (P : Prm Salt GoodDigest) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ 4 := by
  obtain ⟨-, -, -, -, n5, n6, -⟩ := numbers
  have hc : cE * (Q : ℝ≥0∞) ≤ 1 := by
    rw [← ofQ_nat Q]; unfold cE; rw [← ofQ_mul n5]
    have h1 : ofQ 1 = 1 := by unfold ofQ; simp
    rw [← h1]
    exact ofQ_mono ((mul_le_mul_of_nonneg_left (show (Q : ℚ) ≤ 2 ^ 127 by exact_mod_cast hQ) n5).trans n6)
  have h2 : (Q : ℝ≥0∞) * halfCost P ≤ 2 := by
    unfold halfCost
    rw [← mul_assoc, mul_comm (Q : ℝ≥0∞) cE]
    refine (mul_le_mul' hc (add_le_add (ENNReal.half_le_self.trans probEvent_le_one) probEvent_le_one)).trans ?_
    norm_num
  exact (add_le_add (r97Cost_le_two_of_mul_le_one P covL A hc) h2).trans (by norm_num)

/-! The bill (`bill_le`, `bill_wide`) is closed window by window in `WinClose.lean` and `Win/WinTable.lean`; today's single-window
closing is kept there as `bill_le_regress`. -/

end ShrincsGolfCandidate.KeyW.Security
