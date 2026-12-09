import ShrincsGolfCandidate.S2795.CenSecond
import ShrincsGolfCandidate.S2795.CrossFact

/-!
# Closing: the bill of the security proof (`Closing.lean`)

Complete. `bill_le` turns the cost of the digest game, averaged over keys, into `Q / 2^127`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000
set_option maxRecDepth 65536

theorem fireFact : FireFact := Fire.fireFact_of tableFacts.mean tableFacts.far

/-- Fewest hash calls of keygen, and so of an attack. -/
abbrev Q_MIN : Nat := KEYGEN_COMPS / 6

/-! ### Numbers -/

def Btot : ℚ := Sheet.Bs + Sheet.fire + Sheet.half
/-- Constant in the second-moment step: `2^-44` up to `2^96` queries, then `2^-101`. -/
def thE (Q : Nat) : Nat := if Q ≤ 2 ^ 96 then 44 else 101
def rateA : ℚ := Btot + 2 / 2 ^ 140 + (2 ^ 44 * Cross.m2C + 1 / 2 ^ 367) / Q_MIN
def rateB : ℚ := Btot + (1 + 2 ^ 31) / 2 ^ 197 + (2 ^ 101 * Cross.m2C + 1 / 2 ^ 367) / 2 ^ 96

theorem numbers : 0 ≤ Sheet.Bs + Sheet.fire ∧ 0 ≤ Sheet.half ∧ 0 ≤ Cross.m2C ∧ 0 ≤ hb ∧ 0 ≤ Sheet.c ∧ Sheet.c * 2 ^ 127 ≤ 1 ∧
    5 * Sheet.c ≤ 5 * Btot ∧ Sheet.c * (hb / 2 + 3 / 2 * (1 / 2 ^ 40)) = Sheet.half ∧
    (∀ r ∈ [rateA, rateB], (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 20)) * r + 4 * (1 / 2 ^ 160) / Q_MIN) + 1 / 2 ^ 145 / Q_MIN ≤ 1 / 2 ^ 127) := by
  decide +kernel

theorem ofQ_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ofQ (a + b) = ofQ a + ofQ b := by
  unfold ofQ; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem ofQ_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : ofQ (a * b) = ofQ a * ofQ b := by
  unfold ofQ; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem ofQ_mono {a b : ℚ} (h : a ≤ b) : ofQ a ≤ ofQ b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem ofQ_nat (n : Nat) : ofQ n = n := by unfold ofQ; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem ofQ_pow (n : Nat) : ofQ (2 ^ n) = 2 ^ n := by have := ofQ_nat (2 ^ n); push_cast at this; exact this
theorem ofQ_pow_inv (n : Nat) : ofQ (1 / 2 ^ n) = (2 ^ n)⁻¹ := by
  unfold ofQ; rw [Rat.cast_div, Rat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; exact ofQ_pow n

/-- Bill of a good key as a rational number. -/
def betaQ (Q : Nat) : ℚ :=
  Q * Btot + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ 96) + Q * (1 / 2 ^ 96) * (Q * (1 / 2 ^ 96))) + 2 ^ thE Q * Cross.m2C)

theorem betaQ_le {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) : ∃ r ∈ [rateA, rateB], betaQ Q ≤ Q * r := by
  have hm := numbers.2.2.1
  have h1' : ((Q_MIN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have h2' : (Q : ℚ) ≤ 2 ^ 127 := by exact_mod_cast h2
  have hq0 : (0 : ℚ) < (Q_MIN : Nat) := by norm_num [Q_MIN]
  have key : ∀ {x K : ℚ}, 0 ≤ x → 0 < K → K ≤ Q → x ≤ Q * (x / K) := fun {x K} hx hK hKQ => by
    rw [mul_div_assoc', le_div_iff₀ hK, mul_comm]; exact mul_le_mul_of_nonneg_right hKQ hx
  have sq : ∀ {M : ℚ}, (Q : ℚ) ≤ M → (Q : ℚ) * Q ≤ Q * M := fun h => mul_le_mul_of_nonneg_left h (by positivity)
  by_cases h : Q ≤ 2 ^ 96
  · refine ⟨rateA, by simp, ?_⟩
    have a := key (x := 2 ^ 44 * Cross.m2C + 1 / 2 ^ 367) (by positivity) hq0 h1'
    have b := sq (show (Q : ℚ) ≤ 2 ^ 96 by exact_mod_cast h)
    unfold betaQ rateA thE; rw [if_pos h]
    generalize (2 ^ 44 * Cross.m2C + 1 / 2 ^ 367) / ((Q_MIN : Nat) : ℚ) = y at *
    generalize Cross.m2C = m at *; generalize Btot = B at *
    linarith
  · refine ⟨rateB, by simp, ?_⟩
    have h96 : (2 ^ 96 : ℚ) ≤ Q := by exact_mod_cast (Nat.lt_of_not_le h).le
    have a := key (x := 2 ^ 101 * Cross.m2C + 1 / 2 ^ 367) (by positivity) (by positivity) h96
    have b := sq h2'
    unfold betaQ rateB thE; rw [if_neg h]
    generalize (2 ^ 101 * Cross.m2C + 1 / 2 ^ 367) / (2 ^ 96 : ℚ) = y at *
    generalize Cross.m2C = m at *; generalize Btot = B at *
    linarith

/-! ### Cost of one key -/

/-- Everything that one key costs. -/
noncomputable def keyCost (P : Prm Salt GoodDigest) (A : Adv Salt Message GoodDigest) (Q : Nat) : ℝ≥0∞ :=
  r97Cost P covL cE A Q LIFETIME + Q * halfCost P

theorem r97_le {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    {B m : ℚ} (h : MaxFormHyp P covL LIFETIME EARLY_CAP cE (ofQ B) ∧ Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m)) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    r97Cost P covL cE A Q LIFETIME ≤
      ofQ (Q * B + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ 96) + Q * (1 / 2 ^ 96) * (Q * (1 / 2 ^ 96))) + 2 ^ thE Q * m)) := by
  obtain ⟨hFM, hqt, hqle, hQq⟩ := detFMHyp_r97 P hP.line hP.r0 A Q LIFETIME hQ
  refine (r97Cost_le_r97 P covL covL_mono A Q LIFETIME h.1 hFM hqt hQq h.2 ((2 : ℝ≥0∞) ^ thE Q)⁻¹
    (ENNReal.inv_ne_zero.mpr (by simp)) (ENNReal.inv_ne_top.mpr (by positivity))).trans ?_
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  rw [ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul hQ0, ofQ_mul (by positivity), ofQ_add (by positivity) (by positivity), ofQ_mul (by positivity) (Q * (1 / 2 ^ 96)),
    ofQ_mul hQ0, ofQ_mul (by positivity) m, ofQ_nat, ofQ_pow, ofQ_pow_inv 96, ofQ_pow_inv (thE Q), inv_inv, ← sq]
  have he : ENNReal.ofReal (Real.exp (-255)) ≤ ofQ (1 / 2 ^ 367) := by
    unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le
  gcongr

theorem strong_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ ofQ (betaQ Q) := by
  obtain ⟨n1, n2, n3, n4, n5, -, -, n8, -⟩ := numbers
  have h1 := r97_le hP A hQ ⟨Cen.strong_value_proof tableFacts fireFact S P hP hS, Cross.strong_second_cross tableFacts fireFact S P hP hS⟩ n1 n3
  have h2 : halfCost P ≤ ofQ Sheet.half := by
    rw [← n8, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
    unfold halfCost cE
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · have : ofQ (hb / 2) = ofQ hb / 2 := by
        unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [this]
      exact ENNReal.div_le_div_right (halfBad_le S P hP hS) 2
    · have h32 : ofQ (3 / 2) = (3 / 2 : ℝ≥0∞) := by
        unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [ofQ_mul (by norm_num), h32]
      exact mul_le_mul' le_rfl (rootBad_le S P hP hS)
  refine (add_le_add h1 (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_)
  rw [← ofQ_nat Q, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)]
  congr 1; unfold betaQ Btot; ring

theorem halfCost_le (P : Prm Salt GoodDigest) : halfCost P ≤ ofQ (2 * Sheet.c) := by
  rw [mul_comm, ofQ_mul numbers.2.2.2.2.1]
  refine mul_le_mul' le_rfl ((add_le_add (ENNReal.div_le_div_right probEvent_le_one 2) (mul_le_mul' le_rfl probEvent_le_one)).trans (le_of_eq ?_))
  have h2 : (ofQ 2 : ℝ≥0∞) = ofQ (1 / 2) + ofQ (3 / 2) := by rw [← ofQ_add (by norm_num) (by norm_num)]; norm_num
  have h12 : (ofQ (1 / 2) : ℝ≥0∞) = 1 / 2 := by unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h32 : (ofQ (3 / 2) : ℝ≥0∞) = 3 / 2 := by unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h2, h12, h32, mul_one]

theorem weak_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ 5 * ofQ (betaQ Q) := by
  obtain ⟨n1, n2, n3, n4, n5, -, n7, -⟩ := numbers
  have h1 := r97_le hP A hQ (Cross.weak_facts_cross tableFacts fireFact S P hP hS) (by positivity) (by positivity)
  refine (add_le_add h1 (mul_le_mul' le_rfl (halfCost_le P))).trans ?_
  have h5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  rw [← ofQ_nat Q, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity), h5, ← ofQ_mul (by norm_num)]
  apply ofQ_mono
  have hx : (0 : ℚ) ≤ 1 / 2 ^ thE Q * (Q * (1 / 2 ^ 96) + Q * (1 / 2 ^ 96) * (Q * (1 / 2 ^ 96))) := by positivity
  have hQB := mul_le_mul_of_nonneg_left n7 (show (0 : ℚ) ≤ Q by positivity)
  unfold betaQ
  generalize (1 : ℚ) / 2 ^ thE Q * (Q * (1 / 2 ^ 96) + Q * (1 / 2 ^ 96) * (Q * (1 / 2 ^ 96))) = x at *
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
    have hsum : (1 / 2 : ℝ≥0∞) + 3 / 2 = 2 := by
      have h : (ofQ 2 : ℝ≥0∞) = ofQ (1 / 2) + ofQ (3 / 2) := by rw [← ofQ_add (by norm_num) (by norm_num)]; norm_num
      have h12 : (ofQ (1 / 2) : ℝ≥0∞) = 1 / 2 := by unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      have h32 : (ofQ (3 / 2) : ℝ≥0∞) = 3 / 2 := by unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      have h2' : (ofQ 2 : ℝ≥0∞) = 2 := by unfold ofQ; simp
      rw [← h12, ← h32, ← h, h2']
    refine (mul_le_mul' hc ((add_le_add (ENNReal.div_le_div_right probEvent_le_one 2) (mul_le_mul' le_rfl probEvent_le_one)).trans (by rw [mul_one, hsum]))).trans ?_
    simp
  exact (add_le_add (r97Cost_le_two_of_mul_le_one P covL A hc) h2).trans (by norm_num)

/-! ### Average over keys -/

/-- `f ≤ β` above `Ms`, `f ≤ k β` above `Mw`, `f ≤ b` always. -/
theorem twoTier_avg {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (card : Ω → Nat) {Ms Mw : Nat} {β k b εs εw : ℝ≥0∞}
    (hs : ∀ ω, Ms ≤ card ω → f ω ≤ β) (hw : ∀ ω, Mw ≤ card ω → f ω ≤ k * β) (hb : ∀ ω, f ω ≤ b)
    (hεs : Pr[fun ω => card ω < Ms | σ] ≤ εs) (hεw : Pr[fun ω => card ω < Mw | σ] ≤ εw) :
    expectedValue σ f ≤ (1 + k * εs) * β + b * εw := by
  have hpt : ∀ ω, f ω ≤ (β + (k * β) * ind (card ω < Ms)) + b * ind (card ω < Mw) := fun ω => by
    by_cases h1 : Ms ≤ card ω
    · exact (hs ω h1).trans (le_self_add.trans le_self_add)
    · by_cases h2 : Mw ≤ card ω
      · rw [ind_of (Nat.lt_of_not_le h1), mul_one]
        exact (hw ω h2).trans (le_add_self.trans le_self_add)
      · rw [ind_of (Nat.lt_of_not_le h2), mul_one]
        exact (hb ω).trans le_add_self
  refine (expectedValue_mono σ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add, ev_const, ev_const_mul, ev_const_mul, ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  calc _ ≤ β + k * β * εs + b * εw :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
    _ = _ := by ring

/-- **The bill.** -/
theorem bill_le {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨r, hr, hle⟩ := betaQ_le h1 h2
  have hnum := numbers.2.2.2.2.2.2.2.2 r hr
  obtain ⟨hts, htw⟩ := alive_tail σ fails hF
  have havg := twoTier_avg σ (fun e => keyCost (P e) (A e) Q) (fun e => wgt (alive (fails e)))
    (fun e h => strong_key (hP e) h (A e) h2) (fun e h => weak_key (hP e) h (A e) h2) (fun e => any_key (P e) (A e) h2) hts htw
  have hβ : 0 ≤ betaQ Q := by
    obtain ⟨n1, n2, n3, -⟩ := numbers
    unfold betaQ Btot; positivity
  have e1 : (1 : ℝ≥0∞) = ofQ 1 := by unfold ofQ; simp
  have e4 : (4 : ℝ≥0∞) = ofQ 4 := by unfold ofQ; simp
  have e5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  have eR : (Q : ℝ≥0∞) / 2 ^ 127 = ofQ (Q * (1 / 2 ^ 127)) := by
    rw [ofQ_mul (by positivity), ofQ_nat, ofQ_pow_inv, div_eq_mul_inv]
  refine (add_le_add (mul_le_mul' le_rfl havg) le_rfl).trans ?_
  rw [eR, e1, e4, e5, ← ofQ_mul (by norm_num), ← ofQ_add (by norm_num) (by positivity), ← ofQ_add (by norm_num) (by positivity),
    ← ofQ_mul (by positivity), ← ofQ_mul (by norm_num), ← ofQ_add (by positivity) (by positivity), ← ofQ_mul (by positivity),
    ← ofQ_add (by positivity) (by positivity)]
  apply ofQ_mono
  have hq0 : (0 : ℚ) < (Q_MIN : Nat) := by norm_num [Q_MIN]
  have h1' : ((Q_MIN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have key : ∀ {x : ℚ}, 0 ≤ x → x ≤ Q * (x / (Q_MIN : Nat)) := fun {x} hx => by
    rw [mul_div_assoc', le_div_iff₀ hq0, mul_comm]; exact mul_le_mul_of_nonneg_right h1' hx
  have a := key (x := 4 * (1 / 2 ^ 160)) (by positivity)
  have b := key (x := 1 / 2 ^ 145) (by positivity)
  calc (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 20)) * betaQ Q + 4 * (1 / 2 ^ 160)) + 1 / 2 ^ 145
      ≤ (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 20)) * (Q * r) + Q * (4 * (1 / 2 ^ 160) / (Q_MIN : Nat))) + Q * (1 / 2 ^ 145 / (Q_MIN : Nat)) := by
        gcongr
    _ = Q * ((1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 20)) * r + 4 * (1 / 2 ^ 160) / (Q_MIN : Nat)) + 1 / 2 ^ 145 / (Q_MIN : Nat)) := by ring
    _ ≤ Q * (1 / 2 ^ 127) := mul_le_mul_of_nonneg_left hnum (by positivity)

end ShrincsGolfCandidate.S2795.Security
