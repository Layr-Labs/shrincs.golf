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
theorem rateA_ge : Btot + 2 / 2 ^ 141 + (2 ^ 46 * Cross.m2C + 1 / 2 ^ 367) / (Q_MIN : Nat) ≤ rateA := by decide +kernel

theorem numbers : 0 ≤ Sheet.Bs + Sheet.fire ∧ 0 ≤ Sheet.half ∧ 0 ≤ Cross.m2C ∧ 0 ≤ hb ∧ 0 ≤ Sheet.c ∧ Sheet.c * 2 ^ 127 ≤ 1 ∧
    9 / 2 * Sheet.c ≤ 5 * Btot ∧ Sheet.c * (hb / 2 + 1 / 2 ^ 40) = Sheet.half ∧
    (∀ r ∈ [rateA, rateB], (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / Q_MIN) + 1 / 2 ^ 145 / Q_MIN ≤ 1 / 2 ^ 127) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := Match2769.security
  refine ⟨a1, a2, a3, a4, charges_c.1, charges_c.2, a5, rfl, fun r hr => ?_⟩
  have h : Match2769.bill r ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact a6.trans a8.le
    · exact a7.trans a8.le
  rw [Match2769.bill, ← le_div_iff₀ (by positivity)] at h
  have hqm : (0 : ℚ) < (Match2769.qMin : Nat) := by exact_mod_cast qMin_le.1
  have hle : ((Match2769.qMin : Nat) : ℚ) ≤ (Q_MIN : Nat) := by exact_mod_cast qMin_le.2
  have h1 : (4 * (1 / 2 ^ 160) : ℚ) / (Q_MIN : Nat) ≤ 4 * (1 / 2 ^ 160) / (Match2769.qMin : Nat) :=
    div_le_div_of_nonneg_left (by positivity) hqm hle
  have h2 : (1 / 2 ^ 145 : ℚ) / (Q_MIN : Nat) ≤ 1 / 2 ^ 145 / (Match2769.qMin : Nat) :=
    div_le_div_of_nonneg_left (by positivity) hqm hle
  exact le_trans (by gcongr) h

/-! ### `R = 96` Early-Hit Chernoff Tail (`EARLY_CAP = 2^32 + 3*2^19`, `w = 1/2048`, `Q·q ≤ 2^32`) -/

theorem cap_ratio_le_r96 (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 32) :
    (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (EARLY_CAP + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2 ^ 32 := by
    have h := ENNReal.toReal_mono (by norm_num) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simpa using h
  set n : ℕ := EARLY_CAP + 1 with hn
  have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q = ENNReal.ofReal ((1 + qr / 2048) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp (2 ^ 21) := by
    calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 2048)]
      _ = Real.exp (Q * (qr / 2048)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 ^ 21) := by apply Real.exp_le_exp.mpr; nlinarith
  have hden : (1 + ENNReal.ofReal (1 / 2048)) ^ n = ENNReal.ofReal ((1 + 1 / 2048) ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  have hden_ge : Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) ≤ (1 + 1 / 2048) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le_r97 n
  have hdpos : 0 < ((1 : ℝ) + 1 / 2048) ^ n := by positivity
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + qr / 2048) ^ Q / (1 + 1 / 2048) ^ n
      ≤ Real.exp (2 ^ 21) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (2 ^ 21 - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; unfold EARLY_CAP; push_cast; norm_num

theorem tail_cap_le_r96 {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 32) :
    Pr[fun x => EARLY_CAP < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top EARLY_CAP).trans
    (cap_ratio_le_r96 Q q hq hQq)

theorem r96Cost_le_r96 {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered L EARLY_CAP cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 32)
    (hC2 : Cov2Hyp P covered L EARLY_CAP m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) := by
  refine (detGame_badH_le_avg P covered hmono adv Q L EARLY_CAP cc θ hθ0 hθt).trans ?_
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hMF) (tail_cap_le_r96 hFM hq hQq))
    (add_le_add (mul_le_mul' le_rfl (ev_sq_le_of_FM hFM)) (mul_le_mul' le_rfl hC2))

theorem detFMHyp_r96 {D : Type} (P : Prm Salt D)
    (hline : ∀ r i, P.line r i = r + (i : Salt))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 96)⁻¹)
    (adv : Adv Salt ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ 96) ∧
      (2 - P.accProb) / 2 ^ 96 ≠ ⊤ ∧
      (2 - P.accProb) / 2 ^ 96 ≤ ((2 : ℝ≥0∞) ^ 95)⁻¹ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 96) ≤ 2 ^ 32 := by
  have hcardN : Fintype.card Salt = 2 ^ 96 := ZMod.card _
  have hcard : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 96 := by
    rw [hcardN, Nat.cast_pow, Nat.cast_ofNat]
  have hq_le : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 96 ≤ ((2 : ℝ≥0∞) ^ 95)⁻¹ := by
    calc (2 - P.accProb) / (2 : ℝ≥0∞) ^ 96
        ≤ 2 / (2 : ℝ≥0∞) ^ 96 := ENNReal.div_le_div_right tsub_le_self _
      _ = ((2 : ℝ≥0∞) ^ 95)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 96 = 2 * 2 ^ 95 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hq_top : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 96 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hq_le
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 96) ≤ 2 ^ 32 := by
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 96)
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 95)⁻¹ := mul_le_mul' (by exact_mod_cast hQ) hq_le
      _ = 2 ^ 32 := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 32 * 2 ^ 95 by rw [← pow_add],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  refine ⟨?_, hq_top, hq_le, hQq⟩
  have hFM := detFMHyp_of_adaptiveEarlyHit P (1 : Salt)
    (fun r i => by simpa using hline r i)
    (fun r => by rw [hr0 r, hcard]) adv Q L
  rwa [hcard] at hFM

/-- Bill of a good key as a rational number. -/
def betaQ (Q : Nat) : ℚ :=
  Q * Btot + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ 95) + Q * (1 / 2 ^ 95) * (Q * (1 / 2 ^ 95))) + 2 ^ thE Q * Cross.m2C)

theorem betaQ_le {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) : ∃ r ∈ [rateA, rateB], betaQ Q ≤ Q * r := by
  have hm := numbers.2.2.1
  have h1' : ((Q_MIN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have h2' : (Q : ℚ) ≤ 2 ^ 127 := by exact_mod_cast h2
  have hq0 : (0 : ℚ) < (Q_MIN : Nat) := by exact Nat.cast_pos.mpr (by decide +kernel)
  have key : ∀ {x K : ℚ}, 0 ≤ x → 0 < K → K ≤ Q → x ≤ Q * (x / K) := fun {x K} hx hK hKQ => by
    rw [mul_div_assoc', le_div_iff₀ hK, mul_comm]; exact mul_le_mul_of_nonneg_right hKQ hx
  have sq : ∀ {M : ℚ}, (Q : ℚ) ≤ M → (Q : ℚ) * Q ≤ Q * M := fun h => mul_le_mul_of_nonneg_left h (by positivity)
  by_cases h : Q ≤ 2 ^ 95
  · refine ⟨rateA, by simp, ?_⟩
    have a := key (x := 2 ^ 46 * Cross.m2C + 1 / 2 ^ 367) (by positivity) hq0 h1'
    have b := sq (show (Q : ℚ) ≤ 2 ^ 95 by exact_mod_cast h)
    have hstep : betaQ Q ≤ (Q : ℚ) * (Btot + 2 / 2 ^ 141 + (2 ^ 46 * Cross.m2C + 1 / 2 ^ 367) / ((Q_MIN : Nat) : ℚ)) := by
      unfold betaQ thE; rw [if_pos h]
      generalize (2 ^ 46 * Cross.m2C + 1 / 2 ^ 367) / ((Q_MIN : Nat) : ℚ) = y at *
      generalize Cross.m2C = m at *; generalize Btot = B at *
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left rateA_ge (by positivity))
  · refine ⟨rateB, by simp, ?_⟩
    have h95 : (2 ^ 95 : ℚ) ≤ Q := by exact_mod_cast (Nat.lt_of_not_le h).le
    have a := key (x := 2 ^ 101 * Cross.m2C + 1 / 2 ^ 367) (by positivity) (by positivity) h95
    have b := sq h2'
    unfold betaQ rateB thE; rw [if_neg h]
    generalize (2 ^ 101 * Cross.m2C + 1 / 2 ^ 367) / (2 ^ 95 : ℚ) = y at *
    generalize Cross.m2C = m at *; generalize Btot = B at *
    linarith

/-- Everything that one key costs. -/
noncomputable def keyCost (P : Prm Salt GoodDigest) (A : Adv Salt Message GoodDigest) (Q : Nat) : ℝ≥0∞ :=
  r97Cost P covL cE A Q LIFETIME + Q * halfCost P

theorem r97_le {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127)
    {B m : ℚ} (h : MaxFormHyp P covL LIFETIME EARLY_CAP cE (ofQ B) ∧ Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m)) (hB : 0 ≤ B) (hm : 0 ≤ m) :
    r97Cost P covL cE A Q LIFETIME ≤
      ofQ (Q * B + 1 / 2 ^ 367 + (1 / 2 ^ thE Q * (Q * (1 / 2 ^ 95) + Q * (1 / 2 ^ 95) * (Q * (1 / 2 ^ 95))) + 2 ^ thE Q * m)) := by
  obtain ⟨hFM, hqt, hqle, hQq⟩ := detFMHyp_r96 P hP.line hP.r0 A Q LIFETIME hQ
  refine (r96Cost_le_r96 P covL covL_mono A Q LIFETIME h.1 hFM hqt hQq h.2 ((2 : ℝ≥0∞) ^ thE Q)⁻¹
    (ENNReal.inv_ne_zero.mpr (by simp)) (ENNReal.inv_ne_top.mpr (by positivity))).trans ?_
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  rw [ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul hQ0, ofQ_mul (by positivity), ofQ_add (by positivity) (by positivity), ofQ_mul (by positivity) (Q * (1 / 2 ^ 95)),
    ofQ_mul hQ0, ofQ_mul (by positivity) m, ofQ_nat, ofQ_pow, ofQ_pow_inv 95, ofQ_pow_inv (thE Q), inv_inv, ← sq]
  have he : ENNReal.ofReal (Real.exp (-255)) ≤ ofQ (1 / 2 ^ 367) := by
    unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le
  gcongr

theorem strong_key (H : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ ofQ (betaQ Q) := by
  obtain ⟨n1, n2, n3, n4, n5, -, -, n8, -⟩ := numbers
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
  have hx : (0 : ℚ) ≤ 1 / 2 ^ thE Q * (Q * (1 / 2 ^ 95) + Q * (1 / 2 ^ 95) * (Q * (1 / 2 ^ 95))) := by positivity
  have hQB := mul_le_mul_of_nonneg_left n7 (show (0 : ℚ) ≤ Q by positivity)
  unfold betaQ
  generalize (1 : ℚ) / 2 ^ thE Q * (Q * (1 / 2 ^ 95) + Q * (1 / 2 ^ 95) * (Q * (1 / 2 ^ 95))) = x at *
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

/-- **The bill.** -/
theorem bill_le (H : TableFacts) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨r, hr, hle⟩ := betaQ_le h1 h2
  have hnum := numbers.2.2.2.2.2.2.2.2 r hr
  obtain ⟨hts, htw⟩ := alive_tail σ fails hF
  have havg := twoTier_avg σ (fun e => keyCost (P e) (A e) Q) (fun e => wgt (alive (fails e)))
    (fun e h => strong_key H (hP e) h (A e) h2) (fun e h => weak_key H (hP e) h (A e) h2) (fun e => any_key (P e) (A e) h2) hts htw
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
  have hq0 : (0 : ℚ) < (Q_MIN : Nat) := by exact Nat.cast_pos.mpr (by decide +kernel)
  have h1' : ((Q_MIN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have key : ∀ {x : ℚ}, 0 ≤ x → x ≤ Q * (x / (Q_MIN : Nat)) := fun {x} hx => by
    rw [mul_div_assoc', le_div_iff₀ hq0, mul_comm]; exact mul_le_mul_of_nonneg_right h1' hx
  have a := key (x := 4 * (1 / 2 ^ 160)) (by positivity)
  have b := key (x := 1 / 2 ^ 145) (by positivity)
  calc (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * betaQ Q + 4 * (1 / 2 ^ 160)) + 1 / 2 ^ 145
      ≤ (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * (Q * r) + Q * (4 * (1 / 2 ^ 160) / (Q_MIN : Nat))) + Q * (1 / 2 ^ 145 / (Q_MIN : Nat)) := by
        gcongr
    _ = Q * ((1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / (Q_MIN : Nat)) + 1 / 2 ^ 145 / (Q_MIN : Nat)) := by ring
    _ ≤ Q * (1 / 2 ^ 127) := mul_le_mul_of_nonneg_left hnum (by positivity)

end ShrincsGolfCandidate.KeyW.Security
