-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Key
import ShrincsGolfCandidate.S54.Projection
set_option debug.skipKernelTC true

/-! Bound early hits under the actual stride law. The moment input concerns
only the independent digest tape at the selected cap. -/
namespace ShrincsGolfCandidate.J7

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 (Adv Cov2Hyp sampleList initSt)
open Bgs4.Ext2899.EarlyTail
open S2769 (HTPos  EARLY_CAPM wgt)
open S2769.Red.PkJ (RowFailLaw rowAlive)
open S2795.Security (ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono twoTier_avg)
open KeyW.Security (alive_tail cap_ratio_le_w)
open J3 (EarlyException rowCovered rowCovered_mono)
open S54 (Params IsKey Salt saltRate rate coverageParams detFMHyp_stride
  detGame run)
open scoped ENNReal NNReal

theorem saltRate_pos : 0 < saltRate := by decide +kernel

theorem rate_ofQ : rate = ofQ saltRate := rfl

noncomputable def earlyTailCap (cap Q : ℕ) : ℝ≥0∞ :=
  ⨅ (w : ℝ≥0), (1 + (w : ℝ≥0∞) * rate) ^ Q / (1 + (w : ℝ≥0∞)) ^ (cap + 1)

theorem earlyTailCap_le_one (cap Q : ℕ) : earlyTailCap cap Q ≤ 1 := by
  refine (iInf_le _ (0 : ℝ≥0)).trans ?_
  simp

/-- Window discharge lemma for `earlyTailCap`: uses the stride rate and the selected cap. -/
theorem earlyTailCap_le_of_w (cap Q k : ℕ) {X : ℚ} (hX : 0 ≤ X)
    (hQX : (Q : ℚ) * saltRate ≤ X)
    (hnum : X * (1 / 2 ^ k) - ((cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    earlyTailCap cap Q ≤ ofQ (1 / 2 ^ 367) := by
  let w0 : ℝ≥0 := ⟨(1 : ℝ) / 2 ^ k, by positivity⟩
  have hw0 : (w0 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ k) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  have hqt : rate ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQq : (Q : ℝ≥0∞) * rate ≤ ofQ X := by
    rw [← ofQ_nat Q, rate_ofQ, ← ofQ_mul (Nat.cast_nonneg Q)]
    exact ofQ_mono hQX
  have hnum' : X * (1 / 2 ^ k) - ((cap : ℚ) + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255 := by
    simpa [Nat.cast_add, Nat.cast_one] using hnum
  refine (iInf_le _ w0).trans ?_
  rw [hw0]
  refine (cap_ratio_le_w Q cap k rate hqt hX hQq hnum').trans ?_
  unfold ofQ
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact exp_neg255_le


theorem earlyTailCap_earlyCapM_le (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    earlyTailCap EARLY_CAPM Q ≤ ofQ (1 / 2 ^ 367) := by
  apply earlyTailCap_le_of_w EARLY_CAPM Q 5 (X := 2^36 + 2^17) (by positivity)
  · exact (mul_le_mul_of_nonneg_right (show (Q : ℚ) ≤ 2^127 by exact_mod_cast hQ)
      saltRate_pos.le).trans (by decide +kernel)
  · decide +kernel

/-- Exact AM-GM bound on the unsigned early-hit + coverage-second-moment term, optimized over
all weights `θ ∈ (0, ∞)`. -/
noncomputable def earlyAmgmCap (cap Q : ℕ) : ℝ≥0∞ :=
  ⨅ (θ : {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤}),
    θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
      θ.1⁻¹ * ofQ (m2Cap92 cap)

/-- Window discharge lemma for `earlyAmgmCap`: instantiate any positive rational weight `th`. -/
theorem earlyAmgmCap_le_of_th92 (cap Q : ℕ) {th : ℚ} (hth : 0 < th) :
    earlyAmgmCap cap Q ≤
      ofQ (th * (Q * saltRate + Q * saltRate * (Q * saltRate)) +
        (1 / th) * m2Cap92 cap) := by
  have hθ0 : ofQ th ≠ 0 := by
    unfold ofQ
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact_mod_cast hth
  have hθt : ofQ th ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ofQ th)⁻¹ = ofQ (1 / th) := by
    unfold ofQ
    rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hth)]
  refine (iInf_le _ ⟨ofQ th, hθ0, hθt⟩).trans (le_of_eq ?_)
  have hm := m2Cap92_nonneg cap
  have hs := saltRate_pos
  change ofQ th * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
      (ofQ th)⁻¹ * ofQ (m2Cap92 cap) = _
  rw [hinv, ← ofQ_mul hth.le, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)]

/-- Cap-parameterized replacement for `J4.earlyStrong`: overflow Chernoff tail plus AM-GM term. -/
noncomputable def earlyStrongCap (cap Q : ℕ) : ℝ≥0∞ :=
  earlyTailCap cap Q + earlyAmgmCap cap Q

/-! ### Per-key bounds and their average -/

theorem earlyKey_le_cap_quarter {S : Finset HTPos} {P : Params S2769.PairedVerify.Item}
    (hP : IsKey S P) (A : Adv Salt Message S2769.PairedVerify.Item)
    {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (cap : ℕ)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    {m : ℝ≥0∞} (hC2 : Cov2Hyp (coverageParams P) rowCovered ShrincsGolf.LIFETIME cap (4 * m)) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyTailCap cap Q +
        (θ * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
          θ⁻¹ * m) := by

  have hFM := (detFMHyp_stride P hP.line hP.r0 hP.attempts hP.acc_le A Q ShrincsGolf.LIFETIME hQ).1
  refine (S54.earlyException_run_le_quarter P rowCovered rowCovered_mono A Q ShrincsGolf.LIFETIME cap θ hθ0 hθt).trans ?_
  have htail : Pr[fun c => cap < c.early.length | detGame P A Q ShrincsGolf.LIFETIME] ≤
      earlyTailCap cap Q :=
    le_iInf fun w => tail_le_of_FM hFM (w : ℝ≥0∞) ENNReal.coe_ne_top cap
  have hs := saltRate_pos
  have hsq : expectedValue (detGame P A Q ShrincsGolf.LIFETIME)
        (fun c => (c.early.length : ℝ≥0∞) ^ 2) ≤
      ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) := by
    have hQ0 : (0 : ℚ) ≤ Q := by positivity
    rw [ofQ_add (by positivity) (by positivity),
      ofQ_mul (by positivity) (Q * saltRate),
      ofQ_mul hQ0, ofQ_nat, ← rate_ofQ, ← sq]
    exact ev_sq_le_of_FM hFM
  refine add_le_add htail (add_le_add (mul_le_mul' le_rfl hsq)
    ((mul_le_mul' le_rfl hC2).trans_eq ?_))
  rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), mul_assoc, mul_left_comm θ⁻¹,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem earlyKey_le_cap_theta {S : Finset HTPos} {P : Params S2769.PairedVerify.Item}
    (hP : IsKey S P) (A : Adv Salt Message S2769.PairedVerify.Item)
    {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (cap : ℕ)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    {m : ℝ≥0∞} (hC2 : Cov2Hyp (coverageParams P) rowCovered ShrincsGolf.LIFETIME cap m) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyTailCap cap Q +
        (θ * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
          θ⁻¹ * m) :=
  earlyKey_le_cap_quarter hP A hQ cap θ hθ0 hθt (hC2.trans
    (by simpa using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 4) (le_refl m)))

section
variable {cap : ℕ} (moments : Moments cap)
include moments

theorem earlyKey_le_cap_strong {S : Finset HTPos} {P : Params S2769.PairedVerify.Item}
    (hP : IsKey S P) (hM : Match2769.Zm ≤ wgt S)
    (A : Adv Salt Message S2769.PairedVerify.Item) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyStrongCap cap Q := by
  have : Nonempty {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤} := ⟨⟨1, one_ne_zero, ENNReal.one_ne_top⟩⟩
  unfold earlyStrongCap earlyAmgmCap
  rw [ENNReal.add_iInf]
  refine le_iInf fun θ => ?_
  exact earlyKey_le_cap_theta hP A hQ cap θ.1 θ.2.1 θ.2.2 (strong_cov2Hyp_cap92 moments hP.digest hM)

theorem earlyKey_le_cap_weak {S : Finset HTPos} {P : Params S2769.PairedVerify.Item}
    (hP : IsKey S P) (hW : Match2769.Zw ≤ wgt S)
    (A : Adv Salt Message S2769.PairedVerify.Item) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      5 * earlyStrongCap cap Q := by
  have : Nonempty {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤} := ⟨⟨1, one_ne_zero, ENNReal.one_ne_top⟩⟩
  unfold earlyStrongCap earlyAmgmCap
  rw [ENNReal.add_iInf, ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
  refine le_iInf fun θ => ?_
  refine (earlyKey_le_cap_theta hP A hQ cap θ.1 θ.2.1 θ.2.2 (weak_cov2Hyp_cap92 moments hP.digest hW)).trans ?_
  have h15 : (1 : ℝ≥0∞) ≤ 5 := by norm_num
  have hle1 : earlyTailCap cap Q ≤ 5 * earlyTailCap cap Q := by
    simpa using mul_le_mul' h15 (le_refl (earlyTailCap cap Q))
  have hle2 : θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) ≤
      5 * (θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate))) := by
    simpa using mul_le_mul' h15
      (le_refl (θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate))))
  calc earlyTailCap cap Q +
        (θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
          θ.1⁻¹ * (5 * ofQ (m2Cap92 cap)))
      ≤ 5 * earlyTailCap cap Q +
        (5 * (θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate))) +
          5 * (θ.1⁻¹ * ofQ (m2Cap92 cap))) :=
        add_le_add hle1 (add_le_add hle2 (by rw [mul_left_comm]))
    _ = 5 * (earlyTailCap cap Q +
          (θ.1 * ofQ (Q * saltRate + Q * saltRate * (Q * saltRate)) +
            θ.1⁻¹ * ofQ (m2Cap92 cap))) := by ring

end

/-- A single estimate on all keys above the weak cutoff also applies
above the strong cutoff. The factor five in the final bill is unchanged. -/
def UniformEarly (cap Q : ℕ) : Prop :=
  ∀ {S : Finset HTPos} {P : Params S2769.PairedVerify.Item}, IsKey S P → Match2769.Zw ≤ wgt S →
    ∀ A : Adv Salt Message S2769.PairedVerify.Item,
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyStrongCap cap Q

theorem uniform_of_quarter {cap Q : ℕ} (hQ : Q ≤ 2^127)
    (moment : Moment cap Match2769.Zw 4) : UniformEarly cap Q := by
  intro S P hp hs A
  have : Nonempty {t : ℝ≥0∞ // t ≠ 0 ∧ t ≠ ⊤} := ⟨⟨1, one_ne_zero, ENNReal.one_ne_top⟩⟩
  unfold earlyStrongCap earlyAmgmCap
  rw [ENNReal.add_iInf]
  exact le_iInf fun θ =>
    earlyKey_le_cap_quarter hp A hQ cap θ.1 θ.2.1 θ.2.2 (moment hp.digest hs)

open Bgs4.Ext2899.R97 (cov ev_const_mul mul_le_amgm)
open Bgs4.Ext2899.R97 (Ycov MaxFormHyp)
open S2795.Security (ofQ_pow)

/-- Even at the weak cutoff the digest is accepted with probability
at least 2⁻¹⁷. This converts the maximum estimate to an unweighted mean. -/
theorem acc_floor_tight {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hp : IsKey S P)
    (hs : Match2769.Zw ≤ wgt S) :
    1 ≤ 2^17 * (coverageParams P).accProb := by
  have h : 2^256 ≤ 2^17 * (wgt S * Fintype.card CodeW.Paired.Selection * S2769.WIRE_MULT) := by
    rw [CodeW.Paired.card_selection]
    exact le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hs)))
  rw [hp.digest.acc, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (by simp)), one_mul]
  exact_mod_cast h

theorem acc_floor {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hp : IsKey S P)
    (hs : Match2769.Zw ≤ wgt S) : 1 ≤ 2^20 * (coverageParams P).accProb :=
  (acc_floor_tight hp hs).trans (mul_le_mul' (by norm_num) le_rfl)

/-- A common lower bound for the window's AM-GM allowance. -/
theorem linear_le_amgm {cap Q : ℕ} (hm : 1 / 2^168 ≤ m2Cap92 cap) :
    ofQ (Q * saltRate * (1 / 2^84)) ≤ earlyAmgmCap cap Q := by
  have hs := saltRate_pos
  rw [ofQ_mul (by positivity)]
  refine le_iInf fun θ => (mul_le_amgm _ _ θ.1 θ.2.1 θ.2.2).trans ?_
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
  · rw [sq, ← ofQ_mul (by positivity)]
    exact ofQ_mono (le_add_of_nonneg_left (by positivity))
  · rw [sq, ← ofQ_mul (by positivity)]
    exact ofQ_mono (le_trans (by decide +kernel) hm)

private def meanLimit : ℚ := 2^17 * (3 * Match2769.c)

private theorem meanLimit_eq : ofQ meanLimit = 2^17 * ofQ (3 * Match2769.c) := by
  rw [meanLimit, ofQ_mul (by positivity), ofQ_pow]

/-- At larger budgets even a union over all possible early indices fits. -/
theorem cap_mean_le_amgm {cap Q : ℕ} (hc : cap ≤ 2^37) (hq : 2^107 ≤ Q)
    (hm : 1 / 2^168 ≤ m2Cap92 cap) :
    (cap : ℝ≥0∞) * (2^20 * ofQ (3 * Match2769.c)) ≤ earlyAmgmCap cap Q := by
  have hs := saltRate_pos
  rw [← ofQ_pow 20, ← ofQ_mul (by positivity : (0 : ℚ) ≤ 2^20), ← ofQ_nat cap, ← ofQ_mul (Nat.cast_nonneg _)]
  refine (ofQ_mono ?_).trans (linear_le_amgm hm)
  calc (cap : ℚ) * (2^20 * (3 * Match2769.c)) ≤ 2^37 * (2^20 * (3 * Match2769.c)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by decide +kernel)
    _ ≤ 2^107 * saltRate * (1 / 2^84) := by decide +kernel
    _ ≤ _ := by gcongr; exact_mod_cast hq

private theorem mean_le {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} {cap : ℕ}
    (hp : IsKey S P) (hs : Match2769.Zw ≤ wgt S)
    (weak : MaxFormHyp (coverageParams P) rowCovered ShrincsGolf.LIFETIME cap
        S2769.Red.PkE.circuitCharge (ofQ (3 * Match2769.c))) :
    expectedValue (sampleList P.dist (ShrincsGolf.LIFETIME + cap))
      (cov (coverageParams P) rowCovered) ≤ 2^17 * ofQ (3 * Match2769.c) := by
  refine le_trans ?_ (mul_le_mul' le_rfl weak)
  erw [← ev_const_mul]
  refine expectedValue_mono _ fun t => ?_
  have e : Ycov (coverageParams P) rowCovered t =
      (coverageParams P).accProb * cov (coverageParams P) rowCovered t := by
    unfold Ycov cov Bgs4.Ext2899.R97.Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  refine le_trans ?_ (mul_le_mul' le_rfl (le_max_right _ _))
  rw [e, ← mul_assoc]
  exact (one_mul _).symm.le.trans (mul_le_mul' (acc_floor_tight hp hs) le_rfl)

open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind ind_of ind_of_not)

/-- Pointwise in both tapes. The observer simulated by FirstHit.replay is
allowed to depend on the fixed base tape. Only the j = 1 estimate is used. -/
theorem first_hit_le {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (hp : IsKey S P)
    (A : Adv Salt Message S2769.PairedVerify.Item) {Q : ℕ} (hQ : Q ≤ 2^127) (L : ℕ)
    (b e : List S2769.PairedVerify.Item) : S54.fK P A Q L 0 b e ≤ Q * rate := by
  rw [S54.FirstHit.first_eq, probEvent_eq_ev_ind]
  have h := (detFMHyp_stride P hp.line hp.r0 hp.attempts hp.acc_le
    (S54.FirstHit.replay A (fun _ => none) b) Q L hQ).1 1
  simp only [Nat.choose_one_right, pow_one] at h
  refine le_trans (expectedValue_mono _ fun c => ?_) h
  by_cases hc : 0 < c.early.length
  · rw [ind_of hc]
    exact_mod_cast Nat.succ_le_of_lt hc
  · rw [ind_of_not hc]
    exact bot_le

/-- Count a fixed initial segment plus a term proportional to the query budget.
The digest tape used for coverage still has its original length. -/
def cutoff (Q : ℕ) := 510 + Q / 2^89

theorem cutoff_tail (Q : ℕ) : earlyTailCap (cutoff Q) Q ≤ ofQ (1 / 2^367) := by
  have hs := saltRate_pos
  apply earlyTailCap_le_of_w _ _ 0 (X := Q * saltRate) (by positivity) le_rfl
  have hd : (Q : ℚ) ≤ ((Q / 2^89 : ℕ) + 1 : ℚ) * 2^89 := by
    exact_mod_cast (show Q ≤ (Q / 2^89 + 1) * 2^89 by omega)
  have he := mul_le_mul_of_nonneg_right hd hs.le
  rw [mul_assoc] at he
  have hm := he.trans (mul_le_mul_of_nonneg_left
    (by decide +kernel : 2^89 * saltRate ≤ 1 / 2) (by positivity))
  unfold cutoff
  push_cast
  norm_num
  linarith only [hm]

/-- On the fixed part use the probability of the first hit. On the variable
part use probability one. Neither estimate conditions on later successes. -/
private theorem cutoff_price {M Q : ℕ} (hm : M ≤ cutoff Q) (hq : 1 ≤ Q) :
    ofQ (1 / 2^367) + M * (ofQ (min (Q * saltRate) 1) * ofQ meanLimit) ≤
      ofQ (Q * (1 / 2^190)) := by
  have hs := saltRate_pos
  have hn : 0 ≤ meanLimit := by decide +kernel
  have hd : ((Q / 2^89 : ℕ) : ℚ) ≤ (Q : ℚ) / 2^89 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2^89)).mpr
    exact_mod_cast Nat.div_mul_le_self Q (2^89)
  have hM : (M : ℚ) ≤ 510 + Q / (2^89 : ℚ) := by
    refine le_trans ?_ (add_le_add le_rfl hd)
    exact_mod_cast hm
  let p := min ((Q : ℚ) * saltRate) 1
  have hp : 0 ≤ p := by unfold p; positivity
  have hmul : (M : ℚ) * p ≤ Q * (510 * saltRate + 1 / 2^89) := by
    refine (mul_le_mul_of_nonneg_right hM hp).trans ?_
    rw [add_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) ?_
    exact le_of_eq (by ring)
  rw [← ofQ_mul hp, ← ofQ_nat M, ← ofQ_mul (Nat.cast_nonneg M),
    ← ofQ_add (by positivity) (by positivity), ← mul_assoc]
  apply ofQ_mono
  have h1 : (1 : ℚ) ≤ Q := by exact_mod_cast hq
  refine (add_le_add (le_mul_of_one_le_left (by positivity) h1)
    (mul_le_mul_of_nonneg_right hmul hn)).trans ?_
  rw [mul_assoc (Q : ℚ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (by decide +kernel) (Nat.cast_nonneg _)

/-- The weak maximum alone pays for early hits at any tape length.
The only cap-dependent term is the original overflow probability. -/
theorem earlyKey_le_linear {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} {cap Q : ℕ}
    (hp : IsKey S P) (hs : Match2769.Zw ≤ wgt S) (A : Adv Salt Message S2769.PairedVerify.Item)
    (hlo : 1 ≤ Q) (hQ : Q ≤ 2^127)
    (weak : MaxFormHyp (coverageParams P) rowCovered ShrincsGolf.LIFETIME cap
        S2769.Red.PkE.circuitCharge (ofQ (3 * Match2769.c))) :
    expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList P.dist cap) (fun e =>
        Pr[fun s => EarlyException rowCovered b e s.core | run P A Q ShrincsGolf.LIFETIME (initSt b e)])) ≤
      earlyTailCap cap Q + ofQ (Q * (1 / 2^190)) := by
  let M := min cap (cutoff Q)
  have hFM := (detFMHyp_stride P hp.line hp.r0 hp.attempts hp.acc_le A Q ShrincsGolf.LIFETIME hQ).1
  have tail : Pr[fun c => M < c.early.length | detGame P A Q ShrincsGolf.LIFETIME] ≤
      earlyTailCap cap Q + ofQ (1 / 2^367) := by
    refine le_trans (b := earlyTailCap M Q)
      (le_iInf fun w => tail_le_of_FM hFM (w : ℝ≥0∞) ENNReal.coe_ne_top M) ?_
    unfold M
    rcases min_choice cap (cutoff Q) with e | e <;> rw [e]
    · exact le_self_add
    · exact (cutoff_tail Q).trans le_add_self
  have first (b e) : S54.fK P A Q ShrincsGolf.LIFETIME 0 b e ≤ ofQ (min (Q * saltRate) 1) := by
    rcases min_choice ((Q : ℚ) * saltRate) 1 with h | h <;> rw [h]
    · rw [ofQ_mul (Nat.cast_nonneg _), ofQ_nat, ← rate_ofQ]
      exact first_hit_le hp A hQ _ b e
    · rw [show ofQ 1 = 1 by simp [ofQ]]
      exact probEvent_le_one
  have avg := mean_le hp hs weak
  rw [← meanLimit_eq] at avg
  refine (S54.earlyException_run_le_first P rowCovered rowCovered_mono A Q ShrincsGolf.LIFETIME
    cap M (min_le_left _ _) first).trans ?_
  refine (add_le_add tail (mul_le_mul' le_rfl (mul_le_mul' le_rfl avg))).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (cutoff_price (min_le_right _ _) hlo)

theorem uniform_of_linear {cap Q : ℕ} (hlo : 1 ≤ Q) (hQ : Q ≤ 2^127)
    (hm : 1 / 2^168 ≤ m2Cap92 cap)
    (weak : ∀ {S P}, S54.ReferenceKey S P → Match2769.Zw ≤ wgt S →
      MaxFormHyp P rowCovered ShrincsGolf.LIFETIME cap S2769.Red.PkE.circuitCharge
        (ofQ (3 * Match2769.c))) : UniformEarly cap Q := by
  intro S P hp hs A
  refine (earlyKey_le_linear hp hs A hlo hQ (weak hp.coverage hs)).trans (add_le_add le_rfl ?_)
  refine le_trans (ofQ_mono ?_) (linear_le_amgm hm)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by decide +kernel) (Nat.cast_nonneg _)

theorem uniform_of_first {cap Q : ℕ} (_hc : cap ≤ 2^37) (hlo : 1 ≤ Q) (hQ : Q ≤ 2^127)
    (hm : 1 / 2^168 ≤ m2Cap92 cap)
    (weak : ∀ {S P}, S54.ReferenceKey S P → Match2769.Zw ≤ wgt S →
      MaxFormHyp P rowCovered ShrincsGolf.LIFETIME cap S2769.Red.PkE.circuitCharge
        (ofQ (3 * Match2769.c))) : UniformEarly cap Q :=
  fun hp hs A => uniform_of_linear hlo hQ hm weak hp hs A

theorem uniform_of_mean {cap Q : ℕ} (hc : cap ≤ 2^37) (hlo : 2^120 ≤ Q) (hQ : Q ≤ 2^127)
    (hm : 1 / 2^168 ≤ m2Cap92 cap)
    (weak : ∀ {S P}, S54.ReferenceKey S P → Match2769.Zw ≤ wgt S →
      MaxFormHyp P rowCovered ShrincsGolf.LIFETIME cap S2769.Red.PkE.circuitCharge
        (ofQ (3 * Match2769.c))) : UniformEarly cap Q :=
  fun hp hs A => uniform_of_first hc ((by decide : 1 ≤ 2^120).trans hlo) hQ hm weak hp hs A

/-- Explicit `penv`-averaged bound on `EarlyException` for any cap `cap : ℕ`, any `Q ≤ 2 ^ 127`,
any key distribution satisfying the two laws, and any environment-indexed R97 adversary family `A`. -/
theorem earlyMean_le_of {cap : ℕ} {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat)) (P : Env → Params S2769.PairedVerify.Item)
    (hF : RowFailLaw σ fails) (hP : ∀ e, IsKey (rowAlive (fails e)) (P e))
    (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (A : Env → Adv Salt Message S2769.PairedVerify.Item) (bound : Moments cap ∨ UniformEarly cap Q) :
    expectedValue σ (fun e =>
      expectedValue (sampleList (P e).dist ShrincsGolf.LIFETIME) (fun b =>
        expectedValue (sampleList (P e).dist cap) (fun er =>
          Pr[fun s => EarlyException rowCovered b er s.core | run (P e) (A e) Q ShrincsGolf.LIFETIME (initSt b er)]))) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160) := by
  obtain ⟨hts, htw⟩ := alive_tail σ fails hF
  have havg := twoTier_avg σ
    (fun e => expectedValue (sampleList (P e).dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList (P e).dist cap) (fun er =>
        Pr[fun s => EarlyException rowCovered b er s.core | run (P e) (A e) Q ShrincsGolf.LIFETIME (initSt b er)])))
    (fun e => wgt (rowAlive (fails e)))
    (β := earlyStrongCap cap Q) (k := 5) (b := 1)
    (fun e hM => bound.elim
      (fun m => earlyKey_le_cap_strong m (hP e) hM (A e) hQ)
      (fun u => u (hP e) ((by decide : Match2769.Zw ≤ Match2769.Zm).trans hM) (A e)))
    (fun e hW => bound.elim
      (fun m => earlyKey_le_cap_weak m (hP e) hW (A e) hQ)
      (fun u => (u (hP e) hW (A e)).trans (by
        simpa only [one_mul] using
          mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 5) (le_refl (earlyStrongCap cap Q)))))
    (fun e => SpikeJ.ev_le_const _ fun _ => SpikeJ.ev_le_const _ fun _ => probEvent_le_one)
    hts htw
  rw [one_mul] at havg
  exact havg

section
variable {cap : ℕ} (moments : Moments cap)
include moments

theorem earlyMean_le_cap {Env : Type} (σ : ProbComp Env)
    (fails : Env → Set (Fin 4 × Nat)) (P : Env → Params S2769.PairedVerify.Item)
    (hF : RowFailLaw σ fails) (hP : ∀ e, IsKey (rowAlive (fails e)) (P e))
    (Q : ℕ) (hQ : Q ≤ 2 ^ 127)
    (A : Env → Adv Salt Message S2769.PairedVerify.Item) :
    expectedValue σ (fun e =>
      expectedValue (sampleList (P e).dist ShrincsGolf.LIFETIME) (fun b =>
        expectedValue (sampleList (P e).dist cap) (fun er =>
          Pr[fun s => EarlyException rowCovered b er s.core | run (P e) (A e) Q ShrincsGolf.LIFETIME (initSt b er)]))) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160) :=
  earlyMean_le_of σ fails P hF hP Q hQ A (.inl moments)

end
end ShrincsGolfCandidate.J7
