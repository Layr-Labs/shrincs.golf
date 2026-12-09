import ShrincsGolfCandidate.M167_2832.MaxFormClosure

/-!
# Two-tier position loss (`TwoTier.lean`)

The security value is evaluated at `|survivingPos| ≥ M_PR`. Keys with `M_WK ≤ |survivingPos| < M_PR` cost at most
`5` times that value, so `Pr[|survivingPos| < M_PR] ≤ 2^-24` is enough, and the tail `2^-160` is needed only at
`M_WK = 196,744,000,000`. The weak value comes from the unchanged occupancy tables: going from `M_PR` to `M_WK`
multiplies the mass of load `k ≤ 64` by at most `(M_PR / M_WK)^64 < 11/5`.
-/

namespace ShrincsGolfCandidate.M167_2832.TwoTier

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccSummary160
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg_mono_fn)
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.VarDecomp hiding ind sampleList
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false

private theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * g x) = c * expectedValue mx g := by
  simp only [mul_comm c]; exact expectedValue_mul_const mx g c

/-- Weak threshold: at most `2,283,999 / 299 / 12 / 5` failed leaves in layers `0 / 1 / 2 / 3`. -/
abbrev M_WK : Nat := 196744000000

/-! ### 1. Occupancy averages at `M_WK` from the averages at `M_PR` -/

private theorem pmf_weak_le {k : Nat} (hk : k ≤ 64) :
    binomPmfR (1 / (M_WK : ℝ)) LOAD_R97 k ≤ (11 / 5 : ℝ) * binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k := by
  have hp : (0 : ℝ) < 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
  have h1 : (1 / (M_WK : ℝ)) ^ k ≤ (11 / 5 : ℝ) * (1 / (M_PR : ℝ)) ^ k := by
    have he : 1 / (M_WK : ℝ) = ((M_PR : ℝ) / M_WK) * (1 / (M_PR : ℝ)) := by
      unfold M_PR M_WK; norm_num
    have hr : ((M_PR : ℝ) / M_WK) ^ k ≤ 11 / 5 :=
      (pow_le_pow_right₀ (by unfold M_PR M_WK; norm_num) hk).trans (by unfold M_PR M_WK; norm_num)
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  have h2 : (1 - 1 / (M_WK : ℝ)) ^ (LOAD_R97 - k) ≤ (1 - 1 / (M_PR : ℝ)) ^ (LOAD_R97 - k) :=
    pow_le_pow_left₀ (by unfold M_WK; norm_num) (by unfold M_PR M_WK; norm_num) _
  unfold binomPmfR
  calc (LOAD_R97.choose k : ℝ) * (1 / (M_WK : ℝ)) ^ k * (1 - 1 / (M_WK : ℝ)) ^ (LOAD_R97 - k)
      ≤ (LOAD_R97.choose k : ℝ) * ((11 / 5 : ℝ) * (1 / (M_PR : ℝ)) ^ k) *
          (1 - 1 / (M_PR : ℝ)) ^ (LOAD_R97 - k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (pow_nonneg (by unfold M_WK; norm_num) _) (by positivity)
    _ = _ := by ring

private theorem tail_weak_le :
    ((LOAD_R97 : ℝ) * (1 / (M_WK : ℝ))) ^ (64 + 1) / (((64 + 1 : Nat).factorial : Nat) : ℝ) ≤
      ((2 : ℝ) ^ 139)⁻¹ := by
  have h : LOAD_R97 ^ 65 * 2 ^ 139 ≤ Nat.factorial 65 * M_WK ^ 65 := by decide +kernel
  have hR : ((LOAD_R97 ^ 65 * 2 ^ 139 : Nat) : ℝ) ≤ ((Nat.factorial 65 * M_WK ^ 65 : Nat) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow LOAD_R97, Nat.cast_pow M_WK, Nat.cast_pow 2,
    Nat.cast_ofNat] at hR
  have hM : (0 : ℝ) < (M_WK : ℝ) ^ 65 := by unfold M_WK; positivity
  have hf : (0 : ℝ) < ((Nat.factorial 65 : Nat) : ℝ) := by exact_mod_cast Nat.factorial_pos 65
  change ((LOAD_R97 : ℝ) * (1 / (M_WK : ℝ))) ^ 65 / ((Nat.factorial 65 : Nat) : ℝ) ≤ _
  rw [mul_one_div, div_pow, div_div, div_le_iff₀ (mul_pos hM hf), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- For monotone `0 ≤ f ≤ 1` and every `m ≥ M_WK`, the average at `m` costs at most `11/5` times the
average at `M_PR`, plus `2^-139`. -/
theorem avg_weak_le {m : Nat} (hm : M_WK ≤ m) {f : Nat → ℝ} (hmono : Monotone f)
    (hf0 : ∀ q, 0 ≤ f q) (hf1 : ∀ q, f q ≤ 1) :
    avg (1 / (m : ℝ)) LOAD_R97 f ≤
      (11 / 5 : ℝ) * avg (1 / (M_PR : ℝ)) LOAD_R97 f + ((2 : ℝ) ^ 139)⁻¹ := by
  have hWpos : (0 : ℝ) < (M_WK : ℝ) := by unfold M_WK; norm_num
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hWpos (by exact_mod_cast hm)
  have hp0 : (0 : ℝ) ≤ 1 / (M_WK : ℝ) := by positivity
  have hp1 : 1 / (M_WK : ℝ) ≤ 1 := by unfold M_WK; norm_num
  refine (avg_mono_p (by positivity) (one_div_le_one_div_of_le hWpos (by exact_mod_cast hm)) hp1
    LOAD_R97 hmono).trans ?_
  have htail := (avg_tail_le hp0 hp1 LOAD_R97 64).trans tail_weak_le
  rw [avg_eq_sum_binom] at htail ⊢
  rw [avg_eq_sum_binom, Finset.mul_sum]
  refine le_trans ?_ (add_le_add le_rfl htail)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hW := binomPmfR_nonneg hp0 hp1 LOAD_R97 k
  have hP : 0 ≤ binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k :=
    binomPmfR_nonneg (by positivity) (by unfold M_PR; norm_num) LOAD_R97 k
  by_cases hk : 64 < k
  · rw [if_pos hk, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (hf1 k) hW
    have h2 : 0 ≤ (11 / 5 : ℝ) * (binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k * f k) :=
      mul_nonneg (by norm_num) (mul_nonneg hP (hf0 k))
    linarith
  · rw [if_neg hk, mul_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pmf_weak_le (by omega)) (hf0 k)

/-! ### 2. Mean, `MaxFormHyp` and `Cov2Hyp` at every position count `≥ M_WK` -/

private theorem unif_mpr :
    ∀ p : Fin M_PR, Pr[= p | ($ᵗ (Fin M_PR) : ProbComp (Fin M_PR))] = (Fintype.card (Fin M_PR) : ℝ≥0∞)⁻¹ :=
  fun p => probOutput_uniformSample (Fin M_PR) p

private theorem unit_pos : (0 : ℝ) < (UNIT : ℝ) := by unfold UNIT; norm_num

/-- The mean table, read off `occ_mean_le` at a reference set of `M_PR` positions. -/
private theorem avg_mean_ref :
    avg (1 / (M_PR : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCoveredList) ≤ muTotR := by
  have h := occ_mean_le ($ᵗ (Fin M_PR)) unif_mpr (by rw [Fintype.card_fin])
  rw [mean_covDen_eq _ sampleBgsChoice bgsCoveredList unif_mpr (by rw [Fintype.card_fin]; decide) LOAD_R97,
    Fintype.card_fin] at h
  exact (ENNReal.ofReal_le_ofReal_iff muTotR_nonneg).mp h

attribute [local instance 10] Classical.propDecidable in
private theorem avg_pair_ref :
    avg (1 / (M_PR : ℝ)) LOAD_R97 (pairCoverR sampleBgsChoice bgsCoveredList) ≤ (EP2_160 : ℝ) / (UNIT : ℝ) := by
  refine avg_occ_ep2_le le_rfl (pairCoverR_mono sampleBgsChoice bgsCoveredList_mono)
    (pairCoverR_zero sampleBgsChoice bgsCoveredList_nil) (pairCoverR_nonneg sampleBgsChoice)
    (pairCoverR_le_one sampleBgsChoice) (fun q _ hq => ?_)
  rw [pairCoverR_bgs_eq_umean q]
  have hq_r : ((umean (Fin q → BgsChoice) fun H =>
        (umean BgsChoice fun t => if bgsCovered H t then (1 : ℚ) else 0) ^ 2 : ℚ) : ℝ) ≤
      ((((((min 256 (q + 16 * (q / 15)) : Nat) : ℚ) ^ 5 * ((min 256 q : Nat) : ℚ) / (256 : ℚ) ^ 6) *
        ((diagTbl q 0 : ℚ) / (UNIT : ℚ)) + (buRow q : ℚ) / (UNIT : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast umean_bgsCovered_sq_le hq
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq_r

/-- Weak-tier mean. -/
noncomputable def muWR : ℝ := (11 / 5 : ℝ) * muTotR + ((2 : ℝ) ^ 139)⁻¹

theorem muWR_nonneg : 0 ≤ muWR := by have := muTotR_nonneg; unfold muWR; positivity

/-- The weak value per query, `c + a · μ_weak`, is at most `5 c`. -/
private theorem weak_value_le_cMax : cMaxR + aAccR * muWR ≤ 5 * cMaxR := by
  unfold muWR muTotR cMaxR cNumM167 cDenM167 aAccR
  unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
    HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG OccSummary160.MU_TOT_160 UNIT
  push_cast; norm_num

/-- The weak value is at most `5` times the strong one; of `B_splitR` only `cMaxR ≤ B_splitR` is used. -/
theorem weak_value_le : cMaxR + aAccR * muWR ≤ 5 * B_splitR :=
  weak_value_le_cMax.trans (mul_le_mul_of_nonneg_left cMaxR_le_splitR (by norm_num))

private theorem weak_m2_le :
    muWR ^ 2 + (1 / (M_WK : ℝ)) * ((11 / 5 : ℝ) * ((EP2_160 : ℝ) / (UNIT : ℝ)) + ((2 : ℝ) ^ 139)⁻¹) ≤ 5 * m2R := by
  unfold muWR muTotR m2R M_WK
  unfold OccSummary160.MU_TOT_160 OccSummary160.M2_B6_256 OccSummary160.EP2_160 UNIT
  push_cast; norm_num

theorem maxForm_weak {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_WK ≤ Fintype.card Pos) (hacc : P.accProb ≤ ENNReal.ofReal aAccR) :
    MaxFormHyp P covPair (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal (5 * B_splitR)) := by
  unfold MaxFormHyp
  rw [load_r97_eq, hdist, sampleList_r97_eq_varDecomp]
  have hpt : ∀ t, max cMax (Ycov P covPair t) ≤
      cMax + ENNReal.ofReal aAccR * covDen posD sampleBgsChoice bgsCoveredList t := fun t => by
    rw [Ycov_eq_accProb_mul_cov, cov_eq_covDen P posD hdist t]
    exact max_le le_self_add ((mul_le_mul' hacc le_rfl).trans le_add_self)
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_const_mul,
    mean_covDen_eq posD sampleBgsChoice bgsCoveredList hpos (le_trans (by decide) hN) LOAD_R97]
  have hmean : avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCoveredList) ≤ muWR := by
    refine (avg_weak_le hN (cover1R_mono sampleBgsChoice bgsCoveredList_mono)
      (cover1R_nonneg sampleBgsChoice) (cover1R_le_one sampleBgsChoice)).trans ?_
    have := avg_mean_ref
    unfold muWR; linarith
  unfold cMax
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hmean))).trans ?_
  rw [← ENNReal.ofReal_mul aAccR_nonneg,
    ← ENNReal.ofReal_add cMaxR_nonneg (mul_nonneg aAccR_nonneg muWR_nonneg)]
  exact ENNReal.ofReal_le_ofReal weak_value_le

theorem cov2_weak {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_WK ≤ Fintype.card Pos) :
    Cov2Hyp P covPair (2 ^ 40) R97_EARLY_CAP (ENNReal.ofReal (5 * m2R)) := by
  unfold Cov2Hyp
  rw [load_r97_eq, hdist, sampleList_r97_eq_varDecomp,
    show (fun t => cov P covPair t ^ 2) = fun t => covDen posD sampleBgsChoice bgsCoveredList t ^ 2 from
      funext fun t => by rw [cov_eq_covDen P posD hdist t]]
  refine (secondMoment_covDen_le posD sampleBgsChoice bgsCoveredList hpos (le_trans (by decide) hN)
    bgsCoveredList_mono LOAD_R97).trans (ENNReal.ofReal_le_ofReal ?_)
  have hWpos : (0 : ℝ) < (M_WK : ℝ) := by unfold M_WK; norm_num
  have hNpos : (0 : ℝ) < (Fintype.card Pos : ℝ) := lt_of_lt_of_le hWpos (by exact_mod_cast hN)
  have hinv : 1 / (Fintype.card Pos : ℝ) ≤ 1 / (M_WK : ℝ) :=
    one_div_le_one_div_of_le hWpos (by exact_mod_cast hN)
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := hinv.trans (by unfold M_WK; norm_num)
  have h1 := avg_weak_le hN (cover1R_mono sampleBgsChoice bgsCoveredList_mono)
    (cover1R_nonneg sampleBgsChoice) (cover1R_le_one sampleBgsChoice)
  have h2 := avg_weak_le hN (pairCoverR_mono sampleBgsChoice bgsCoveredList_mono)
    (pairCoverR_nonneg sampleBgsChoice) (pairCoverR_le_one sampleBgsChoice)
  have h1' := avg_mean_ref
  have h2' := avg_pair_ref
  have h0 := avg_nonneg' (by positivity) hp1 LOAD_R97 (cover1R_nonneg (cov := bgsCoveredList) sampleBgsChoice)
  refine le_trans (add_le_add (pow_le_pow_left₀ h0 (h1.trans (b := _) (c := muWR) ?_) 2)
    (mul_le_mul hinv (h2.trans (add_le_add (mul_le_mul_of_nonneg_left h2' (by norm_num)) le_rfl))
      (avg_nonneg' (by positivity) hp1 LOAD_R97 (pairCoverR_nonneg sampleBgsChoice)) (by positivity))) weak_m2_le
  unfold muWR; linarith

/-- What the security proof needs from the occupancy tables at `≥ M` positions: value `B`, second moment `m₂`. -/
def PairFacts (M : Nat) (B m₂ : ℝ≥0∞) : Prop :=
  ∀ {G Pos : Type} [Fintype Pos] [DecidableEq Pos] (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos),
    P.dist = digestD posD sampleBgsChoice → (∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) →
    M ≤ Fintype.card Pos → Fintype.card Pos ≤ HT_INST → P.accProb ≤ ENNReal.ofReal aAccR →
    MaxFormHyp P covPair (2 ^ 40) R97_EARLY_CAP cMax B ∧ Cov2Hyp P covPair (2 ^ 40) R97_EARLY_CAP m₂

/-- The facts at `M_PR` positions (proved from the tables by `SplitFinal.strongFacts`). -/
def StrongFacts : Prop := PairFacts M_PR (ENNReal.ofReal B_splitR) (ENNReal.ofReal m2R)

theorem pairFacts_weak : PairFacts M_WK (ENNReal.ofReal (5 * B_splitR)) (ENNReal.ofReal (5 * m2R)) :=
  fun P posD hdist hpos hN _ hacc => ⟨maxForm_weak P posD hdist hpos hN hacc, cov2_weak P posD hdist hpos hN⟩

/-! ### 3. Two-tier averaging -/

/-- **Two-tier key average.** `f ≤ β` above `Ms`, `f ≤ k · β` above `Mw`, `f ≤ b` always. -/
theorem twoTier_avg {Ω : Type} (σ : ProbComp Ω) (f : Ω → ℝ≥0∞) (card : Ω → Nat) {Ms Mw : Nat}
    {β k b εs εw : ℝ≥0∞}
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
  rw [expectedValue_add, expectedValue_add, ev_const, ev_const_mul, ev_const_mul,
    ← probEvent_eq_ev_ind, ← probEvent_eq_ev_ind]
  calc _ ≤ β + k * β * εs + b * εw :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hεs)) (mul_le_mul' le_rfl hεw)
    _ = _ := by ring

/-- Per-query value left after paying for the weak tier. -/
noncomputable def perQ : ℝ := (((2 : ℝ) ^ 127) * (1 + 5 / 2 ^ 24))⁻¹

end ShrincsGolfCandidate.M167_2832.TwoTier
