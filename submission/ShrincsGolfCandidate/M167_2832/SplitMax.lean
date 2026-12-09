import ShrincsGolfCandidate.M167_2832.SplitClosure
import ShrincsGolfCandidate.M167_2832.MaxFormClosure

/-!
# Heavy-path split: proof of the max-form bound (`SplitMax.lean`)

Light coverage is centred at its mean, heavy coverage is added to the high-load mean. The same-path part `d` of the
light second moment is paid by the mean split cost.
-/

set_option autoImplicit false

namespace ShrincsGolfCandidate.M167_2832.SplitMax

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccSummary160
  (Q_SPLIT MU_LO_160 MU_LO_W_160 pLoad binomPmfR binomPmfR_le_pLoad avg_eq_sum_binom)
open ShrincsGolfCandidate.M167_2832.OccFirewall (ForgeDirectFrom umean umean_congr)
open ShrincsGolfCandidate.M167_2832.VarDecomp
  (digestD covDen cover1R pairCoverR cover1R_nonneg cover1R_zero pairCoverR_nonneg mean_covDen_eq)
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.TruncMaxForm
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitClosure
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.M167_2832.MergeSummary (pairTblJ)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg)
open scoped BigOperators ENNReal

/-! ### 1. Light and heavy coverage of a list -/

/-- `isLight` for a list of signatures. -/
def lightL (hist : List BgsChoice) (t : BgsChoice) : Prop :=
  isLight (fun i : Fin hist.length => hist.get i) t

def bgsCovLight (hist : List BgsChoice) (t : BgsChoice) : Prop := bgsCovLo hist t ∧ lightL hist t

def bgsCovHeavy (hist : List BgsChoice) (t : BgsChoice) : Prop := bgsCovLo hist t ∧ ¬ lightL hist t

private theorem isLight_cast {n q : Nat} (h : n = q) (H : Fin q → BgsChoice) (t : BgsChoice) :
    isLight (fun i : Fin n => H (Fin.cast h i)) t ↔ isLight H t := by
  subst h; rfl

theorem lightL_ofFn_iff {q : Nat} (H : Fin q → BgsChoice) (t : BgsChoice) :
    lightL (List.ofFn H) t ↔ isLight H t := by
  unfold lightL
  rw [← isLight_cast (List.length_ofFn (f := H)) H t]
  have : (fun i : Fin (List.ofFn H).length => (List.ofFn H).get i) =
      fun i => H (Fin.cast (List.length_ofFn (f := H)) i) := by
    funext i; simp [Fin.cast]
  rw [this]

theorem bgsCovLo_ofFn_iff {q : Nat} (hq : q ≤ Q_SPLIT) (H : Fin q → BgsChoice) (t : BgsChoice) :
    bgsCovLo (List.ofFn H) t ↔ ForgeDirectFrom H t 0 := by
  unfold bgsCovLo
  rw [List.length_ofFn, forgeDirectList_ofFn_iff]
  exact and_iff_right hq

theorem split_cov (hist : List BgsChoice) (t : BgsChoice) (h : bgsCoveredList hist t) :
    bgsCovLight hist t ∨ (bgsCovHeavy hist t ∨ bgsCovHi hist t) := by
  by_cases hl : lightL hist t
  · exact (bgsCoveredList_split hist t h).imp (fun h => ⟨h, hl⟩) Or.inr
  · exact Or.inr ((bgsCoveredList_split hist t h).imp_left fun h => ⟨h, hl⟩)

/-- `split_moments` for the list predicates. -/
theorem split_moments_list {q : Nat} (hq : q ≤ Q_SPLIT) : ∃ d : ℝ, 0 ≤ d ∧
    pairCoverR sampleBgsChoice bgsCovLight q ≤ (offF (Fin q) : ℝ) + d ∧
    (2 : ℝ) ^ 72 * d + cover1R sampleBgsChoice bgsCovHeavy q ≤ (meanCost (Fin q) : ℝ) := by
  classical
  obtain ⟨d, hd, h1, h2⟩ := SplitSem.split_moments q
  refine ⟨d, by exact_mod_cast hd, ?_, ?_⟩
  · rw [pairCoverR_eq_umean_gen]
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    rw [Rat.cast_add] at h1'
    refine le_trans (le_of_eq ?_) h1'
    refine congrArg Rat.cast (umean_congr fun H => congrArg (· ^ 2) (umean_congr fun t => if_congr ?_ rfl rfl))
    exact and_congr (bgsCovLo_ofFn_iff hq H t) (lightL_ofFn_iff H t)
  · rw [cover1R_eq_umean_gen]
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul] at h2'
    refine le_trans (le_of_eq (congrArg₂ _ ?_ ?_)) h2'
    · norm_num [KAP]
    refine congrArg Rat.cast (umean_congr fun H => umean_congr fun t => if_congr ?_ rfl rfl)
    exact and_congr (bgsCovLo_ofFn_iff hq H t) (not_congr (lightL_ofFn_iff H t))

/-! ### 2. Weighted sums over the loads -/

/-- Sum of a table against the load weights, scale `1000 * 2 ^ 160`. -/
def wSum (T : Nat → Nat) : Nat :=
  ((List.range Q_SPLIT).map fun i => (if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) * T (i + 1)).sum

/-- Off-diagonal second moment summed over the loads, scale `2 ^ 256`. -/
abbrev EP2_OFF_256 : Nat := 199175229374502108165

theorem off_cert : wSum (fun q => pairTblJ q - diagOwn q) ≤ EP2_OFF_256 * (1000 * UNIT) := by
  decide +kernel

theorem cost_cert : wSum costTbl ≤ D_PATH_160 * (1000 * UNIT) := by
  decide +kernel

theorem v_off_cert :
    MU_LO_W_160 ^ 2 * M_PR + 1000000000 * 2 ^ 64 * EP2_OFF_256 ≤
      1000000000 * M_PR * 2 ^ 64 * V_OFF_256 := by
  decide +kernel

private theorem unit_pos : (0 : ℝ) < (UNIT : ℝ) := by
  change (0 : ℝ) < ((2 ^ 160 : Nat) : ℝ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 160

private theorem mpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity

private theorem wSum_eq (T : Nat → Nat) : wSum T =
    ∑ i ∈ Finset.range Q_SPLIT, (if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) * T (i + 1) := by
  have hgen (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Finset.sum_range_succ, ih]
  exact hgen Q_SPLIT _

/-- Weight of one load at `N` positions. -/
noncomputable def wt (N i : Nat) : ℝ := binomPmfR (1 / (N : ℝ)) LOAD_R97 (i + 1)

theorem wt_nonneg {N : Nat} (hN : M_PR ≤ N) (i : Nat) : 0 ≤ wt N i := by
  have h0 : (0 : ℝ) < N := mpr_pos.trans_le (by exact_mod_cast hN)
  have hN1 : 1 ≤ N := le_trans (by unfold M_PR; decide) hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have : 0 ≤ 1 - 1 / (N : ℝ) := by rw [sub_nonneg, div_le_one h0]; exact h1
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)) (pow_nonneg this _)

theorem wt_le {N i : Nat} (hN : M_PR ≤ N) (hN_le : N ≤ HT_INST) (hi : i < Q_SPLIT) :
    wt N i ≤ (((if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) : Nat) : ℝ) / (1000 * (UNIT : ℝ)) := by
  have hkL : i + 1 ≤ LOAD_R97 := le_trans hi (by decide)
  have h1 := mul_le_mul_of_nonneg_left (binom_load_m_le hN hN_le hkL) (Nat.cast_nonneg (α := ℝ) (LOAD_R97.choose (i + 1)))
  have h2 := binomPmfR_le_pLoad hkL
  have hfac : (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) =
      ((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000 := by split_ifs <;> norm_num
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ ((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000)
  rw [hfac] at h1
  unfold binomPmfR at h3
  unfold wt binomPmfR
  calc _ = (LOAD_R97.choose (i + 1) : ℝ) * ((1 / (N : ℝ)) ^ (i + 1) * (1 - 1 / (N : ℝ)) ^ (LOAD_R97 - (i + 1))) := by
        ring
    _ ≤ _ := h1
    _ = _ := by ring
    _ ≤ _ := h3
    _ = _ := by rw [Nat.cast_mul, div_mul_div_comm]

/-- A table with a checked sum bounds the weighted sum at every `N`. -/
theorem sum_wt_le {N : Nat} (hN : M_PR ≤ N) (hN_le : N ≤ HT_INST) {f : Nat → ℝ} {T : Nat → Nat} {C : Nat} {S : ℝ}
    (hS : 0 < S) (hf : ∀ i, i < Q_SPLIT → f (i + 1) ≤ (T (i + 1) : ℝ) / S) (hC : wSum T ≤ C * (1000 * UNIT)) :
    ∑ i ∈ Finset.range Q_SPLIT, wt N i * f (i + 1) ≤ (C : ℝ) / S := by
  have hU : (0 : ℝ) < 1000 * (UNIT : ℝ) := mul_pos (by norm_num) unit_pos
  have hC' : (wSum T : ℝ) ≤ (C : ℝ) * (1000 * (UNIT : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hC
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  calc ∑ i ∈ Finset.range Q_SPLIT, wt N i * f (i + 1)
      ≤ ∑ i ∈ Finset.range Q_SPLIT, (((if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) * T (i + 1) : Nat) : ℝ) /
          (1000 * (UNIT : ℝ)) / S := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        refine (mul_le_mul_of_nonneg_left (hf i hi) (wt_nonneg hN i)).trans
          ((mul_le_mul_of_nonneg_right (wt_le hN hN_le hi) (by positivity)).trans_eq ?_)
        rw [Nat.cast_mul (_ * _) (T _)]; ring
    _ = (wSum T : ℝ) / (1000 * (UNIT : ℝ)) / S := by
        rw [wSum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    _ ≤ (C : ℝ) / S := by
        refine div_le_div_of_nonneg_right ?_ hS.le
        rwa [div_le_iff₀ hU]

/-- An average of a function that lives on the loads `1..Q_SPLIT`. -/
theorem avg_eq_sum_wt (N : Nat) {f : Nat → ℝ} (h0 : f 0 = 0) (hK : ∀ k, Q_SPLIT < k → f k = 0) :
    avg (1 / (N : ℝ)) LOAD_R97 f = ∑ i ∈ Finset.range Q_SPLIT, wt N i * f (i + 1) := by
  rw [avg_eq_sum_binom, ← Finset.sum_subset (Finset.range_mono (show Q_SPLIT + 1 ≤ LOAD_R97 + 1 by decide))]
  · rw [Finset.sum_range_succ', h0, mul_zero, add_zero]; rfl
  · intro k _ hnk
    rw [hK k (by rw [Finset.mem_range] at hnk; omega), mul_zero]

theorem light_len (l : List BgsChoice) (b : BgsChoice) (h : Q_SPLIT < l.length) : ¬ bgsCovLight l b :=
  fun hc => (not_lt.mpr hc.1.1) h

theorem heavy_len (l : List BgsChoice) (b : BgsChoice) (h : Q_SPLIT < l.length) : ¬ bgsCovHeavy l b :=
  fun hc => (not_lt.mpr hc.1.1) h

/-- **Weighted form of `split_moments`**: `d` is the same-path second moment, averaged over the loads. -/
theorem split_avg {N : Nat} (hN : M_PR ≤ N) (hN_le : N ≤ HT_INST) (hT : SplitTables) : ∃ d : ℝ, 0 ≤ d ∧
    avg (1 / (N : ℝ)) LOAD_R97 (pairCoverR sampleBgsChoice bgsCovLight) ≤ (EP2_OFF_256 : ℝ) / (2 : ℝ) ^ 256 + d ∧
    (2 : ℝ) ^ 72 * d + avg (1 / (N : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCovHeavy) ≤ dPathR := by
  choose! d hd h1 h2 using fun q (hq : q ≤ Q_SPLIT) => split_moments_list hq
  refine ⟨∑ i ∈ Finset.range Q_SPLIT, wt N i * d (i + 1), ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (wt_nonneg hN i) (hd _ (Finset.mem_range.mp hi))
  · rw [avg_eq_sum_wt N (VarDecomp.pairCoverR_zero _ fun t h => bgsCovLo_nil t h.1)
      fun k hk => pairCoverR_eq_zero_of_gt _ light_len hk]
    refine le_trans ?_ (add_le_add_left (sum_wt_le hN hN_le (f := fun q => (offF (Fin q) : ℝ))
      (by positivity : (0 : ℝ) < 2 ^ 256) (fun i hi => ?_) off_cert) _)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h1 _ (Finset.mem_range.mp hi)) (wt_nonneg hN i)
    · have := (Rat.cast_le (K := ℝ)).mpr (hT (i + 1) (by omega) hi).1
      rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this
  · rw [avg_eq_sum_wt N (cover1R_zero _ fun t h => bgsCovLo_nil t h.1)
      fun k hk => cover1R_eq_zero_of_gt _ heavy_len hk]
    refine le_trans ?_ (sum_wt_le hN hN_le (f := fun q => (meanCost (Fin q) : ℝ))
      (by positivity : (0 : ℝ) < 2 ^ 160) (fun i hi => ?_) cost_cert)
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have := mul_le_mul_of_nonneg_left (h2 _ (Finset.mem_range.mp hi)) (wt_nonneg hN i)
      linarith
    · have := (Rat.cast_le (K := ℝ)).mpr (hT (i + 1) (by omega) hi).2
      rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this

/-- The off-diagonal variance in real numbers. -/
theorem v_off_le : (1 : ℝ) / 1000000000 * muLoR ^ 2 + 1 / (M_PR : ℝ) * ((EP2_OFF_256 : ℝ) / (2 : ℝ) ^ 256) ≤ vOffR := by
  have hc : (MU_LO_W_160 : ℝ) ^ 2 * (M_PR : ℝ) + 1000000000 * (2 : ℝ) ^ 64 * (EP2_OFF_256 : ℝ) ≤
      1000000000 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (V_OFF_256 : ℝ) := by exact_mod_cast v_off_cert
  have hU : (UNIT : ℝ) = (2 : ℝ) ^ 160 := by
    change ((2 ^ 160 : Nat) : ℝ) = _; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hM := mpr_pos
  unfold muLoR vOffR
  rw [hU]
  generalize (M_PR : ℝ) = M at *
  generalize (MU_LO_W_160 : ℝ) = A at *
  generalize (EP2_OFF_256 : ℝ) = E at *
  generalize (V_OFF_256 : ℝ) = V at *
  have hl : (1 : ℝ) / 1000000000 * (A / 2 ^ 160) ^ 2 + 1 / M * (E / 2 ^ 256) =
      (A ^ 2 * M + 1000000000 * 2 ^ 64 * E) / (1000000000 * M * 2 ^ 64 * 2 ^ 256) := by
    field_simp
  rw [hl, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 ^ 256)]

/-! ### 3. The max form -/

/-- The variance price of the same-path part is below its price in the mean split cost. -/
theorem diag_price : aAccR / (4 * (cMaxR - aAccR * muLoR + shiftR)) ≤ (1055 / 1000 : ℝ) * (2 : ℝ) ^ 72 * (M_PR : ℝ) := by
  have hd : 0 < 4 * (cMaxR - aAccR * muLoR + shiftR) := by linarith [aAccR_mul_muLoR_lt, shiftR_nonneg]
  rw [div_le_iff₀ hd]
  unfold aAccR muLoR cMaxR shiftR cNumM167 cDenM167
  unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
    HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG OccSummary160.MU_LO_W_160 UNIT M_PR
  push_cast; norm_num

/-- Sharp `(1 - 1/m)⁻¹ ^ k ≤ 1 + 10^-9` for `m ≥ M_PR` and `k ≤ 40` (covers `2 * Q_SPLIT - 1 = 39`). -/
private theorem inv_one_sub_pow_le_1e9 {m k : ℕ} (hm : M_PR ≤ m) (hk : k ≤ 40) :
    ((1 - 1 / (m : ℝ))⁻¹) ^ k ≤ (1000000001 : ℝ) / 1000000000 := by
  have hmpr_pos : (0 : ℝ) < (M_PR : ℝ) := by unfold M_PR; positivity
  have h1m_pos : (0 : ℝ) < 1 - 1 / (M_PR : ℝ) := by unfold M_PR; norm_num
  have hle : 1 - 1 / (M_PR : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / (M_PR : ℝ) := one_div_le_one_div_of_le hmpr_pos (by exact_mod_cast hm)
    linarith
  have hinv : (1 - 1 / (m : ℝ))⁻¹ ≤ (1 - 1 / (M_PR : ℝ))⁻¹ := inv_anti₀ h1m_pos hle
  have hinv_ge1 : (1 : ℝ) ≤ (1 - 1 / (M_PR : ℝ))⁻¹ := by
    rw [one_le_inv₀ h1m_pos]; linarith [show (0 : ℝ) ≤ 1 / (M_PR : ℝ) by positivity]
  set ε : ℝ := (1 - 1 / (M_PR : ℝ))⁻¹ - 1
  have hε_le : (40 : ℝ) * ε ≤ (1 : ℝ) / 4000000000 := by
    dsimp only [ε]; unfold M_PR; norm_num
  have hexp_bound : Real.exp ((1 : ℝ) / 4000000000) ≤ (1000000001 : ℝ) / 1000000000 := by
    have hx : |(1 : ℝ) / 4000000000| ≤ 1 := by norm_num
    have hb := Real.exp_bound hx (n := 3) (by norm_num)
    have hb' := (abs_sub_le_iff.mp hb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb'
    norm_num at hb'
    linarith
  calc ((1 - 1 / (m : ℝ))⁻¹) ^ k
      ≤ ((1 - 1 / (M_PR : ℝ))⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    _ ≤ ((1 - 1 / (M_PR : ℝ))⁻¹) ^ 40 := pow_le_pow_right₀ hinv_ge1 hk
    _ = (ε + 1) ^ 40 := by congr 1; dsimp only [ε]; ring
    _ ≤ (Real.exp ε) ^ 40 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε) 40
    _ = Real.exp ((40 : ℝ) * ε) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp ((1 : ℝ) / 4000000000) := Real.exp_le_exp.mpr hε_le
    _ ≤ (1000000001 : ℝ) / 1000000000 := hexp_bound

/-- Coverage of light paths: mean and variance. -/
theorem light_moments {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) (hN_le : Fintype.card Pos ≤ HT_INST) {d : ℝ} (hd : 0 ≤ d)
    (h2 : avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (pairCoverR sampleBgsChoice bgsCovLight) ≤
      (EP2_OFF_256 : ℝ) / (2 : ℝ) ^ 256 + d) :
    expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (covDen posD sampleBgsChoice bgsCovLight) ≤ ENNReal.ofReal muLoR ∧
    expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (fun t => covDen posD sampleBgsChoice bgsCovLight t ^ 2) ≤
      expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
        (covDen posD sampleBgsChoice bgsCovLight) ^ 2 + ENNReal.ofReal (vOffR + d / (M_PR : ℝ)) := by
  have hmean : expectedValue (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
      (covDen posD sampleBgsChoice bgsCovLight) ≤ ENNReal.ofReal muLoR := by
    refine (expectedValue_mono _ fun t => ?_).trans (occ_mean_lo_le posD hpos hN hN_le)
    unfold covDen
    exact expectedValue_mono _ fun x => VarDecomp.ind_mono fun h => h.1
  refine ⟨hmean, ?_⟩
  have hN2 : 2 ≤ Fintype.card Pos := le_trans (by unfold M_PR; decide) hN
  have h := secondMoment_covDen_trunc_le posD sampleBgsChoice bgsCovLight hpos hN2 (by decide) light_len LOAD_R97
  have hm := mean_covDen_eq posD sampleBgsChoice bgsCovLight hpos (by omega) LOAD_R97
  rw [hm] at hmean ⊢
  have hNpos : (0 : ℝ) < (Fintype.card Pos : ℝ) := mpr_pos.trans_le (by exact_mod_cast hN)
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast (show 1 ≤ Fintype.card Pos by omega)
  have ha0 := VarDecomp.avg_nonneg' (by positivity) hp1 LOAD_R97 (cover1R_nonneg sampleBgsChoice (cov := bgsCovLight))
  have hmu := (ENNReal.ofReal_le_ofReal_iff muLoR_nonneg).mp hmean
  refine h.trans ((ENNReal.ofReal_le_ofReal ?_).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_pow ha0 2).le le_rfl)))
  have hk := mul_le_mul_of_nonneg_right (inv_one_sub_pow_le_1e9 hN (by decide : 2 * Q_SPLIT - 1 ≤ 40))
    (sq_nonneg (avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCovLight)))
  have hsq := pow_le_pow_left₀ ha0 hmu 2
  have hinv : (1 : ℝ) / (Fintype.card Pos : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le mpr_pos (by exact_mod_cast hN)
  have hw : (1 / (Fintype.card Pos : ℝ)) * avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97
      (pairCoverR sampleBgsChoice bgsCovLight) ≤ 1 / (M_PR : ℝ) * ((EP2_OFF_256 : ℝ) / (2 : ℝ) ^ 256 + d) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (mul_le_mul_of_nonneg_right hinv (by positivity))
  have hv := v_off_le
  rw [mul_add, one_div_mul_eq_div (M_PR : ℝ) d] at hw
  linarith

/-- **Max form with the heavy-path split**. -/
theorem maxFormHyp_split {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) (hN_le : Fintype.card Pos ≤ HT_INST)
    (hacc : P.accProb ≤ ENNReal.ofReal aAccR) (hT : SplitTables) :
    MaxFormHyp P covPair (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal B_splitR) := by
  obtain ⟨d, hd, h2, hcost⟩ := split_avg hN hN_le hT
  obtain ⟨hL1, hL2⟩ := light_moments posD hpos hN hN_le hd h2
  have hN1 : 1 ≤ Fintype.card Pos := le_trans (by unfold M_PR; decide) hN
  have hNpos : (0 : ℝ) < (Fintype.card Pos : ℝ) := by exact_mod_cast hN1
  have hh0 : 0 ≤ avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCovHeavy) :=
    VarDecomp.avg_nonneg' (by positivity) (by rw [div_le_one hNpos]; exact_mod_cast hN1) LOAD_R97
      (cover1R_nonneg sampleBgsChoice)
  have hheavy := mean_covDen_eq posD sampleBgsChoice bgsCovHeavy hpos hN1 LOAD_R97
  have hd4 : 0 < 4 * (cMaxR - aAccR * muLoR + shiftR) := by linarith [aAccR_mul_muLoR_lt, shiftR_nonneg]
  unfold MaxFormHyp
  rw [load_r97_eq, hdist, sampleList_r97_eq_varDecomp]
  have hmono : ∀ t, max cMax (Ycov P covPair t) ≤
      max (ENNReal.ofReal cMaxR) (ENNReal.ofReal aAccR * covDen posD sampleBgsChoice bgsCoveredList t) := fun t => by
    rw [Ycov_eq_accProb_mul_cov, cov_eq_covDen P posD hdist t]
    exact max_le_max_left _ (mul_le_mul' hacc le_rfl)
  refine (expectedValue_mono _ hmono).trans ?_
  refine (CentredBound.ev_max_le_centred_ofReal
    (VarDecomp.sampleList (digestD posD sampleBgsChoice) LOAD_R97)
    aAccR_nonneg muLoR_nonneg aAccR_mul_muLoR_lt
    (add_nonneg vOffR_nonneg (div_nonneg hd mpr_pos.le)) (add_nonneg hh0 muHiR_nonneg) shiftR_nonneg
    (covDen posD sampleBgsChoice bgsCoveredList)
    (covDen posD sampleBgsChoice bgsCovLight)
    (fun t => covDen posD sampleBgsChoice bgsCovHeavy t + covDen posD sampleBgsChoice bgsCovHi t)
    (fun t => (covDen_le_add posD sampleBgsChoice bgsCoveredList bgsCovLight
      (fun l b => bgsCovHeavy l b ∨ bgsCovHi l b) split_cov t).trans
        (add_le_add le_rfl (covDen_le_add posD sampleBgsChoice _ bgsCovHeavy bgsCovHi (fun _ _ h => h) t)))
    hL1 hL2
    (by
      rw [expectedValue_add, hheavy, ENNReal.ofReal_add hh0 muHiR_nonneg]
      exact add_le_add le_rfl (occ_mean_hi_le posD hpos hN))).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold B_splitR alphaR
  have hprice := mul_le_mul_of_nonneg_right diag_price
    (mul_nonneg aAccR_nonneg (div_nonneg hd mpr_pos.le))
  have hc := mul_le_mul_of_nonneg_left hcost (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1055 / 1000) aAccR_nonneg)
  have e1 : (1055 / 1000 : ℝ) * (2 : ℝ) ^ 72 * (M_PR : ℝ) * (aAccR * (d / (M_PR : ℝ))) =
      (1055 / 1000 : ℝ) * aAccR * ((2 : ℝ) ^ 72 * d) := by
    have := mpr_pos.ne'
    field_simp
  have e2 : (aAccR ^ 2 * (vOffR + d / (M_PR : ℝ)) + shiftR ^ 2) / (4 * (cMaxR - aAccR * muLoR + shiftR)) =
      (aAccR ^ 2 * vOffR + shiftR ^ 2) / (4 * (cMaxR - aAccR * muLoR + shiftR)) +
        aAccR / (4 * (cMaxR - aAccR * muLoR + shiftR)) * (aAccR * (d / (M_PR : ℝ))) := by
    ring
  have hh_le : aAccR * avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCovHeavy) ≤
      (1055 / 1000 : ℝ) * aAccR * avg (1 / (Fintype.card Pos : ℝ)) LOAD_R97 (cover1R sampleBgsChoice bgsCovHeavy) := by
    have hnn := mul_nonneg aAccR_nonneg hh0
    linarith
  rw [e1] at hprice
  rw [mul_add] at hc
  rw [e2, mul_add aAccR _ muHiR]
  linarith

end ShrincsGolfCandidate.M167_2832.SplitMax
