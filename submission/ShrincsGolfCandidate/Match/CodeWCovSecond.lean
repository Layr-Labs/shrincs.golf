import ShrincsGolfCandidate.Match.CodeWCovValue
/-! # Second moment at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovSecond.lean` (`CodeWCovSecond.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

theorem nd_eq (hP : IsKey S P) (h : 0 < wgt S) (t : List GoodDigest) : nd P t = ∑ p, rr S p * ofQ (ndL p.U (chs p t)) := by
  classical
  unfold nd
  rw [probEvent_eq_ev_ind]
  refine ((law hP h).draw fun p c => ind (covered p.U (histAt t p) c ∧ ¬ coveredD p.U (histAt t p) c)).trans (Finset.sum_congr rfl fun p _ => ?_)
  congr 1
  unfold ndL
  rw [← histAt_eq, ← mC_ofQ _ fun c => by split_ifs <;> norm_num]
  congr 1; funext c; unfold ind
  by_cases hc : covered p.U (histAt t p) c ∧ ¬ coveredD p.U (histAt t p) c
  · rw [if_pos hc, if_pos hc, qone]
  · rw [if_neg hc, if_neg hc, qzero]

theorem all_eq (y k : Nat) (g : Nat → Nat) (c : ℚ) : (∑ i ∈ Finset.range 128, (wy y k (i + 1) : ℚ) / 2 ^ 120 * (mB k (i + 1) * (g (ld (i + 1)) * c)) : ℚ) =
    (((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * g (i + 1)) + Sheet.far (wy y) g k : Nat) : ℚ) / 2 ^ 320 * c := by
  have e := far_eq (wy y) k g 0 (by decide) (fun i => (wy y k i : ℚ) / 2 ^ 120 * (mB k i * g (ld i)) * 2 ^ 320)
    (fun i _ h => by simp only [mB, ld]; rw [if_pos (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring)
  rw [Finset.sum_range_zero, zero_add, ← Finset.sum_mul] at e
  have e' := (eq_div_iff (by positivity : (2 : ℚ) ^ 320 ≠ 0)).mpr e
  refine Eq.trans ?_ (congrArg (· * c) e')
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ev_mt (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 0 p.sh (chs p t))) ≤ ofQ (mt y) := by
  refine ev_all hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := (all_eq y p.sh (fun _ => 1) 1).trans (mul_one _)
  rw [Sheet.tab_eq.1, Sheet.tab_eq.2.2.1, ← e]
  refine ev_loads hP hy hS p _ (covR_nonneg 0 _) (covR_nil _ _) le_rfl (covR_far 0 _) (fun i => mB p.sh i * ((1 : Nat) * 1)) fun i hi => ?_
  rw [Nat.cast_one, mul_one, mul_one]
  exact (umean_mono fun H => covR_le _ _ _).trans (mean_le hT (sh_lt p) hi)

theorem ev_dg (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (sqD p.sh (chs p t))) ≤ ofQ (dg y) := by
  refine ev_diag hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := all_eq y p.sh Sheet.fr (1 / 2 ^ 45)
  have e2 : ∀ A : ℚ, A / 2 ^ 365 = A / 2 ^ 320 * (1 / 2 ^ 45) := fun A => by ring
  rw [Sheet.tab_eq.1, Sheet.tab_eq.2.2.1, e2, ← e]
  refine ev_loads hP hy hS p (sqD p.sh) (sqD_nonneg _) (by unfold sqD; rw [covR_nil, zero_mul]) le_rfl
    (fun l hl => by unfold sqD; rw [covR_far 0 _ l hl, zero_mul]) (fun i => mB p.sh i * (Sheet.fr (ld i) * (1 / 2 ^ 45))) fun i hi => ?_
  have hf : Sheet.fr (i + 1) ≤ Sheet.fr (ld (i + 1)) := by
    unfold ld; split_ifs with h1 h2 h3
    exacts [le_rfl, fr_nums.2.1 _ h2, fr_nums.2.2.1 _ h3, fr_nums.2.2.2 _ hi]
  have hm := (umean_mono fun H : Fin (i + 1) → Choice => covR_le 0 p.sh (List.ofFn H)).trans (mean_le hT (sh_lt p) hi)
  unfold sqD
  simp only [List.length_ofFn]
  rw [umean_mul_right, div_eq_mul_one_div]
  exact mul_le_mul hm (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)) (by positivity) (mB_nonneg _ _)

/-- What coverage that is not direct adds to the second moment, over all positions. -/
noncomputable def crossSum (S : Finset HTPos) (P : Prm Salt GoodDigest) : ℝ≥0∞ := ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t)))

/-- **Second moment**, given a bound `x` for the part that is not direct. -/
theorem second_core (hT : TableFacts) (hF : FireFact) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hw : Sheet.Zw ≤ wgt S) {x : ℚ}
    (hx0 : 0 ≤ x) (hx : crossSum S P ≤ ofQ x) : Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ (m2X y x)) := by
  have hW := (Y_facts y hy).1.trans_le hS
  have L := law hP hW
  obtain ⟨ha, -, -, -, -, hf, -, hg, -⟩ := value_nums
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have hmt : 0 ≤ mt y := s3_nonneg y fun k => by positivity
  have hdg : 0 ≤ dg y := s3_nonneg y fun k => by positivity
  set A : List GoodDigest → ℝ≥0∞ := fun t => ∑ p, rr S p * ofQ (covT p.sh (chs p t)) with hA
  -- mean
  have m1 : expectedValue (tape P) A ≤ ofQ (mt y + Sheet.fire / Sheet.acc) := by
    rw [qadd hmt hfa]
    refine le_trans ?_ (add_le_add (ev_mt hT hP hy hS) (fire_div hF hP hw))
    rw [← expectedValue_add]
    refine expectedValue_mono _ fun t => ?_
    rw [nd_eq hP hW, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← qadd (covR_nonneg _ _ _) (ndL_nonneg _ _), ← own_sh]
    refine mul_le_mul' le_rfl (qmono ?_)
    unfold covT; split_ifs with h
    · rw [covR_zero _ _ h]
    · exact add_nonneg (covR_nonneg _ _ _) (ndL_nonneg _ _)
  -- second moment at loads up to 128
  have m2 : expectedValue (tape P) (fun t => A t ^ 2) ≤ ofQ (dg y + x) + ofQ ((1 + 1 / 10 ^ 6) * (mt y + Sheet.fire / Sheet.acc) ^ 2) := by
    refine (L.second gam_one (gam_oth hy hS) Sheet.LD 128 (fun p l => ofQ (covT p.sh l)) fun p l hl => by
      unfold covT; rw [if_neg (not_le.mpr hl), qzero]).trans (add_le_add ?_ ?_)
    · rw [qadd hdg hx0]
      refine le_trans ?_ (add_le_add (ev_dg hT hP hy hS) hx)
      unfold crossSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_add, ← expectedValue_add]
      refine mul_le_mul' le_rfl (expectedValue_mono _ fun t => ?_)
      rw [qpow (covT_nonneg _ _), ← qadd (sqD_nonneg _ _) (cross_nonneg _ _)]
      exact qmono (covT_sq (sh_lt p) _)
    · rw [qmul (by norm_num), ← qpow (add_nonneg hmt hfa)]
      refine mul_le_mul' ?_ (pow_le_pow_left' m1 2)
      unfold gam; rw [qpow (by norm_num)]; exact qmono hg
  -- loads above 128
  have hpt : ∀ t, cov P covL t ^ 2 ≤ A t ^ 2 + (top S t + top S t) := fun t => by
    have h1 : cov P covL t ≤ A t + top S t := by
      refine (cov_le hP hW t).trans ?_
      rw [nd_eq hP hW, hA]
      unfold top
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_add, ← mul_add, ← own_sh, ← qadd (covDir_nonneg _ _) (ndL_nonneg _ _)]
      refine mul_le_mul' le_rfl ?_
      generalize chs p t = l
      unfold covT
      rcases Nat.lt_or_ge 128 l.length with h | h
      · rw [if_neg (not_le.mpr h), if_pos (show 129 ≤ l.length from h), qzero, zero_add, ← qone]
        exact qmono (sum_le_one _ _)
      · rw [if_pos h]; exact le_self_add
    have h2 : cov P covL t ≤ 1 := by
      unfold cov; exact (expectedValue_mono _ fun g => ind_le_one _).trans_eq (ev_const _ 1)
    have h3 : A t ≤ 1 := by
      rw [← rr_sum hW]
      refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right zero_le ?_
      rw [← qone]; refine qmono ?_
      unfold covT; split_ifs; exacts [sum_le_one _ _, zero_le_one]
    calc cov P covL t ^ 2 = cov P covL t * cov P covL t := sq _
      _ ≤ (A t + top S t) * cov P covL t := mul_le_mul' h1 le_rfl
      _ = A t * cov P covL t + top S t * cov P covL t := add_mul _ _ _
      _ ≤ A t * (A t + top S t) + top S t * 1 := add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)
      _ = A t ^ 2 + (A t * top S t + top S t) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_of_le_one_left zero_le h3) le_rfl)
  have m3 := ev_top hP hy hS
  have hl := last_nonneg y
  unfold Cov2Hyp
  change expectedValue (tape P) _ ≤ _
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add]
  refine (add_le_add m2 (add_le_add m3 m3)).trans (le_of_eq ?_)
  have hsq : 0 ≤ (1 + 1 / 10 ^ 6 : ℚ) * (mt y + Sheet.fire / Sheet.acc) ^ 2 := by positivity
  rw [← qadd hl hl, ← qadd (add_nonneg hdg hx0) hsq, ← qadd (add_nonneg (add_nonneg hdg hx0) hsq) (add_nonneg hl hl)]
  congr 1; unfold m2X; ring

/-- **Value in the weak tier.** -/
theorem weak_value (hT : TableFacts) (hF : FireFact) (hP : IsKey S P) (hM : Sheet.Zw ≤ wgt S) : MaxFormHyp P covL LIFETIME EARLY_CAP cE (ofQ (3 * Sheet.c)) := by
  have hy : 2 < 3 := by decide
  have hS : Sheet.Y 2 ≤ wgt S := hM
  have hW := (Y_facts 2 hy).1.trans_le hS
  obtain ⟨ha, hc, -, -, -, hf, -⟩ := value_nums
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have hmt : 0 ≤ mt 2 := s3_nonneg 2 fun k => by positivity
  unfold MaxFormHyp
  change expectedValue (tape P) _ ≤ _
  have hpt : ∀ t, max cE (Ycov P covL t) ≤ cE + ofQ Sheet.acc * ((∑ p, rr S p * ofQ (covR 0 p.sh (chs p t))) + top S t + nd P t) := fun t => by
    refine max_le le_self_add ((Ycov_le hP t).trans (le_trans (mul_le_mul' le_rfl ((cov_le hP hW t).trans (add_le_add ?_ le_rfl))) le_add_self))
    unfold top
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← own_sh]
    refine mul_le_mul' le_rfl ?_
    generalize chs p t = l
    rcases Nat.lt_or_ge 128 l.length with h | h
    · rw [if_pos (show 129 ≤ l.length from h)]; exact ((qmono (covDir_le_one _ _)).trans_eq qone).trans le_add_self
    · rw [covR_zero _ _ h]; exact le_self_add
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_mul, expectedValue_add, expectedValue_add]
  refine qle Match2769.weak_num ?_
  have hs := add_nonneg hmt (last_nonneg 2)
  rw [qadd hc (mul_nonneg ha.le (add_nonneg hs hfa)), qmul ha.le, qadd hs hfa, qadd hmt (last_nonneg 2)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (add_le_add (ev_mt hT hP hy hS) (ev_top hP hy hS)) (fire_div hF hP hM)))

end ShrincsGolfCandidate.KeyW.Cen
