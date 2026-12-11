import ShrincsGolfCandidate.S2795.CenValue

/-!
# `strong_value` (`CenStrong.lean`)
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

/-- Direct coverage at loads `a < load ≤ 128`. -/
noncomputable def covR (a k : Nat) (l : List Choice) : ℚ := if a < l.length ∧ l.length ≤ 128 then covDir (Sheet.own k) (lst l) else 0

theorem covR_nonneg (a k : Nat) (l : List Choice) : 0 ≤ covR a k l := by
  unfold covR; split_ifs; exacts [covDir_nonneg _ _, le_rfl]
theorem covR_le (a k : Nat) (l : List Choice) : covR a k l ≤ covDir (Sheet.own k) (lst l) := by
  unfold covR; split_ifs; exacts [le_rfl, covDir_nonneg _ _]
theorem covR_nil (a k : Nat) : covR a k [] = 0 := by unfold covR; rw [if_neg (by simp)]
theorem covR_far (a k : Nat) (l : List Choice) (h : 128 < l.length) : covR a k l = 0 := by unfold covR; rw [if_neg (by omega)]

/-- Loads above 128, over all positions. -/
noncomputable def top (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ := ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0

theorem s3_nonneg (y : Nat) {X : Nat → ℚ} (h : ∀ k, 0 ≤ X k) : 0 ≤ Sheet.s3 fun k => Sheet.sh y k * X k :=
  add_nonneg (add_nonneg (mul_nonneg (sh_nonneg y 0) (h 0)) (mul_nonneg (sh_nonneg y 1) (h 1))) (mul_nonneg (sh_nonneg y 2) (h 2))
theorem last_nonneg (y : Nat) : 0 ≤ Sheet.last y := by unfold Sheet.last; positivity

theorem ev_top (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) : expectedValue (tape P) (top S) ≤ ofQ (Sheet.last y) := by
  unfold top
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (ev_last hP hy hS p)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, rr_sum ((Y_facts y hy).1.trans_le hS), one_mul]

/-- Loads 29 to 128, over all positions. -/
theorem ev_hi (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k *
      ((((Sheet.sm 36 fun i => wy y k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)) := by
  refine ev_all hy hS _ _ (fun k _ => by positivity) fun p => ?_
  rw [← hi_eq]
  refine ev_loads hP hy hS p _ (covR_nonneg 28 _) (covR_nil _ _) le_rfl (covR_far 28 _) (hiB p.sh) fun i hi => ?_
  unfold hiB
  split_ifs with h
  · refine le_of_eq ((umean_congr fun H => ?_).trans (umean_const _ 0))
    unfold covR; rw [List.length_ofFn, if_neg (by omega)]
  · exact (umean_mono fun H => covR_le _ _ _).trans (mean_le hT (sh_lt p) hi)

theorem fire_div (hF : FireFact) (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S) : expectedValue (tape P) (nd P) ≤ ofQ (Sheet.fire / Sheet.acc) := by
  have ha := value_nums.1
  have h := hF S P hP hS
  have e : ofQ Sheet.fire = ofQ Sheet.acc * ofQ (Sheet.fire / Sheet.acc) := by rw [← qmul ha.le, mul_div_cancel₀ _ ha.ne']
  rw [e] at h
  have h0 : ofQ Sheet.acc ≠ 0 := by unfold ofQ; exact (ENNReal.ofReal_pos.mpr (by exact_mod_cast ha)).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 (qtop _)).mp h

theorem Zw_le : Sheet.Zw ≤ Sheet.Zm := by decide +kernel

/-- **`strong_value`.** -/
theorem strong_value_proof (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    MaxFormHyp P covL LIFETIME EARLY_CAP cE (ofQ (Sheet.Bs + Sheet.fire)) := by
  have hy : 1 < 3 := by decide
  have hS : Sheet.Y 1 ≤ wgt S := hM
  have hW : 0 < wgt S := (Y_facts 1 hy).1.trans_le hS
  have L := law hP hW
  obtain ⟨ha, hc, hac, hs, hD, hf, hg, -⟩ := value_nums
  choose! LT HV h0 hsp hz hm using fun k (hk : k < 3) => class_split hT hk
  have hzero : ∀ k < 3, LT k [] = 0 ∧ HV k [] = 0 := fun k hk => by
    have h1 := hsp k hk [] (by simp)
    rw [show lst [] = ∅ by ext c; simp, covDir_empty] at h1
    have h2 := h0 k hk []
    constructor <;> linarith [h2.1, h2.2]
  have hle : ∀ k < 3, ∀ l, LT k l ≤ covDir (Sheet.own k) (lst l) := fun k hk l => by
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rw [(hz k hk l h).1]; exact covDir_nonneg _ _
    · rw [hsp k hk l h]; linarith [(h0 k hk l).2]
  -- mean of the light part
  have m1 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    rw [← muLo_eq]
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200)) (fun k _ => by positivity) fun p => ?_
    rw [← lo_eq]
    refine ev_loads hP hy hS p _ (fun l => (h0 _ (sh_lt p) l).1) (hzero _ (sh_lt p)).1 (by decide) (fun l hl => (hz _ (sh_lt p) l hl).1)
      (fun i => Sheet.at2 Sheet.Mt p.sh i * (1 / 2 ^ 200)) fun i hi => ?_
    refine (umean_mono fun H => hle _ (sh_lt p) _).trans ((mean_le hT (sh_lt p) (by omega)).trans (le_of_eq ?_))
    unfold mB; rw [if_pos (by omega)]; ring
  -- diagonal of its second moment
  have m2 : ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (LT p.sh (chs p t)) ^ 2) ≤ ofQ varD := by
    refine ev_diag hy hS _ (fun k => (lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)) (fun k _ => by positivity) fun p => ?_
    simp only [qpow (h0 _ (sh_lt p) _).1]
    refine (ev_loads hP hy hS p (fun l => LT p.sh l ^ 2) (fun l => sq_nonneg _) (by rw [(hzero _ (sh_lt p)).1]; norm_num) (K := 28) (by decide)
      (fun l hl => by rw [(hz _ (sh_lt p) l hl).1]; norm_num)
      (fun i => (Sheet.at2 Sheet.Lc p.sh i / 2 ^ 165 + Sheet.at2 Sheet.Pu p.sh i / 2 ^ 320) / (Sheet.own p.sh * 2 ^ 44 : Nat))
      fun i hi => (hm _ (sh_lt p) (i + 1) (by omega)).2).trans (le_of_eq (congrArg ofQ ?_))
    have e1 := lo_eq 1 p.sh Sheet.Lc (1 / 2 ^ 165 / (Sheet.own p.sh * 2 ^ 44 : Nat))
    have e2 := lo_eq 1 p.sh Sheet.Pu (1 / 2 ^ 320 / (Sheet.own p.sh * 2 ^ 44 : Nat))
    have e3 : (lo 1 Sheet.Lc p.sh / 2 ^ 285 + lo 1 Sheet.Pu p.sh / 2 ^ 440 : ℚ) / (Sheet.own p.sh * 2 ^ 44 : Nat) =
        lo 1 Sheet.Lc p.sh / 2 ^ 120 * (1 / 2 ^ 165 / (Sheet.own p.sh * 2 ^ 44 : Nat)) +
        lo 1 Sheet.Pu p.sh / 2 ^ 120 * (1 / 2 ^ 320 / (Sheet.own p.sh * 2 ^ 44 : Nat)) := by ring
    rw [e3, ← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- heavy paths
  have m3 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (HV p.sh (chs p t))) ≤ ofQ heavy := by
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Hc k / 2 ^ 260) (fun k _ => by positivity) fun p => ?_
    have e : (lo 1 Sheet.Hc p.sh / 2 ^ 260 : ℚ) = lo 1 Sheet.Hc p.sh / 2 ^ 120 * (1 / 2 ^ 140) := by ring
    rw [e, ← lo_eq]
    exact ev_loads hP hy hS p _ (fun l => (h0 _ (sh_lt p) l).2) (hzero _ (sh_lt p)).2 (by decide) (fun l hl => (hz _ (sh_lt p) l hl).2)
      (fun i => Sheet.at2 Sheet.Hc p.sh i * (1 / 2 ^ 140)) fun i hi => ((hm _ (sh_lt p) (i + 1) (by omega)).1).trans (le_of_eq (by ring))
  have hmu0 : 0 ≤ Sheet.muLo := by rw [← muLo_eq]; exact s3_nonneg 1 fun k => by positivity
  have hv0 : 0 ≤ varD := s3_nonneg 1 fun k => by positivity
  have hh0 : 0 ≤ heavy := s3_nonneg 1 fun k => by positivity
  have hH : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + expectedValue (tape P) (top S) ≤ ofQ Sheet.muHi ∧ 0 ≤ Sheet.muHi := by
    have e : Sheet.muHi = (Sheet.s3 fun k => Sheet.sh 1 k *
      ((((Sheet.sm 36 fun i => wy 1 k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy 1) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)) + Sheet.last 1 := by
      unfold Sheet.muHi; congr 2; funext k; exact mul_div_assoc _ _ _
    have h1 : 0 ≤ Sheet.s3 fun k => Sheet.sh 1 k *
        ((((Sheet.sm 36 fun i => wy 1 k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy 1) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320) := by
      exact s3_nonneg 1 fun k => by positivity
    rw [e]
    exact ⟨by rw [qadd h1 (last_nonneg 1)]; exact add_le_add (ev_hi hT hP hy hS) (ev_top hP hy hS), add_nonneg h1 (last_nonneg 1)⟩
  -- second moment of the light part
  have m4 : expectedValue (tape P) (fun t => (∑ p, rr S p * ofQ (LT p.sh (chs p t))) ^ 2) ≤
      expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) ^ 2 + ofQ (varD + Sheet.muLo ^ 2 / 10 ^ 6) := by
    refine (L.second gam_one (gam_oth hy hS) Sheet.LD 28 (fun p l => ofQ (LT p.sh l)) fun p l hl => by rw [(hz _ (sh_lt p) l hl).1, qzero]).trans ?_
    have hk : gam ^ (2 * 28) ≤ 1 + ofQ (1 / 10 ^ 6) := by
      unfold gam; rw [qpow (by norm_num), ← qone, ← qadd (by norm_num) (by norm_num)]; exact qmono hg
    refine (add_le_add m2 (mul_le_mul' hk le_rfl)).trans ?_
    rw [add_mul, one_mul, qadd hv0 (by positivity), add_left_comm]
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    rw [show Sheet.muLo ^ 2 / 10 ^ 6 = 1 / 10 ^ 6 * Sheet.muLo ^ 2 by ring, qmul (by norm_num), ← qpow hmu0]
    exact mul_le_mul' le_rfl (pow_le_pow_left' m1 2)
  unfold MaxFormHyp
  change expectedValue (tape P) _ ≤ _
  have hpt : ∀ t, max cE (Ycov P covL t) ≤ max (ENNReal.ofReal (Sheet.c : ℝ)) (ENNReal.ofReal (Sheet.acc : ℝ) * cov P covL t) := fun t =>
    max_le_max le_rfl (Ycov_le hP t)
  refine (expectedValue_mono _ hpt).trans ?_
  have hsplit : ∀ t, cov P covL t ≤ (∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      ((∑ p, rr S p * ofQ (HV p.sh (chs p t))) + ((∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + top S t) + nd P t) := fun t => by
    refine (cov_le hP hW t).trans ?_
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    unfold top
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add, ← own_sh]
    refine mul_le_mul' le_rfl ?_
    generalize chs p t = l
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rcases Nat.lt_or_ge 128 l.length with h' | h'
      · rw [if_pos (show 129 ≤ l.length from h')]
        exact ((qmono (covDir_le_one _ _)).trans_eq qone).trans (le_add_self.trans (le_add_self.trans le_add_self))
      · have : covR 28 p.sh l = covDir (Sheet.own p.sh) (lst l) := if_pos ⟨h, h'⟩
        rw [this]; exact le_self_add.trans (le_add_self.trans le_add_self)
    · rw [hsp _ (sh_lt p) l h, qadd (h0 _ (sh_lt p) l).1 (h0 _ (sh_lt p) l).2]
      exact add_le_add le_rfl le_self_add
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have main := ev_max_le_centred_ofReal (tape P) (cR := (Sheet.c : ℝ)) (aR := (Sheet.acc : ℝ)) (muLoR := (Sheet.muLo : ℝ))
    (vLoR := ((varD + Sheet.muLo ^ 2 / 10 ^ 6 : ℚ) : ℝ)) (muHiR := ((heavy + Sheet.muHi + Sheet.fire / Sheet.acc : ℚ) : ℝ)) (s := (Sheet.shift : ℝ))
    (by exact_mod_cast ha.le) (by exact_mod_cast hmu0) (by exact_mod_cast hac) (by exact_mod_cast (by positivity : 0 ≤ varD + Sheet.muLo ^ 2 / 10 ^ 6))
    (by exact_mod_cast add_nonneg (add_nonneg hh0 hH.2) hfa) (by exact_mod_cast hs) (cov P covL) _ _ hsplit m1 m4 (by
      change _ ≤ ofQ _
      rw [expectedValue_add, expectedValue_add, expectedValue_add, qadd (add_nonneg hh0 hH.2) hfa, qadd hh0 hH.2]
      exact add_le_add (add_le_add m3 hH.1) (fire_div hF hP (Zw_le.trans hM)))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  exact_mod_cast value_le

end ShrincsGolfCandidate.S2795.Cen
