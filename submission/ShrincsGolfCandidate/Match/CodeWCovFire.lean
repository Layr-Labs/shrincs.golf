import ShrincsGolfCandidate.Match.CodeWCovSecond
/-! # Firewall and second moment at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovFire.lean` (`CodeWCovFire.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Fire

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open ShrincsGolfCandidate.KeyW.Cen
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Fire (gap gB gap_tab mN tN tN_nonneg f4b F4 f4_le pb_eq gapL_nil foldl_sum gapL_nonneg gapL gap_nonneg gap_le_one)
export Match2769 (wE wF fireK)

theorem wF_nonneg (k j : Nat) : 0 ≤ wF k j := mul_nonneg (by norm_num) (le_max_of_le_left (by unfold wE; positivity))

theorem wE_le {k y j : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ ((wE y k j : ℚ) : ℝ) := by
  have h := ex_le hk hy hY
  unfold wE
  generalize Real.exp _ = E at *
  generalize Sheet.ex2 k y = x at *
  generalize Sheet.slot k = s at *
  generalize Sheet.LD = n at *
  generalize Sheet.Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; norm_num

theorem loadF {k j V : Nat} (hk : k < 3) (hj : j ≤ 128) (h1 : Sheet.Y 2 ≤ V) (h2 : V ≤ Sheet.Z) :
    (Sheet.LD.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (Sheet.LD - j) ≤ ((wF k j : ℚ) : ℝ) := by
  have p0 := wE_le (j := j) hk (by decide : 0 < 3) (Y_facts 0 (by decide)).1
  have p1 := wE_le (j := j) hk (by decide : 2 < 3) (Y_facts 2 (by decide)).1
  refine (load_gen hk (by decide) hj h1 h2 p0 p1).trans (le_of_eq ?_)
  unfold wF slk
  rw [if_pos rfl, ← Rat.cast_max, ← Rat.cast_mul]

theorem loadF_enn {k j V : Nat} (hk : k < 3) (hj : j ≤ 128) (h1 : Sheet.Y 2 ≤ V) (h2 : V ≤ Sheet.Z) {r o : ℝ≥0∞}
    (hr' : r = ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ∨ r = 0) (hro : r + o = 1) (h0 : 0 < j) :
    (Sheet.LD.choose j : ℝ≥0∞) * r ^ j * o ^ (Sheet.LD - j) ≤ ofQ (wF k j) := by
  rcases hr' with h | h
  · have hp : (Sheet.slot k : ℝ) / V ≤ 1 := by
      have a : ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ≤ ENNReal.ofReal 1 := by rw [← h, ENNReal.ofReal_one, ← hro]; exact le_self_add
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp a
    have h3 : (0 : ℝ) ≤ (Sheet.slot k : ℝ) / V := by positivity
    have ho : o = ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
      have : r + o = r + ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
        rw [hro, h, ← ENNReal.ofReal_add h3 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_right_inj (by rw [h]; exact ENNReal.ofReal_ne_top)).mp this
    rw [h, ho, ← ENNReal.ofReal_pow h3, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (loadF hk hj h1 h2)
  · rw [h, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le

variable {S : Finset HTPos} {P : Prm Salt GoodDigest}

/-- **Mean at one position**, from means `B` per load. -/
theorem ev_loadF (hP : IsKey S P) (hS : Sheet.Y 2 ≤ wgt S) (p : HTPos) (h : List Choice → ℚ) (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    (hz : ∀ l, 128 < l.length → h l = 0) (B : Nat → ℚ) (hB : ∀ i < 128, umean (Fin (i + 1) → Choice) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
    expectedValue (tape P) (fun t => ofQ (h (chs p t))) ≤ ofQ (∑ i ∈ Finset.range 128, wF p.sh (i + 1) * B (i + 1)) := by
  have L := law hP ((Y_facts 2 (by decide)).1.trans_le hS)
  have hb0 : ∀ i < 128, 0 ≤ B (i + 1) := fun i hi => (umean_nonneg fun H => h0 _).trans (hB i hi)
  have hr := L.add_oth p
  refine (L.le_loads p Sheet.LD 128 (fun l => ofQ (h l)) (by rw [hn, qzero]) (fun l hl => by rw [hz l hl, qzero]) (fun j => ofQ (wF p.sh j)) fun i hi =>
    loadF_enn (sh_lt p) (by omega) hS (wgt_le S) (rr_cases S p) hr (Nat.succ_pos i)).trans ?_
  rw [qsum _ _ fun i hi => mul_nonneg (wF_nonneg _ _) (hb0 i (Finset.mem_range.mp hi))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mL_ofQ _ _ h0, ← qmul (wF_nonneg _ _)]
  exact qmono (mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.mp hi)) (wF_nonneg _ _))

theorem nd_le (hP : IsKey S P) (h : 0 < wgt S) (t : List GoodDigest) : nd P t = ∑ p, rr S p * ofQ (gap p.U (lst (chs p t))) := by
  classical
  have e1 : expectedValue P.dist (fun g => ind (covL t g ∧ ¬ covDL t g)) = ∑ p, rr S p * ofQ (gap p.U (lst (chs p t))) := by
    refine ((law hP h).draw fun p c => ind (covered p.U (histAt t p) c ∧ ¬ coveredD p.U (histAt t p) c)).trans (Finset.sum_congr rfl fun p _ => ?_)
    congr 1
    rw [← histAt_eq]
    unfold gap
    rw [← mC_ofQ _ fun c => by split_ifs <;> norm_num]
    congr 1; funext c; unfold ind
    by_cases hc : covered p.U (histAt t p) c ∧ ¬ coveredD p.U (histAt t p) c
    · rw [if_pos hc, if_pos hc, qone]
    · rw [if_neg hc, if_neg hc, qzero]
  rw [← e1]; unfold nd; rw [probEvent_eq_ev_ind]

/-- **`FireFact`** from the mean table. -/
theorem fireFact_of (hm : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200))
    (hf : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)) : FireFact := by
  intro S P hP hw
  have hS : Sheet.Y 2 ≤ wgt S := hw
  have hy : 2 < 3 := by decide
  have hpos := (Y_facts 2 hy).1.trans_le hS
  have own : ∀ k < 3, Sheet.own k = 2 ^ (4 + k) := by decide
  have hM : ∀ k < 3, ∀ q ≤ 104, avgSig q (covDir (2 ^ (4 + k))) ≤ (mN k q : ℚ) / 2 ^ 200 := fun k hk q hq => by
    rw [← own k hk]; unfold mN
    split_ifs with h1 h2 h3
    · exact hm k hk q h1
    · exact (avg_mono _ h2).trans (hf k hk 0 (by decide))
    · exact (avg_mono _ h3).trans (hf k hk 1 (by decide))
    · exact (avg_mono _ (show q ≤ 128 by omega)).trans (hf k hk 2 (by decide))
  have hB0 : ∀ k i, 0 ≤ gB k i := fun k i => by unfold gB; split_ifs; exacts [tN_nonneg _ _, zero_le_one]
  have hK : ∀ k, 0 ≤ fireK k := fun k => by
    unfold fireK; rw [foldl_sum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (wF_nonneg _ _) (hB0 _ _)
  have one : ∀ p : HTPos, expectedValue (tape P) (fun t => ofQ (gapL p.sh (chs p t))) ≤ ofQ (fireK p.sh) := fun p => by
    unfold fireK; rw [foldl_sum]
    refine ev_loadF hP hS p _ (gapL_nonneg _) (gapL_nil _) (fun l hl => by unfold gapL; rw [if_neg (by omega)]) _ fun i hi => ?_
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (gap_tab (q := i + 1) (sh_lt p) (hM _ (sh_lt p)))
    unfold gapL; rw [List.length_ofFn, if_pos (by omega), lst_ofFn, own _ (sh_lt p)]
  have all := ev_all (P := P) hy hS (fun p t => ofQ (gapL p.sh (chs p t))) fireK (fun k _ => hK k) one
  have tail : expectedValue (tape P) (fun t => ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0) ≤ ofQ (Sheet.last 2) := by
    rw [ev_sum]; simp only [ev_mul]
    refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (ev_last hP hy hS p)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, rr_sum hpos, one_mul]
  have h1 : expectedValue (tape P) (nd P) ≤ ofQ ((Sheet.s3 fun k => Sheet.sh 2 k * fireK k) + Sheet.last 2) := by
    have h3 : 0 ≤ Sheet.s3 fun k => Sheet.sh 2 k * fireK k :=
      add_nonneg (add_nonneg (mul_nonneg (sh_nonneg 2 0) (hK 0)) (mul_nonneg (sh_nonneg 2 1) (hK 1))) (mul_nonneg (sh_nonneg 2 2) (hK 2))
    have h4 : 0 ≤ Sheet.last 2 := by unfold Sheet.last; positivity
    rw [qadd h3 h4]
    refine le_trans ?_ (add_le_add all tail)
    rw [← expectedValue_add]
    refine expectedValue_mono _ fun t => ?_
    rw [nd_le hP hpos, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    unfold gapL
    by_cases h : (chs p t).length ≤ 128
    · rw [if_pos h, own_sh]; exact le_self_add
    · rw [if_pos (show 129 ≤ (chs p t).length by omega)]; exact ((qmono (gap_le_one _ _)).trans_eq qone).trans le_add_self
  have ha : 0 ≤ Sheet.acc := by unfold Sheet.acc; positivity
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← qmul ha]
  exact qmono Match2769.fire_num

end ShrincsGolfCandidate.KeyW.Fire

namespace ShrincsGolfCandidate.KeyW.Cross

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open ShrincsGolfCandidate.KeyW.Cen
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Cross (cT cT_nonneg sum_true cross_nil cross_pt ndL_gap cross_mean)
export Match2769 (xB xK xM m2C)

theorem xM_nonneg : 0 ≤ xM := by decide +kernel

theorem crossSum_le (hT : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hw : Sheet.Zw ≤ wgt S) : crossSum S P ≤ ofQ (Match2769.xM) := by
  have hS : Sheet.Y 2 ≤ wgt S := hw
  have hB : ∀ k < 3, ∀ i < 128, 0 ≤ xB k (i + 1) := fun k hk i hi => (umean_nonneg fun H => cross_nonneg k _).trans (cross_mean hT hk (by omega))
  refine qle Match2769.x_num (ev_diag (by decide) hS (fun p t => ofQ (cross p.sh (chs p t))) xK (fun k hk => ?_) fun p => ?_)
  · unfold xK; rw [Fire.foldl_sum]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (Fire.wF_nonneg _ _) (hB k hk i (Finset.mem_range.mp hi))
  · unfold xK; rw [Fire.foldl_sum]
    exact Fire.ev_loadF hP hS p (cross p.sh) (cross_nonneg _) (cross_nil _) (fun l hl => by unfold cross; rw [if_neg (by omega)]) _
      fun i hi => cross_mean hT (sh_lt p) (by omega)

theorem strong_second_cross (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m2C) :=
  qle Match2769.m2C_nums.1 (second_core hT hF hP (y := 1) (by decide) hM (Zw_le.trans hM) xM_nonneg (crossSum_le hT hP (Zw_le.trans hM)))

theorem weak_facts_cross (hT : TableFacts) (hF : FireFact) : WFacts Sheet.Zw (ofQ (3 * Sheet.c)) (ofQ (5 * m2C)) := fun S P hP hM =>
  ⟨weak_value hT hF hP hM, qle Match2769.m2C_nums.2 (second_core hT hF hP (y := 2) (by decide) hM hM xM_nonneg (crossSum_le hT hP hM))⟩

end ShrincsGolfCandidate.KeyW.Cross
