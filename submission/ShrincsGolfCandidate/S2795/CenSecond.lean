import ShrincsGolfCandidate.S2795.CenStrong
import ShrincsGolfCandidate.S2795.CenCount

/-!
# Second moment of the coverage, and the weak tier (`CenSecond.lean`)

`cross` is what coverage that is not direct adds to the second moment at one position. The firewall fact alone gives `m2F`, at most `m2N`; the smaller number
`m2S` of `Security.lean` needs `CrossFact`.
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

/-! ### Coverage that is not direct, at one position -/

open Classical in
/-- Share of the targets that are covered, but not directly. -/
noncomputable def ndL (U : Nat) (l : List Choice) : ℚ := umean Choice fun t => if covered U (lst l) t ∧ ¬ coveredD U (lst l) t then 1 else 0

theorem ndL_nonneg (U : Nat) (l : List Choice) : 0 ≤ ndL U l := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem ndL_nil (U : Nat) : ndL U [] = 0 := by
  unfold ndL
  refine (umean_congr fun t => if_neg fun h => ?_).trans (umean_const _ 0)
  have e : lst [] = ∅ := by ext c; simp
  rw [e] at h; exact not_covered_empty h.1
theorem sum_le_one (U : Nat) (l : List Choice) : covDir U (lst l) + ndL U l ≤ 1 := by
  unfold covDir ndL; rw [← umean_add]
  refine (umean_mono (g := fun _ => 1) fun t => ?_).trans (umean_const _ 1).le
  by_cases h1 : covered U (lst l) t <;> by_cases h2 : coveredD U (lst l) t <;> simp [h1, h2]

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

/-- True coverage at loads up to 128. -/
noncomputable def covT (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l else 0
/-- What coverage that is not direct adds to the square. -/
noncomputable def cross (k : Nat) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then ndL (Sheet.own k) l * (2 * covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l) else 0

theorem covT_nonneg (k : Nat) (l : List Choice) : 0 ≤ covT k l := by
  unfold covT; split_ifs; exacts [add_nonneg (covDir_nonneg _ _) (ndL_nonneg _ _), le_rfl]
theorem cross_nonneg (k : Nat) (l : List Choice) : 0 ≤ cross k l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs; exacts [mul_nonneg h2 (add_nonneg (mul_nonneg (by norm_num) h1) h2), le_rfl]

theorem fr_nums : (∀ j ≤ 128, Sheet.fr j ≤ 2 ^ 39) ∧ (∀ j ≤ 80, Sheet.fr j ≤ Sheet.fr 80) ∧ (∀ j ≤ 96, Sheet.fr j ≤ Sheet.fr 96) ∧
    ∀ j ≤ 128, Sheet.fr j ≤ Sheet.fr 128 := by decide +kernel

theorem covDir_fr {k : Nat} (hk : k < 3) (l : List Choice) : covDir (Sheet.own k) (lst l) ≤ Sheet.fr l.length / 2 ^ 45 := by
  have h : covDir (Sheet.own k) (lst l) ≤ (l.length * (l.length + 8 * (l.length / 8)) ^ 4 : Nat) / 2 ^ 45 :=
    covDir_le _ (Sheet.own k / 2) ((by decide : ∀ k < 3, 2 * (Sheet.own k / 2) = Sheet.own k) k hk) l
  unfold Sheet.fr
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ((covDir_le_one _ _).trans (le_of_eq ?_)) h
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- Direct part of the square. -/
noncomputable def sqD (k : Nat) (l : List Choice) : ℚ := covR 0 k l * (Sheet.fr l.length / 2 ^ 45)

theorem sqD_nonneg (k : Nat) (l : List Choice) : 0 ≤ sqD k l := mul_nonneg (covR_nonneg 0 k l) (by positivity)

theorem covR_zero (k : Nat) (l : List Choice) (h : l.length ≤ 128) : covR 0 k l = covDir (Sheet.own k) (lst l) := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.length_eq_zero_iff.mp h0, covR_nil, show lst [] = ∅ by ext c; simp, covDir_empty]
  · exact if_pos ⟨h0, h⟩

theorem covT_sq {k : Nat} (hk : k < 3) (l : List Choice) : covT k l ^ 2 ≤ sqD k l + cross k l := by
  unfold covT cross sqD
  split_ifs with h
  · rw [covR_zero k l h]
    have h1 := mul_le_mul_of_nonneg_left (covDir_fr hk l) (covDir_nonneg (Sheet.own k) (lst l))
    nlinarith
  · have := covR_nonneg 0 k l; positivity

theorem cross_le {k : Nat} (hk : k < 3) (l : List Choice) : cross k l ≤ 65 / 64 * ndL (Sheet.own k) l := by
  have h1 := covDir_nonneg (Sheet.own k) (lst l)
  have h2 := ndL_nonneg (Sheet.own k) l
  unfold cross; split_ifs with h
  · have h3 : covDir (Sheet.own k) (lst l) ≤ 1 / 64 := by
      refine (covDir_fr hk l).trans ?_
      have : (Sheet.fr l.length : ℚ) ≤ 2 ^ 39 := by exact_mod_cast fr_nums.1 _ h
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [sum_le_one (Sheet.own k) l]) h2
  · exact mul_nonneg (by norm_num) h2

/-! ### Sums of the sheet -/

/-- Mean direct coverage, and its second moment at one position. -/
def mt (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * 1) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)
def dg (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * Sheet.fr (i + 1)) + Sheet.far (wy y) Sheet.fr k : Nat) : ℚ) / 2 ^ 365))

/-- Load of the table entry that is used for load `i`. -/
def ld (i : Nat) : Nat := if i ≤ 64 then i else if i ≤ 80 then 80 else if i ≤ 96 then 96 else 128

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

/-! ### Moments -/

theorem ev_mt (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 0 p.sh (chs p t))) ≤ ofQ (mt y) := by
  refine ev_all hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := (all_eq y p.sh (fun _ => 1) 1).trans (mul_one _)
  rw [← e]
  refine ev_loads hP hy hS p _ (covR_nonneg 0 _) (covR_nil _ _) le_rfl (covR_far 0 _) (fun i => mB p.sh i * ((1 : Nat) * 1)) fun i hi => ?_
  rw [Nat.cast_one, mul_one, mul_one]
  exact (umean_mono fun H => covR_le _ _ _).trans (mean_le hT (sh_lt p) hi)

theorem ev_dg (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (sqD p.sh (chs p t))) ≤ ofQ (dg y) := by
  refine ev_diag hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := all_eq y p.sh Sheet.fr (1 / 2 ^ 45)
  have e2 : ∀ A : ℚ, A / 2 ^ 365 = A / 2 ^ 320 * (1 / 2 ^ 45) := fun A => by ring
  rw [e2, ← e]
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

/-- The firewall fact bounds `crossSum` by the weight of one position. -/
theorem cross_fire (hF : FireFact) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hw : Sheet.Zw ≤ wgt S) :
    crossSum S P ≤ ofQ (65 / 64 * (36 / Sheet.Y y) * (Sheet.fire / Sheet.acc)) := by
  have hW := (Y_facts y hy).1.trans_le hS
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have hr : ∀ p, rr S p ≤ ofQ (36 / Sheet.Y y) := fun p => by
    have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
    exact (rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (by exact_mod_cast h36) hY.le))
  have e : expectedValue (tape P) (nd P) = ∑ p, rr S p * expectedValue (tape P) (fun t => ofQ (ndL p.U (chs p t))) := by
    rw [show nd P = fun t => ∑ p, rr S p * ofQ (ndL p.U (chs p t)) from funext (nd_eq hP hW), ev_sum]; simp only [ev_mul]
  have h := fire_div hF hP hw
  rw [e] at h
  rw [qmul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl h)
  unfold crossSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t))) ≤ ofQ (65 / 64) * expectedValue (tape P) (fun t => ofQ (ndL p.U (chs p t))) := by
    rw [← ev_mul]
    refine expectedValue_mono _ fun t => ?_
    rw [← qmul (by norm_num), ← own_sh]; exact qmono (cross_le (sh_lt p) _)
  calc _ ≤ ofQ (36 / Sheet.Y y) * rr S p * (ofQ (65 / 64) * expectedValue (tape P) (fun t => ofQ (ndL p.U (chs p t)))) := by
        rw [sq]; exact mul_le_mul' (mul_le_mul' (hr p) le_rfl) h1
    _ = _ := by rw [qmul (by norm_num)]; ring

def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1 / 10 ^ 6) * (mt y + Sheet.fire / Sheet.acc) ^ 2 + 2 * Sheet.last y + (dg y + x)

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

/-! ### What follows -/

/-- Second moment from the firewall fact alone. -/
def m2F (y : Nat) : ℚ := m2X y (65 / 64 * (36 / Sheet.Y y) * (Sheet.fire / Sheet.acc))

theorem second_fire (hT : TableFacts) (hF : FireFact) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hw : Sheet.Zw ≤ wgt S) :
    Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ (m2F y)) := by
  obtain ⟨ha, -, -, -, -, hf, -⟩ := value_nums
  exact second_core hT hF hP hy hS hw (mul_nonneg (by positivity) (div_nonneg hf ha.le)) (cross_fire hF hP hy hS hw)

/-- Missing for `strong_second` and `weak_facts` as they stand in `Security.lean`. -/
def CrossFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S → crossSum S P ≤ ofQ (1 / 2 ^ 168)

theorem second_nums : m2X 1 (1 / 2 ^ 168) ≤ m2S ∧ m2X 2 (1 / 2 ^ 168) ≤ 5 * m2S ∧ 
    Sheet.c + Sheet.acc * (mt 2 + Sheet.last 2 + Sheet.fire / Sheet.acc) ≤ 3 * Sheet.c := by decide +kernel

theorem qle {a b : ℚ} (h : a ≤ b) {x : ℝ≥0∞} (hx : x ≤ ofQ a) : x ≤ ofQ b := hx.trans (qmono h)

/-- **`strong_second`** with the additional fact. -/
theorem strong_second_of (hC : CrossFact) (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P)
    (hM : Sheet.Zm ≤ wgt S) : Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m2S) :=
  qle second_nums.1 (second_core hT hF hP (y := 1) (by decide) hM (Zw_le.trans hM) (by positivity) (hC S P hP (Zw_le.trans hM)))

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
  refine qle second_nums.2.2 ?_
  have hs := add_nonneg hmt (last_nonneg 2)
  rw [qadd hc (mul_nonneg ha.le (add_nonneg hs hfa)), qmul ha.le, qadd hs hfa, qadd hmt (last_nonneg 2)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (add_le_add (ev_mt hT hP hy hS) (ev_top hP hy hS)) (fire_div hF hP hM)))

/-- **`weak_facts`** with the additional fact. -/
theorem weak_facts_of (hC : CrossFact) (hT : TableFacts) (hF : FireFact) : WFacts Sheet.Zw (ofQ (3 * Sheet.c)) (ofQ (5 * m2S)) := fun S P hP hM =>
  ⟨weak_value hT hF hP hM, qle second_nums.2.1 (second_core hT hF hP (y := 2) (by decide) hM hM (by positivity) (hC S P hP hM))⟩

/-! Without the additional fact: the same two theorems for the larger number `m2N` in place of `m2S`. -/

def m2N : ℚ := 3 / 2 ^ 161

theorem m2N_nums : m2F 1 ≤ m2N ∧ m2F 2 ≤ 5 * m2N := by decide +kernel

theorem strong_second_fire (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    Cov2Hyp P covL LIFETIME EARLY_CAP (ofQ m2N) := qle m2N_nums.1 (second_fire hT hF hP (y := 1) (by decide) hM (Zw_le.trans hM))

theorem weak_facts_fire (hT : TableFacts) (hF : FireFact) : WFacts Sheet.Zw (ofQ (3 * Sheet.c)) (ofQ (5 * m2N)) := fun S P hP hM =>
  ⟨weak_value hT hF hP hM, qle m2N_nums.2 (second_fire hT hF hP (y := 2) (by decide) hM hM)⟩

/-- The closing sum (last part of `numbers` in `Closing.lean`) with `m2N` for `m2S` and the constant `2^-40` in place of `2^-44`: at most 0.9911. -/
theorem closing_fire : ∀ r ∈ ([Sheet.Bs + Sheet.fire + Sheet.half + 2 / 2 ^ 136 + (2 ^ 40 * m2N + 1 / 2 ^ 367) / ((KEYGEN_COMPS / 6 : Nat) : ℚ),
      Sheet.Bs + Sheet.fire + Sheet.half + (1 + 2 ^ 31) / 2 ^ 197 + (2 ^ 101 * m2N + 1 / 2 ^ 367) / 2 ^ 96] : List ℚ),
    (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / ((KEYGEN_COMPS / 6 : Nat) : ℚ)) + 1 / 2 ^ 145 / ((KEYGEN_COMPS / 6 : Nat) : ℚ) ≤
      9911 / 10000 * (1 / 2 ^ 127) := by
  decide +kernel

end ShrincsGolfCandidate.S2795.Cen
