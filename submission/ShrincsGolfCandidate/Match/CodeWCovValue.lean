import ShrincsGolfCandidate.Match.CodeWCovGame
/-! # Value of the digest game at the numbers of `NumSec.lean`, strong tier, weighted middle code. Copy of `CovValue.lean` (`CodeWCovValue.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

/-- Table sum over loads 1 to 28. -/
def lo (y : Nat) (T : List (List Nat)) (k : Nat) : Nat := Sheet.sm 28 fun i => wy y k (i + 1) * Sheet.at2 T k (i + 1)

theorem lo_eq (y k : Nat) (T : List (List Nat)) (c : ℚ) :
    ∑ i ∈ Finset.range 28, (wy y k (i + 1) : ℚ) / 2 ^ 120 * (Sheet.at2 T k (i + 1) * c) = lo y T k / 2 ^ 120 * c := by
  unfold lo; rw [sm_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]; ring

/-- Sum over loads 1 to 64 and the three far ranges; `g` is a weight at the table load. -/
theorem far_eq (p : Nat → Nat → Nat) (k : Nat) (g : Nat → Nat) (u : Nat) (hu : u ≤ 64) (F : Nat → ℚ)
    (h1 : ∀ i, u ≤ i → i < 64 → F (i + 1) = (p k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * g (i + 1) : Nat))
    (h2 : ∀ i < 16, F (65 + i) = (p k (65 + i) * Sheet.at2 Sheet.Mf k 0 * g 80 : Nat))
    (h3 : ∀ i < 16, F (81 + i) = (p k (81 + i) * Sheet.at2 Sheet.Mf k 1 * g 96 : Nat))
    (h4 : ∀ i < 32, F (97 + i) = (p k (97 + i) * Sheet.at2 Sheet.Mf k 2 * g 128 : Nat)) :
    ∑ i ∈ Finset.range 128, F (i + 1) = ∑ i ∈ Finset.range u, F (i + 1) +
      ((Sheet.sm (64 - u) fun i => p k (i + (u + 1)) * Sheet.at2 Sheet.Mt k (i + (u + 1)) * g (i + (u + 1))) + Sheet.far p g k : Nat) := by
  have e : (128 : Nat) = u + (64 - u) + 16 + 16 + 32 := by omega
  rw [e, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  unfold Sheet.far
  obtain ⟨t1, -, -, t2, -⟩ := Sheet.tab_eq
  rw [t1, t2, sm_eq, sm_eq, sm_eq, sm_eq]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have r1 : ∀ i ∈ Finset.range (64 - u), F (u + i + 1) = (p k (i + (u + 1)) : ℚ) * Sheet.at2 Sheet.Mt k (i + (u + 1)) * g (i + (u + 1)) := fun i hi => by
    have := Finset.mem_range.mp hi
    rw [h1 (u + i) (by omega) (by omega), show i + (u + 1) = u + i + 1 by omega]; push_cast; rfl
  have r2 : ∀ i ∈ Finset.range 16, F (u + (64 - u) + i + 1) = (p k (65 + i) : ℚ) * Sheet.at2 Sheet.Mf k 0 * g 80 := fun i hi => by
    rw [show u + (64 - u) + i + 1 = 65 + i by omega, h2 i (Finset.mem_range.mp hi)]; push_cast; rfl
  have r3 : ∀ i ∈ Finset.range 16, F (u + (64 - u) + 16 + i + 1) = (p k (81 + i) : ℚ) * Sheet.at2 Sheet.Mf k 1 * g 96 := fun i hi => by
    rw [show u + (64 - u) + 16 + i + 1 = 81 + i by omega, h3 i (Finset.mem_range.mp hi)]; push_cast; rfl
  have r4 : ∀ i ∈ Finset.range 32, F (u + (64 - u) + 16 + 16 + i + 1) = (p k (97 + i) : ℚ) * Sheet.at2 Sheet.Mf k 2 * g 128 := fun i hi => by
    rw [show u + (64 - u) + 16 + 16 + i + 1 = 97 + i by omega, h4 i (Finset.mem_range.mp hi)]; push_cast; rfl
  rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl r3, Finset.sum_congr rfl r4]
  ring

theorem hi_eq (y k : Nat) : (∑ i ∈ Finset.range 128, (wy y k (i + 1) : ℚ) / 2 ^ 120 * hiB k (i + 1) : ℚ) =
    (((Sheet.sm 36 fun i => wy y k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320 := by
  have e := far_eq (wy y) k (fun _ => 1) 28 (by decide) (fun i => (wy y k i : ℚ) / 2 ^ 120 * hiB k i * 2 ^ 320)
    (fun i h1 h2 => by simp only [hiB, mB]; rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring)
  have z : ∑ i ∈ Finset.range 28, (wy y k (i + 1) : ℚ) / 2 ^ 120 * hiB k (i + 1) * 2 ^ 320 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi
      unfold hiB; rw [if_pos (by omega), mul_zero, zero_mul]
  rw [z, zero_add, ← Finset.sum_mul] at e
  rw [eq_div_iff (by positivity), e]
  simp only [mul_one]

theorem value_nums : 0 < Sheet.acc ∧ 0 ≤ Sheet.c ∧ Sheet.acc * Sheet.muLo < Sheet.c ∧ 0 ≤ Sheet.shift ∧ 0 < Sheet.D ∧ 0 ≤ Sheet.fire ∧
    (1 + 1 / 10 ^ 9 : ℚ) ^ (2 * 28) ≤ 1 + 1 / 10 ^ 6 ∧ (1 + 1 / 10 ^ 9 : ℚ) ^ (2 * 128) ≤ 1 + 1 / 10 ^ 6 ∧
    ∀ y < 3, (1 + 1 / 10 ^ 9 : ℚ) * (36 / Sheet.Y y) ≤ 1 / 10 ^ 9 := by decide +kernel

theorem gam_oth {S : Finset HTPos} {y : Nat} (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) : 1 ≤ gam * oth (rr S) p := by
  have h1 : rr S p + oth (rr S) p = 1 := by
    rw [← rr_sum ((Y_facts y hy).1.trans_le hS)]; exact Finset.add_sum_erase _ _ (Finset.mem_univ p)
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have h2 : gam * rr S p ≤ ofQ (1 / 10 ^ 9) := by
    refine (mul_le_mul' le_rfl ((rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (c := (Sheet.Y y : ℚ)) (b := 36) (by exact_mod_cast h36) hY.le)))).trans ?_
    unfold gam; rw [← qmul (by norm_num)]
    exact qmono (value_nums.2.2.2.2.2.2.2.2 y hy)
  have h3 : ofQ (1 / 10 ^ 9) + 1 ≤ ofQ (1 / 10 ^ 9) + gam * oth (rr S) p := by
    calc ofQ (1 / 10 ^ 9) + 1 = gam := by unfold gam; rw [qadd (by norm_num) (by norm_num), qone, add_comm]
      _ = gam * rr S p + gam * oth (rr S) p := by rw [← mul_add, h1, mul_one]
      _ ≤ _ := add_le_add h2 le_rfl
  exact (ENNReal.add_le_add_iff_left (qtop _)).mp h3

def muLo' : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200))
def varD : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 *
  ((lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)))
def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)

theorem muLo_eq : muLo' = Sheet.muLo := by
  unfold muLo' Sheet.muLo
  congr 1; funext k
  change _ = Sheet.sh 1 k * (lo 1 Sheet.Mt k : ℚ) / 2 ^ 320
  ring

theorem heavy_eq : heavy = Match2769.heavyM := by
  unfold heavy Match2769.heavyM
  congr 1; funext k
  change _ = Sheet.sh 1 k * (lo 1 Sheet.Hc k : ℚ) / 2 ^ 260
  ring

theorem value_le : Sheet.c + (Sheet.acc ^ 2 * (varD + Sheet.muLo ^ 2 / 10 ^ 6) + Sheet.shift ^ 2) / (4 * (Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift)) +
    Sheet.acc * heavy + Sheet.acc * (Sheet.muHi + Sheet.fire / Sheet.acc) ≤ Sheet.Bs + Sheet.fire := by
  obtain ⟨ha, -, -, -, hD, -⟩ := value_nums
  have e1 : Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift = Sheet.D := by unfold Sheet.shift; rw [heavy_eq]; ring
  have e2 : Sheet.off = Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat)) * lo 1 Sheet.Pu k / 2 ^ 440 := by
    unfold Sheet.off
    congr 1; funext k
    change Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1) * (lo 1 Sheet.Pu k : ℚ) / 2 ^ 440 / (Sheet.own k * 2 ^ 44) = _
    push_cast; ring
  have e3 : Sheet.path = Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k * 2 ^ 33 + Sheet.kap k * lo 1 Sheet.Lc k) / 2 ^ 293 := by
    unfold Sheet.path
    congr 1; funext k
    congr 2
    obtain ⟨t1, -, -, -, -, t4, t5⟩ := Sheet.tab_eq
    unfold lo; rw [t1, t4, t5, sm_eq, sm_eq, sm_eq]; push_cast
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((wy 1 k (i + 1) : Nat) : ℚ) * _ = _
    ring
  have hp : ∀ k < 3, _ := fun k hk => pay Sheet.acc Sheet.D (Sheet.sh 1 k) (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat)) (Sheet.kap k)
    (lo 1 Sheet.Lc k) (lo 1 Sheet.Hc k) (lo 1 Sheet.Pu k) ha.le hD (sh_nonneg 1 k) (Nat.cast_nonneg _) (by
      refine le_trans (le_of_eq ?_) (Sheet.price k hk)
      change _ = Sheet.acc * (Sheet.slot k / Sheet.Y 1) / (Sheet.own k * 2 ^ 44)
      push_cast; ring)
  have e4 : varD = Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat) *
      (lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440)) := by
    unfold varD; congr 1; funext k; ring
  have key : Sheet.acc ^ 2 * varD / (4 * Sheet.D) + Sheet.acc * heavy ≤ Sheet.acc ^ 2 * Sheet.off / (4 * Sheet.D) + Sheet.acc * Sheet.path := by
    rw [e4, e2, e3]
    unfold heavy Sheet.s3
    have a0 := hp 0 (by decide)
    have a1 := hp 1 (by decide)
    have a2 := hp 2 (by decide)
    simp only [mul_add, add_div] at a0 a1 a2 ⊢
    linarith
  rw [e1]
  have e5 : Sheet.acc * (Sheet.fire / Sheet.acc) = Sheet.fire := mul_div_cancel₀ _ ha.ne'
  unfold Sheet.Bs
  rw [mul_add Sheet.acc Sheet.muHi, e5]
  generalize Sheet.off = o at *
  generalize Sheet.path = w at *
  generalize Sheet.muHi = hh at *
  generalize Sheet.muLo = mm at *
  generalize Sheet.shift = ss at *
  generalize varD = vv at *
  generalize heavy = hv at *
  generalize Sheet.acc = a at *
  generalize Sheet.D = D at *
  have x1 : (a ^ 2 * (vv + mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) = a ^ 2 * vv / (4 * D) + (a ^ 2 * (mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) := by ring
  have x2 : (a ^ 2 * (o + mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) = a ^ 2 * o / (4 * D) + (a ^ 2 * (mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) := by ring
  rw [x1, x2]; linarith


private theorem evc_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * g x) = c * expectedValue mx g := by
  simp only [mul_comm c]; exact expectedValue_mul_const mx g c

/-- `S2795.Cen.ev_max_le_centred_ofReal` with one JOINT mean hypothesis `E fLo + E fH ≤ muR` for the low part and the heavy part
(`E fH ≤ hR`), instead of separate ones: the heavy mean is charged once. With `x = E fH` the low part has mean at most `muR - x`; the
centred bound is taken with the shift `s + aR (hR - x)`, so its denominator is `cR - aR (muR - hR) + s` for every `x`, and the
extra square term is at most `aR (hR - x)` when `2 s + aR hR ≤ 4 (cR - aR (muR - hR) + s)`. -/
theorem ev_max_le_joint {α : Type} (mx : ProbComp α)
    {cR aR muR hR vR muHiR s : ℝ} (ha : 0 ≤ aR) (hh : 0 ≤ hR) (hlo : hR ≤ muR) (hloc : aR * muR < cR)
    (hv : 0 ≤ vR) (hhi : 0 ≤ muHiR) (hs : 0 ≤ s) (hq : 2 * s + aR * hR ≤ 4 * (cR - aR * (muR - hR) + s))
    (f fLo fH fR : α → ℝ≥0∞)
    (hsplit : ∀ x, f x ≤ fLo x + (fH x + fR x))
    (hJ : expectedValue mx fLo + expectedValue mx fH ≤ ENNReal.ofReal muR)
    (hLo2 : expectedValue mx (fun x => fLo x ^ 2) ≤ expectedValue mx fLo ^ 2 + ENNReal.ofReal vR)
    (hH : expectedValue mx fH ≤ ENNReal.ofReal hR)
    (hHi : expectedValue mx fR ≤ ENNReal.ofReal muHiR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + (aR ^ 2 * vR + s ^ 2) / (4 * (cR - aR * (muR - hR) + s)) + aR * hR + aR * muHiR) := by
  obtain ⟨x, hx0, hxE⟩ : ∃ x : ℝ, 0 ≤ x ∧ expectedValue mx fH = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH)).symm⟩
  rw [hxE] at hJ hH
  have hxh : x ≤ hR := (ENNReal.ofReal_le_ofReal_iff hh).mp hH
  have hm0 : 0 ≤ muR := hh.trans hlo
  have hxm : x ≤ muR := (ENNReal.ofReal_le_ofReal_iff hm0).mp (le_add_self.trans hJ)
  have hL1 : expectedValue mx fLo ≤ ENNReal.ofReal (muR - x) := by
    rw [ENNReal.ofReal_sub _ hx0]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hJ
  have hax : 0 ≤ aR * x := mul_nonneg ha hx0
  have hau : 0 ≤ aR * (hR - x) := mul_nonneg ha (by linarith)
  have hamx : aR * (muR - x) ≤ aR * muR := mul_le_mul_of_nonneg_left (by linarith) ha
  have hamh : aR * (muR - hR) ≤ aR * muR := mul_le_mul_of_nonneg_left (by linarith) ha
  have hmu : 0 ≤ aR * (muR - x) := mul_nonneg ha (by linarith)
  have hmuc : aR * (muR - x) < cR := lt_of_le_of_lt hamx hloc
  have hs' : 0 ≤ s + aR * (hR - x) := by linarith
  have hc : 0 ≤ cR := le_trans (mul_nonneg ha hm0) hloc.le
  have ht : 0 < cR - aR * (muR - hR) + s := by linarith
  have hden : cR - aR * (muR - x) + (s + aR * (hR - x)) = cR - aR * (muR - hR) + s := by ring
  have hpt : ∀ y, max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f y) ≤
      max (ENNReal.ofReal cR) (ENNReal.ofReal aR * fLo y) + ENNReal.ofReal aR * (fH y + fR y) := fun y =>
    max_le ((le_max_left _ _).trans le_self_add)
      ((mul_le_mul' le_rfl (hsplit y)).trans
        (by rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl))
  have hmain := ShrincsGolfCandidate.S2795.Cen.ev_max_le_shift mx hmu hmuc (by positivity : 0 ≤ aR ^ 2 * vR) hs'
    (fun y => ENNReal.ofReal aR * fLo y)
    (by rw [evc_mul, ENNReal.ofReal_mul ha]; gcongr)
    (by
      simp only [mul_pow]
      rw [evc_mul, evc_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow ha, ← mul_add]
      gcongr)
  rw [hden] at hmain
  have hR' : ENNReal.ofReal aR * (expectedValue mx fH + expectedValue mx fR) ≤ ENNReal.ofReal (aR * (x + muHiR)) := by
    rw [hxE, ENNReal.ofReal_mul ha, ENNReal.ofReal_add hx0 hhi]; gcongr
  refine (expectedValue_mono mx hpt).trans ?_
  rw [expectedValue_add, evc_mul, expectedValue_add]
  have hA : 0 ≤ cR + (aR ^ 2 * vR + (s + aR * (hR - x)) ^ 2) / (4 * (cR - aR * (muR - hR) + s)) :=
    add_nonneg hc (div_nonneg (by positivity) (by linarith))
  refine (add_le_add hmain hR').trans ?_
  rw [← ENNReal.ofReal_add hA (mul_nonneg ha (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  have key : (aR ^ 2 * vR + (s + aR * (hR - x)) ^ 2) / (4 * (cR - aR * (muR - hR) + s)) ≤
      (aR ^ 2 * vR + s ^ 2) / (4 * (cR - aR * (muR - hR) + s)) + aR * (hR - x) := by
    have h4p : (0 : ℝ) < 4 * (cR - aR * (muR - hR) + s) := by linarith
    rw [div_add' _ _ _ h4p.ne', div_le_div_iff_of_pos_right h4p]
    have h4 : 0 ≤ 4 * (cR - aR * (muR - hR) + s) - 2 * s - aR * (hR - x) := by nlinarith
    nlinarith [mul_nonneg hau h4]
  nlinarith [key]

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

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
    MaxFormHyp P covL LIFETIME EARLY_CAPM cE (ofQ (Sheet.Bs + Sheet.fire)) := by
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
  -- joint mean of the light and the heavy part: LT + HV = covDir at loads ≤ 28
  have hle2 : ∀ k < 3, ∀ l, LT k l + HV k l ≤ covDir (Sheet.own k) (lst l) := fun k hk l => by
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rw [(hz k hk l h).1, (hz k hk l h).2, add_zero]; exact covDir_nonneg _ _
    · exact le_of_eq (hsp k hk l h).symm
  have mJ0 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t) + HV p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    rw [← muLo_eq]
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200)) (fun k _ => by positivity) fun p => ?_
    rw [← lo_eq]
    refine ev_loads hP hy hS p (fun l => LT p.sh l + HV p.sh l) (fun l => add_nonneg (h0 _ (sh_lt p) l).1 (h0 _ (sh_lt p) l).2)
      (by simp only [(hzero _ (sh_lt p)).1, (hzero _ (sh_lt p)).2, add_zero]) (by decide)
      (fun l hl => by simp only [(hz _ (sh_lt p) l hl).1, (hz _ (sh_lt p) l hl).2, add_zero])
      (fun i => Sheet.at2 Sheet.Mt p.sh i * (1 / 2 ^ 200)) fun i hi => ?_
    refine (umean_mono fun H => hle2 _ (sh_lt p) _).trans ((mean_le hT (sh_lt p) (by omega)).trans (le_of_eq ?_))
    unfold mB; rw [if_pos (by omega)]; ring
  have mJ : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (HV p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    have e : ∀ t, (∑ p, rr S p * ofQ (LT p.sh (chs p t))) + (∑ p, rr S p * ofQ (HV p.sh (chs p t))) =
        ∑ p, rr S p * ofQ (LT p.sh (chs p t) + HV p.sh (chs p t)) := fun t => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [qadd (h0 _ (sh_lt p) _).1 (h0 _ (sh_lt p) _).2, mul_add]
    have h := (expectedValue_mono (tape P) (fun t => (e t).le)).trans mJ0
    rw [expectedValue_add] at h; exact h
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
  have hsplit' : ∀ t, cov P covL t ≤ (∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      ((∑ p, rr S p * ofQ (HV p.sh (chs p t))) + (((∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + top S t) + nd P t)) := fun t =>
    (hsplit t).trans_eq (by rw [add_assoc])
  obtain ⟨hhm, hq0⟩ := Match2769.joint_main
  rw [← heavy_eq] at hhm hq0
  have e1 : Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift = Sheet.D := by unfold Sheet.shift; rw [heavy_eq]; ring
  have hq : 2 * Sheet.shift + Sheet.acc * heavy ≤ 4 * (Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift) := by
    rw [e1]; exact hq0
  have main := ev_max_le_joint (tape P) (cR := (Sheet.c : ℝ)) (aR := (Sheet.acc : ℝ)) (muR := (Sheet.muLo : ℝ)) (hR := (heavy : ℝ))
    (vR := ((varD + Sheet.muLo ^ 2 / 10 ^ 6 : ℚ) : ℝ)) (muHiR := ((Sheet.muHi + Sheet.fire / Sheet.acc : ℚ) : ℝ)) (s := (Sheet.shift : ℝ))
    (by exact_mod_cast ha.le) (by exact_mod_cast hh0) (by exact_mod_cast hhm) (by exact_mod_cast hac)
    (by exact_mod_cast (by positivity : 0 ≤ varD + Sheet.muLo ^ 2 / 10 ^ 6))
    (by exact_mod_cast add_nonneg hH.2 hfa) (by exact_mod_cast hs) (by exact_mod_cast hq) (cov P covL) _ _ _ hsplit' mJ m4 m3 (by
      change _ ≤ ofQ _
      rw [expectedValue_add, expectedValue_add, qadd hH.2 hfa]
      exact add_le_add hH.1 (fire_div hF hP (Zw_le.trans hM)))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  exact_mod_cast value_le

end ShrincsGolfCandidate.KeyW.Cen
