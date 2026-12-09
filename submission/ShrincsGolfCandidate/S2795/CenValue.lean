import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.CenBound

/-!
# Value of the digest game, strong tier (`CenValue.lean`)

Direct coverage at loads up to 28 splits into light and heavy paths. The light part is centred at its mean. Heavy paths, loads above 28 and
coverage that is not direct are added to the mean.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-! ### Numbers -/

theorem sm_eq (n : Nat) (g : Nat → Nat) : Sheet.sm n g = ∑ i ∈ Finset.range n, g i := by
  unfold Sheet.sm
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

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
  rw [sm_eq, sm_eq, sm_eq, sm_eq]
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

/-- Mean over loads 29 to 128. -/
def hiB (k i : Nat) : ℚ := if i ≤ 28 then 0 else mB k i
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

/-- Factor per signature for `Law.two`. -/
noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
theorem gam_one : 1 ≤ gam := by rw [← qone]; exact qmono (by norm_num)
theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : ofQ a ^ n = ofQ (a ^ n) := by
  unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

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

/-- The same-path part of the variance costs at most its price in the mean. -/
theorem pay (a D s x κ L H P : ℚ) (ha : 0 ≤ a) (hD : 0 < D) (hs : 0 ≤ s) (hL : 0 ≤ L) (h : a * x ≤ κ / 2 ^ 8 * (4 * D)) :
    a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) + a * (s * (H / 2 ^ 260)) ≤
      a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) + a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) := by
  have h1 : a * x / (4 * D) ≤ κ / 2 ^ 8 := by rw [div_le_iff₀ (by positivity)]; exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * s * L / 2 ^ 285 by positivity)
  have e1 : a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) =
      a * x / (4 * D) * (a * s * L / 2 ^ 285) + a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) := by ring
  have e2 : a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) = κ / 2 ^ 8 * (a * s * L / 2 ^ 285) + a * (s * (H / 2 ^ 260)) := by ring
  rw [e1, e2]; linarith

def muLo' : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200))
def varD : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 *
  ((lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)))
def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)

theorem muLo_eq : muLo' = Sheet.muLo := by
  unfold muLo' Sheet.muLo
  congr 1; funext k
  change _ = Sheet.sh 1 k * (lo 1 Sheet.Mt k : ℚ) / 2 ^ 320
  ring

theorem value_le : Sheet.c + (Sheet.acc ^ 2 * (varD + Sheet.muLo ^ 2 / 10 ^ 6) + Sheet.shift ^ 2) / (4 * (Sheet.c - Sheet.acc * Sheet.muLo + Sheet.shift)) +
    Sheet.acc * (heavy + Sheet.muHi + Sheet.fire / Sheet.acc) ≤ Sheet.Bs + Sheet.fire := by
  obtain ⟨ha, -, -, -, hD, -⟩ := value_nums
  have e1 : Sheet.c - Sheet.acc * Sheet.muLo + Sheet.shift = Sheet.D := by unfold Sheet.shift; ring
  have e2 : Sheet.off = Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat)) * lo 1 Sheet.Pu k / 2 ^ 440 := by
    unfold Sheet.off
    congr 1; funext k
    change Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1) * (lo 1 Sheet.Pu k : ℚ) / 2 ^ 440 / (Sheet.own k * 2 ^ 44) = _
    push_cast; ring
  have e3 : Sheet.path = Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k * 2 ^ 33 + Sheet.kap k * lo 1 Sheet.Lc k) / 2 ^ 293 := by
    unfold Sheet.path
    congr 1; funext k
    congr 2
    unfold lo; rw [sm_eq, sm_eq, sm_eq]; push_cast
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
  rw [mul_add Sheet.acc (heavy + Sheet.muHi), e5]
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

end ShrincsGolfCandidate.S2795.Cen
