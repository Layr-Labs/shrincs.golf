import ShrincsGolfCandidate.M167_2832.OccLocalDataL
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# `M167_2832` Certified `2^160`-Scaled Sparse De Bruijn Occupancy DP (`OccDP.lean`)

Provides:
1. Exact rational ceiling-division and binomial `1/16` row bounds (`b16Pmf`, `b16Tail`).
2. Local transition kernel `kEntry` (`K0` for `r = 0`, `Km` for `r = 1..10`) and `kEntry_sound`.
3. Constant-width 8-column `Row8` (`m = 0..6`, `m ≥ 7` saturated via Vandermonde binomial convolution)
   backward DP `stepMatDef`, `rootProjDef`, `diagVal`, `prefVal`, and master soundness theorems
   `stepMat_sound` and `rootProj_sound`.
4. Fast pure-`List` cached runner `stepMatCached` / `rootProjCached` / `runMainCached` /
   `runPrefCached` provably identical to `stepMatDef` / `rootProjDef` for `q ≤ Q_CUT = 64`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccDP

open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Q_CUT : Nat := 64

/-! ### 1. Exact Ceiling Rounding & Binomial `1/16` Helpers -/

def cdiv (x d : Nat) : Nat := (x + d - 1) / d
def rnd1 (x : Nat) : Nat := min UNIT (cdiv x UNIT)
def rnd2 (x : Nat) : Nat := min UNIT (cdiv x (UNIT * UNIT))

theorem unit_pos_nat : 0 < UNIT := by unfold UNIT UNIT_BITS; positivity
theorem unit_pos_q : (0 : ℚ) < (UNIT : ℚ) := by exact_mod_cast unit_pos_nat

theorem cdiv_le_rat (x d : Nat) (hd : 0 < d) : (x : ℚ) / (d : ℚ) ≤ (cdiv x d : ℚ) := by
  have h1 : x ≤ cdiv x d * d := by
    unfold cdiv
    have hmod := Nat.div_add_mod (x + d - 1) d
    have hlt := Nat.mod_lt (x + d - 1) hd
    rw [Nat.mul_comm] at hmod
    omega
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdq]
  exact_mod_cast h1

theorem rnd1_le_unit (x : Nat) : rnd1 x ≤ UNIT := Nat.min_le_left _ _
theorem rnd2_le_unit (x : Nat) : rnd2 x ≤ UNIT := Nat.min_le_left _ _

theorem min_one_le_rnd1 (x : Nat) :
    min (1 : ℚ) ((x : ℚ) / ((UNIT : ℚ) * (UNIT : ℚ))) ≤ (rnd1 x : ℚ) / (UNIT : ℚ) := by
  unfold rnd1
  rcases le_total UNIT (cdiv x UNIT) with h | h
  · rw [min_eq_left h, div_self unit_pos_q.ne']; exact min_le_left _ _
  · rw [min_eq_right h]
    refine le_trans (min_le_right _ _) ?_
    have hc := cdiv_le_rat x UNIT unit_pos_nat
    have hdiv := div_le_div_of_nonneg_right hc unit_pos_q.le
    simpa [div_div] using hdiv

theorem min_one_le_rnd2 (x : Nat) :
    min (1 : ℚ) ((x : ℚ) / ((UNIT : ℚ) ^ 3)) ≤ (rnd2 x : ℚ) / (UNIT : ℚ) := by
  unfold rnd2
  rcases le_total UNIT (cdiv x (UNIT * UNIT)) with h | h
  · rw [min_eq_left h, div_self unit_pos_q.ne']; exact min_le_left _ _
  · rw [min_eq_right h]
    refine le_trans (min_le_right _ _) ?_
    have hc := cdiv_le_rat x (UNIT * UNIT) (Nat.mul_pos unit_pos_nat unit_pos_nat)
    have hdiv := div_le_div_of_nonneg_right hc unit_pos_q.le
    have hpow : ((UNIT * UNIT : Nat) : ℚ) * (UNIT : ℚ) = (UNIT : ℚ) ^ 3 := by push_cast; ring
    rwa [div_div, hpow] at hdiv

/-- Exact rational `Bin(n, 1/16)` probability mass at `k`. -/
def binom16Q (n k : Nat) : ℚ := ((n.choose k * 15 ^ (n - k) : Nat) : ℚ) / (16 : ℚ) ^ n

theorem binom16Q_nonneg (n k : Nat) : 0 ≤ binom16Q n k := by
  unfold binom16Q; positivity

theorem sum_binom16_nat (n : Nat) : ∑ k ∈ Finset.range (n + 1), n.choose k * 15 ^ (n - k) = 16 ^ n := by
  have h := add_pow (1 : Nat) 15 n
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

theorem sum_binom16Q_eq_one (n : Nat) : ∑ k ∈ Finset.range (n + 1), binom16Q n k = 1 := by
  unfold binom16Q
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_binom16_nat]
  have hpos : (16 : ℚ) ^ n ≠ 0 := by positivity
  exact_mod_cast div_self hpos

theorem binom16Q_vandermonde (a b j : Nat) (hj : j ≤ a + b) :
    ∑ v ∈ Finset.Icc (j - b) (min a j), binom16Q a v * binom16Q b (j - v) = binom16Q (a + b) j := by
  have hvan : ∑ v ∈ Finset.Icc (j - b) (min a j), a.choose v * b.choose (j - v) = (a + b).choose j := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => a.choose x * b.choose y)]
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro v hv hnot
      have hvr : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · have : b < j - v := by omega
        rw [Nat.choose_eq_zero_of_lt this, mul_zero]
      · have : a < v := by omega
        rw [Nat.choose_eq_zero_of_lt this, zero_mul]
  unfold binom16Q
  have hterm : ∀ v ∈ Finset.Icc (j - b) (min a j),
      (((a.choose v * 15 ^ (a - v) : Nat) : ℚ) / (16 : ℚ) ^ a) *
      (((b.choose (j - v) * 15 ^ (b - (j - v)) : Nat) : ℚ) / (16 : ℚ) ^ b) =
      (((a.choose v * b.choose (j - v)) * 15 ^ (a + b - j) : Nat) : ℚ) / (16 : ℚ) ^ (a + b) := by
    intro v hv
    simp only [Finset.mem_Icc] at hv
    have hexp : (a - v) + (b - (j - v)) = a + b - j := by omega
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    push_cast
    rw [← hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, hvan]

/-- `2^160`-scaled upper bound on `Bin(n, 1/16)` at `k`. -/
def b16Pmf (n k : Nat) : Nat := cdiv (n.choose k * 15 ^ (n - k) * UNIT) (16 ^ n)

/-- `2^160`-scaled upper bound on `Pr[Bin(n, 1/16) > t]`. -/
def b16Tail (n t : Nat) : Nat :=
  if t < n then
    cdiv ((16 ^ n - ∑ k ∈ Finset.range (t + 1), n.choose k * 15 ^ (n - k)) * UNIT) (16 ^ n)
  else 0

theorem binom16Q_le_b16Pmf (n k : Nat) :
    binom16Q n k ≤ (b16Pmf n k : ℚ) / (UNIT : ℚ) := by
  unfold binom16Q b16Pmf
  have hc := cdiv_le_rat (n.choose k * 15 ^ (n - k) * UNIT) (16 ^ n) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hc unit_pos_q.le
  refine le_trans (le_of_eq ?_) hdiv
  push_cast
  field_simp [unit_pos_q.ne']

theorem binom16Q_tail_le_b16Tail (n t : Nat) :
    (∑ k ∈ Finset.Ioc t n, binom16Q n k) ≤ (b16Tail n t : ℚ) / (UNIT : ℚ) := by
  by_cases htn : t < n
  · have hsplit : (∑ k ∈ Finset.range (t + 1), n.choose k * 15 ^ (n - k)) +
        (∑ k ∈ Finset.Ioc t n, n.choose k * 15 ^ (n - k)) = 16 ^ n := by
      rw [← sum_binom16_nat n]
      have hunion : Finset.range (n + 1) = Finset.range (t + 1) ∪ Finset.Ioc t n := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ioc t n) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hsub : ∑ k ∈ Finset.Ioc t n, n.choose k * 15 ^ (n - k) =
        16 ^ n - ∑ k ∈ Finset.range (t + 1), n.choose k * 15 ^ (n - k) := by omega
    unfold binom16Q b16Tail
    rw [if_pos htn, ← Finset.sum_div, ← Nat.cast_sum, hsub]
    have hc := cdiv_le_rat ((16 ^ n - ∑ k ∈ Finset.range (t + 1), n.choose k * 15 ^ (n - k)) * UNIT)
      (16 ^ n) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hc unit_pos_q.le
    refine le_trans (le_of_eq ?_) hdiv
    push_cast
    field_simp [unit_pos_q.ne']
  · have hempty : Finset.Ioc t n = ∅ := by
      ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity

/-! ### 2. Transition Kernel `kEntry` (`K0`, `Km`) -/

def kEntry (is0 : Bool) (z m j : Nat) : Nat :=
  let zm := z - m
  let lo := j - zm
  let hi := min m j
  let s := ∑ v ∈ Finset.Icc lo hi,
    b16Pmf m v * locGL160 is0 v (m - v) (zm - (j - v)) * b16Pmf zm (j - v)
  rnd2 s

theorem kEntry_sound (is0 : Bool) {z m j : Nat} (hmz : m ≤ z) (hj : j ≤ z) :
    ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) *
        ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) ≤
    (kEntry is0 z m j : ℚ) / (UNIT : ℚ) := by
  have hle1 : ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) *
        ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) ≤ 1 := by
    calc _ ≤ ∑ v ∈ Finset.Icc (j - (z - m)) (min m j), binom16Q m v * binom16Q (z - m) (j - v) * 1 := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _))
          rw [div_le_one unit_pos_q]; exact_mod_cast locGL160_le_unit is0 _ _ _
      _ = binom16Q (m + (z - m)) j := by
          simp only [mul_one]; exact binom16Q_vandermonde m (z - m) j (by omega)
      _ ≤ ∑ k ∈ Finset.range (z + 1), binom16Q z k := by
          rw [show m + (z - m) = z by omega]
          exact Finset.single_le_sum (fun _ _ => binom16Q_nonneg _ _) (Finset.mem_range.mpr (by omega))
      _ = 1 := sum_binom16Q_eq_one z
  have hle_sum : ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) *
        ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) ≤
      ((∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
        b16Pmf m v * locGL160 is0 v (m - v) ((z - m) - (j - v)) * b16Pmf (z - m) (j - v) : Nat) : ℚ) /
        ((UNIT : ℚ) ^ 3) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 := binom16Q_le_b16Pmf m v
    have h2 := binom16Q_le_b16Pmf (z - m) (j - v)
    have h3 : (0 : ℚ) ≤ (locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
    have hmul : binom16Q m v * binom16Q (z - m) (j - v) ≤
        ((b16Pmf m v : ℚ) / (UNIT : ℚ)) * ((b16Pmf (z - m) (j - v) : ℚ) / (UNIT : ℚ)) :=
      mul_le_mul h1 h2 (binom16Q_nonneg _ _) (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)
    refine le_trans (mul_le_mul_of_nonneg_right hmul h3) (le_of_eq ?_)
    push_cast; ring
  exact le_trans (le_min hle1 hle_sum) (min_one_le_rnd2 _)

/-! ### 3. `Row8`, `stepMatDef`, `rootProjDef`, and Master DP Soundness -/

structure Row8 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  deriving BEq, DecidableEq, Repr

def Row8.get (r : Row8) : Nat → Nat
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | 6 => r.c6
  | _ => r.c7

def Row8.unit : Row8 := ⟨UNIT, UNIT, UNIT, UNIT, UNIT, UNIT, UNIT, UNIT⟩
def Row8.tvL : Row8 :=
  ⟨tvL160 0, tvL160 1, tvL160 2, tvL160 3, tvL160 4, tvL160 5, tvL160 6, UNIT⟩

def Row8.leUnit (r : Row8) : Prop :=
  r.c0 ≤ UNIT ∧ r.c1 ≤ UNIT ∧ r.c2 ≤ UNIT ∧ r.c3 ≤ UNIT ∧
  r.c4 ≤ UNIT ∧ r.c5 ≤ UNIT ∧ r.c6 ≤ UNIT ∧ r.c7 ≤ UNIT

theorem Row8.get_0 (r : Row8) : r.get 0 = r.c0 := rfl
theorem Row8.get_1 (r : Row8) : r.get 1 = r.c1 := rfl
theorem Row8.get_2 (r : Row8) : r.get 2 = r.c2 := rfl
theorem Row8.get_3 (r : Row8) : r.get 3 = r.c3 := rfl
theorem Row8.get_4 (r : Row8) : r.get 4 = r.c4 := rfl
theorem Row8.get_5 (r : Row8) : r.get 5 = r.c5 := rfl
theorem Row8.get_6 (r : Row8) : r.get 6 = r.c6 := rfl

theorem Row8.get_ge7 (r : Row8) (k : Nat) : r.get (k + 7) = r.c7 := by
  change r.get (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k))))))) = r.c7
  rfl

theorem Row8.get_le_unit {r : Row8} (hr : r.leUnit) (m : Nat) : r.get m ≤ UNIT := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | k
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2.1
  · exact hr.2.2.2.1
  · exact hr.2.2.2.2.1
  · exact hr.2.2.2.2.2.1
  · exact hr.2.2.2.2.2.2.1
  · exact hr.2.2.2.2.2.2.2

theorem Row8.unit_leUnit : Row8.unit.leUnit :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem Row8.tvL_leUnit : Row8.tvL.leUnit :=
  ⟨tvL160_le_unit 0, tvL160_le_unit 1, tvL160_le_unit 2, tvL160_le_unit 3,
   tvL160_le_unit 4, tvL160_le_unit 5, tvL160_le_unit 6, le_rfl⟩

theorem Row8.tvL_get (m : Nat) : Row8.tvL.get m = tvL160 m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (Row8.get_ge7 Row8.tvL k).trans (by
      unfold Row8.tvL tvL160
      rw [if_neg (Nat.not_lt.mpr (Nat.le_add_left 7 k))])

def listGetRow : List Row8 → Nat → Row8
  | [], _ => Row8.unit
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetRow as n

theorem listGetRow_map_range (n : Nat) (f : Nat → Row8) {i : Nat} (hi : i < n) :
    listGetRow ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetRow (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]
  simp

theorem listGetRow_replicate (n : Nat) (r : Row8) {i : Nat} (hi : i < n) :
    listGetRow (List.replicate n r) i = r := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Clamped rational score of a DP matrix at `(z, m)` (`1` for `z ≥ mat.length`). -/
def scoreOf (mat : List Row8) (z m : Nat) : ℚ :=
  if z < mat.length then ((listGetRow mat z).get m : ℚ) / (UNIT : ℚ) else 1

theorem scoreOf_le_one {mat : List Row8} (hmat : ∀ r ∈ mat, r.leUnit) (z m : Nat) :
    scoreOf mat z m ≤ 1 := by
  unfold scoreOf
  split_ifs with hz
  · rw [div_le_one unit_pos_q]
    have hmem : listGetRow mat z ∈ mat := by
      induction mat generalizing z with
      | nil => simp at hz
      | cons a as ih =>
        cases z with
        | zero => exact List.mem_cons_self ..
        | succ z' => exact List.mem_cons_of_mem a (ih (fun r hr => hmat r (List.mem_cons_of_mem a hr)) z' (Nat.lt_of_succ_lt_succ hz))
    exact_mod_cast Row8.get_le_unit (hmat _ hmem) m
  · exact le_rfl

theorem scoreOf_nonneg (mat : List Row8) (z m : Nat) : 0 ≤ scoreOf mat z m := by
  unfold scoreOf; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · exact zero_le_one

/-- Mathematical `tmp` entry at `(q, z, j)` for `stepMatDef`. -/
def tmpDef (q z j : Nat) (old : List Row8) : Nat :=
  let zmax := min q ZC
  let qz := q - z
  let bmax := min qz (zmax - j)
  let s := b16Tail qz (zmax - j) * UNIT +
    ∑ b ∈ Finset.range (bmax + 1), b16Pmf qz b * (listGetRow old (j + b)).get j
  rnd1 s

/-- Mathematical `stepMatDef`: exact specification matching `gen_occ160.py`. -/
def stepMatDef (is0 : Bool) (q : Nat) (old : List Row8) : List Row8 :=
  let zmax := min q ZC
  (List.range (zmax + 1)).map fun z =>
    let cell (m : Nat) : Nat :=
      if m ≤ z then
        rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z m j * tmpDef q z j old)
      else UNIT
    let c7 :=
      if 7 ≤ z then
        rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old)
      else UNIT
    ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩

theorem stepMatDef_length (is0 : Bool) (q : Nat) (old : List Row8) :
    (stepMatDef is0 q old).length = min q ZC + 1 := by
  unfold stepMatDef
  rw [List.length_map, List.length_range]

theorem stepMatDef_leUnit (is0 : Bool) (q : Nat) (old : List Row8) :
    ∀ r ∈ stepMatDef is0 q old, r.leUnit := by
  intro r hr
  unfold stepMatDef at hr
  rcases List.mem_map.mp hr with ⟨z, _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only; split_ifs; exact rnd1_le_unit _; exact le_rfl)

/-- Mathematical root projection `rootProjDef q mat`. -/
def rootProjDef (q : Nat) (mat : List Row8) : Nat :=
  let zmax := min q ZC
  let s := b16Tail q zmax * UNIT +
    ∑ z ∈ Finset.range (zmax + 1), b16Pmf q z * (listGetRow mat z).get z
  rnd1 s

theorem rootProjDef_le_unit (q : Nat) (mat : List Row8) : rootProjDef q mat ≤ UNIT :=
  rnd1_le_unit _

theorem tmpDef_sound {q z j : Nat} (hz : z ≤ min q ZC) (hj : j ≤ z)
    {old : List Row8} (hlen : old.length = min q ZC + 1) (hunit : ∀ r ∈ old, r.leUnit) :
    (∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b * scoreOf old (j + b) j) ≤
      (tmpDef q z j old : ℚ) / (UNIT : ℚ) := by
  let zmax := min q ZC
  let qz := q - z
  let bmax := min qz (zmax - j)
  have hle1 : ∑ b ∈ Finset.range (qz + 1), binom16Q qz b * scoreOf old (j + b) j ≤ 1 := by
    calc _ ≤ ∑ b ∈ Finset.range (qz + 1), binom16Q qz b * 1 :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (scoreOf_le_one hunit _ _) (binom16Q_nonneg _ _)
      _ = 1 := by simp only [mul_one]; exact sum_binom16Q_eq_one qz
  have hsplit : Finset.range (qz + 1) = Finset.range (bmax + 1) ∪ Finset.Ioc (zmax - j) qz := by
    ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc, bmax]; omega
  have hdisj : Disjoint (Finset.range (bmax + 1)) (Finset.Ioc (zmax - j) qz) := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    simp only [Finset.mem_range, Finset.mem_Ioc, bmax] at hb1 hb2; omega
  have hle_sum : ∑ b ∈ Finset.range (qz + 1), binom16Q qz b * scoreOf old (j + b) j ≤
      ((b16Tail qz (zmax - j) * UNIT +
        ∑ b ∈ Finset.range (bmax + 1), b16Pmf qz b * (listGetRow old (j + b)).get j : Nat) : ℚ) /
        ((UNIT : ℚ) * (UNIT : ℚ)) := by
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ b ∈ Finset.range (bmax + 1), binom16Q qz b * scoreOf old (j + b) j ≤
        ((∑ b ∈ Finset.range (bmax + 1), b16Pmf qz b * (listGetRow old (j + b)).get j : Nat) : ℚ) /
          ((UNIT : ℚ) * (UNIT : ℚ)) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun b hb => ?_
      have hblt : j + b < old.length := by
        have : b ≤ bmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [hlen]; omega
      unfold scoreOf; rw [if_pos hblt]
      have h1 := binom16Q_le_b16Pmf qz b
      refine le_trans (mul_le_mul_of_nonneg_right h1 (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)) (le_of_eq ?_)
      push_cast; ring
    have hhi : ∑ b ∈ Finset.Ioc (zmax - j) qz, binom16Q qz b * scoreOf old (j + b) j ≤
        ((b16Tail qz (zmax - j) * UNIT : Nat) : ℚ) / ((UNIT : ℚ) * (UNIT : ℚ)) := by
      have h1 : ∀ b ∈ Finset.Ioc (zmax - j) qz, binom16Q qz b * scoreOf old (j + b) j ≤ binom16Q qz b := by
        intro b _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (scoreOf_le_one hunit _ _) (binom16Q_nonneg _ _)
      refine le_trans (Finset.sum_le_sum h1) (le_trans (binom16Q_tail_le_b16Tail qz (zmax - j)) (le_of_eq ?_))
      push_cast; field_simp [unit_pos_q.ne']
    rw [Nat.cast_add, add_div, add_comm]
    exact add_le_add hhi hlow
  exact le_trans (le_min hle1 hle_sum) (min_one_le_rnd1 _)

/-- Master backward-step DP soundness theorem (valid for ALL `z ≤ q`, `m ≤ z`, `is0 : Bool`). -/
theorem stepMat_sound (is0 : Bool) {q z m : Nat} (hzq : z ≤ q) (hmz : m ≤ z)
    {old : List Row8} (hlen : old.length = min q ZC + 1) (hunit : ∀ r ∈ old, r.leUnit) :
    (∑ v ∈ Finset.range (m + 1),
      ∑ a ∈ Finset.range (z - m + 1),
        ∑ b ∈ Finset.range (q - z + 1),
          (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) *
          ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ)) *
          scoreOf old (v + a + b) (v + a)) ≤
    scoreOf (stepMatDef is0 q old) z m := by
  let zmax := min q ZC
  by_cases hzc : z ≤ zmax
  · -- First factor out the inner `b`-sum at `j = v + a`, bounding it by `tmpDef q z j old / UNIT`.
    have hinner : (∑ v ∈ Finset.range (m + 1),
        ∑ a ∈ Finset.range (z - m + 1),
          ∑ b ∈ Finset.range (q - z + 1),
            (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) *
            ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ)) *
            scoreOf old (v + a + b) (v + a)) ≤
        ∑ v ∈ Finset.range (m + 1),
          ∑ a ∈ Finset.range (z - m + 1),
            (binom16Q m v * binom16Q (z - m) a *
              ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ))) *
            ((tmpDef q z (v + a) old : ℚ) / (UNIT : ℚ)) := by
      refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => ?_
      have hvle : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have hale : a ≤ z - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hre : (∑ b ∈ Finset.range (q - z + 1),
          (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) *
          ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ)) *
          scoreOf old (v + a + b) (v + a)) =
          (binom16Q m v * binom16Q (z - m) a *
            ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ))) *
          (∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b * scoreOf old (v + a + b) (v + a)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left (tmpDef_sound hzc (by omega) hlen hunit) ?_
      exact mul_nonneg (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _))
        (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)
    -- Reindex `(v, a)` by `j = v + a ∈ 0..z` (`v ∈ Icc (j - (z-m)) (min m j)`).
    have hreindex (f : Nat → Nat → ℚ) :
        (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), f v a) =
        ∑ j ∈ Finset.range (z + 1), ∑ v ∈ Finset.Icc (j - (z - m)) (min m j), f v (j - v) := by
      rw [← Finset.sum_product', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨v, a⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        omega
      · intro ⟨v1, a1⟩ _ ⟨v2, a2⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.2 (by omega)
      · intro ⟨j, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, le_min_iff] at hp
        refine ⟨(v, j - v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, ?_⟩
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro ⟨v, a⟩ _; dsimp; rw [Nat.add_sub_cancel_left]
    -- Also note `scoreOf (stepMatDef is0 q old) z m` evaluates cleanly at `z < zmax + 1`.
    have hzlt : z < (stepMatDef is0 q old).length := by rw [stepMatDef_length]; omega
    have hrow : listGetRow (stepMatDef is0 q old) z =
        ⟨if 0 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 0 j * tmpDef q z j old) else UNIT,
         if 1 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 1 j * tmpDef q z j old) else UNIT,
         if 2 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 2 j * tmpDef q z j old) else UNIT,
         if 3 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 3 j * tmpDef q z j old) else UNIT,
         if 4 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 4 j * tmpDef q z j old) else UNIT,
         if 5 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 5 j * tmpDef q z j old) else UNIT,
         if 6 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 6 j * tmpDef q z j old) else UNIT,
         if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old) else UNIT⟩ := by
      unfold stepMatDef
      exact listGetRow_map_range (zmax + 1) _ (by omega)
    unfold scoreOf
    rw [if_pos hzlt, hrow]
    refine le_trans hinner ?_
    rw [hreindex]
    by_cases hm6 : m ≤ 6
    · -- `m ≤ 6`: use `kEntry_sound`!
      have hget : (⟨if 0 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 0 j * tmpDef q z j old) else UNIT,
          if 1 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 1 j * tmpDef q z j old) else UNIT,
          if 2 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 2 j * tmpDef q z j old) else UNIT,
          if 3 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 3 j * tmpDef q z j old) else UNIT,
          if 4 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 4 j * tmpDef q z j old) else UNIT,
          if 5 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 5 j * tmpDef q z j old) else UNIT,
          if 6 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 6 j * tmpDef q z j old) else UNIT,
          if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old) else UNIT⟩ : Row8).get m =
          rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z m j * tmpDef q z j old) := by
        interval_cases m
        · rw [Row8.get_0, if_pos hmz]
        · rw [Row8.get_1, if_pos hmz]
        · rw [Row8.get_2, if_pos hmz]
        · rw [Row8.get_3, if_pos hmz]
        · rw [Row8.get_4, if_pos hmz]
        · rw [Row8.get_5, if_pos hmz]
        · rw [Row8.get_6, if_pos hmz]
      rw [hget]
      have hle1 : (∑ j ∈ Finset.range (z + 1), ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) *
            ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) *
            ((tmpDef q z (v + (j - v)) old : ℚ) / (UNIT : ℚ))) ≤ 1 := by
        calc _ ≤ ∑ j ∈ Finset.range (z + 1), ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
              binom16Q m v * binom16Q (z - m) (j - v) * 1 * 1 := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ => ?_
              have h1 : (locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ) ≤ 1 := by
                rw [div_le_one unit_pos_q]; exact_mod_cast locGL160_le_unit is0 _ _ _
              have h2 : (tmpDef q z (v + (j - v)) old : ℚ) / (UNIT : ℚ) ≤ 1 := by
                rw [div_le_one unit_pos_q]; exact_mod_cast rnd1_le_unit _
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _)))
                h2 (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le) (by exact mul_nonneg (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _)) zero_le_one)
          _ = ∑ j ∈ Finset.range (z + 1), binom16Q (m + (z - m)) j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [mul_one]; exact binom16Q_vandermonde m (z - m) j (by have := Finset.mem_range.mp hj; omega)
          _ = 1 := by rw [show m + (z - m) = z by omega]; exact sum_binom16Q_eq_one z
      have hle_k : (∑ j ∈ Finset.range (z + 1), ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) *
            ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) *
            ((tmpDef q z (v + (j - v)) old : ℚ) / (UNIT : ℚ))) ≤
          ((∑ j ∈ Finset.range (z + 1), kEntry is0 z m j * tmpDef q z j old : Nat) : ℚ) /
            ((UNIT : ℚ) * (UNIT : ℚ)) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjz : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpull : (∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
            binom16Q m v * binom16Q (z - m) (j - v) *
              ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) *
              ((tmpDef q z (v + (j - v)) old : ℚ) / (UNIT : ℚ))) =
            (∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
              binom16Q m v * binom16Q (z - m) (j - v) *
                ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ))) *
            ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvj : v ≤ j := (Finset.mem_Icc.mp hv).2.trans (min_le_right _ _)
          rw [Nat.add_sub_of_le hvj]
        rw [hpull]
        refine le_trans (mul_le_mul_of_nonneg_right (kEntry_sound is0 hmz hjz)
          (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)) (le_of_eq ?_)
        rw [div_mul_div_comm, Nat.cast_mul]
      exact le_trans (le_min hle1 hle_k) (min_one_le_rnd1 _)
    · -- `7 ≤ m ≤ z`: drop `locGL160 / UNIT ≤ 1` and apply Vandermonde!
      have h7z : 7 ≤ z := by omega
      have hget : (⟨if 0 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 0 j * tmpDef q z j old) else UNIT,
          if 1 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 1 j * tmpDef q z j old) else UNIT,
          if 2 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 2 j * tmpDef q z j old) else UNIT,
          if 3 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 3 j * tmpDef q z j old) else UNIT,
          if 4 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 4 j * tmpDef q z j old) else UNIT,
          if 5 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 5 j * tmpDef q z j old) else UNIT,
          if 6 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry is0 z 6 j * tmpDef q z j old) else UNIT,
          if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old) else UNIT⟩ : Row8).get m =
          rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
        rw [Row8.get_ge7, if_pos h7z]
      rw [hget]
      have hdrop : (∑ j ∈ Finset.range (z + 1), ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) *
            ((locGL160 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (UNIT : ℚ)) *
            ((tmpDef q z (v + (j - v)) old : ℚ) / (UNIT : ℚ))) ≤
          ∑ j ∈ Finset.range (z + 1), binom16Q z j * ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjz : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc _ ≤ ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
              binom16Q m v * binom16Q (z - m) (j - v) * 1 * ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvj : v ≤ j := (Finset.mem_Icc.mp hv).2.trans (min_le_right _ _)
              rw [Nat.add_sub_of_le hvj]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by rw [div_le_one unit_pos_q]; exact_mod_cast locGL160_le_unit is0 _ _ _)
                  (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _)))
                (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)
          _ = binom16Q z j * ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) := by
              simp only [mul_one, ← Finset.sum_mul]
              rw [binom16Q_vandermonde m (z - m) j (by omega), show m + (z - m) = z by omega]
      refine le_trans hdrop ?_
      have hle1 : ∑ j ∈ Finset.range (z + 1), binom16Q z j * ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) ≤ 1 := by
        calc _ ≤ ∑ j ∈ Finset.range (z + 1), binom16Q z j * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (by rw [div_le_one unit_pos_q]; exact_mod_cast rnd1_le_unit _) (binom16Q_nonneg _ _)
          _ = 1 := by simp only [mul_one]; exact sum_binom16Q_eq_one z
      have hle_p : ∑ j ∈ Finset.range (z + 1), binom16Q z j * ((tmpDef q z j old : ℚ) / (UNIT : ℚ)) ≤
          ((∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old : Nat) : ℚ) /
            ((UNIT : ℚ) * (UNIT : ℚ)) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        refine le_trans (mul_le_mul_of_nonneg_right (binom16Q_le_b16Pmf z j)
          (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)) (le_of_eq ?_)
        rw [div_mul_div_comm, Nat.cast_mul]
      exact le_trans (le_min hle1 hle_p) (min_one_le_rnd1 _)
  · -- `z > zmax`: RHS is `1`.
    have hzge : ¬ (z < (stepMatDef is0 q old).length) := by rw [stepMatDef_length]; omega
    unfold scoreOf; rw [if_neg hzge]
    calc _ ≤ ∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), ∑ b ∈ Finset.range (q - z + 1),
            (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) * 1 * 1 := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h1 : (locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ) ≤ 1 := by
            rw [div_le_one unit_pos_q]; exact_mod_cast locGL160_le_unit is0 _ _ _
          have h2 : scoreOf old (v + a + b) (v + a) ≤ 1 := scoreOf_le_one hunit _ _
          have hp : 0 ≤ binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b :=
            mul_nonneg (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _)) (binom16Q_nonneg _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hp) h2 (scoreOf_nonneg _ _ _) (mul_nonneg hp zero_le_one)
      _ = 1 := by
          simp only [mul_one, ← Finset.mul_sum, sum_binom16Q_eq_one]

/-- Master root-projection soundness theorem (`z ~ Bin(q, 1/16)` at initial round). -/
theorem rootProj_sound (q : Nat) {mat : List Row8}
    (hlen : mat.length = min q ZC + 1) (hunit : ∀ r ∈ mat, r.leUnit) :
    (∑ z ∈ Finset.range (q + 1), binom16Q q z * scoreOf mat z z) ≤
      (rootProjDef q mat : ℚ) / (UNIT : ℚ) := by
  let zmax := min q ZC
  have hle1 : ∑ z ∈ Finset.range (q + 1), binom16Q q z * scoreOf mat z z ≤ 1 := by
    calc _ ≤ ∑ z ∈ Finset.range (q + 1), binom16Q q z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (scoreOf_le_one hunit _ _) (binom16Q_nonneg _ _)
      _ = 1 := by simp only [mul_one]; exact sum_binom16Q_eq_one q
  have hsplit : Finset.range (q + 1) = Finset.range (zmax + 1) ∪ Finset.Ioc zmax q := by
    ext z; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc, zmax]; omega
  have hdisj : Disjoint (Finset.range (zmax + 1)) (Finset.Ioc zmax q) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_range, Finset.mem_Ioc, zmax] at hz1 hz2; omega
  have hle_sum : ∑ z ∈ Finset.range (q + 1), binom16Q q z * scoreOf mat z z ≤
      ((b16Tail q zmax * UNIT +
        ∑ z ∈ Finset.range (zmax + 1), b16Pmf q z * (listGetRow mat z).get z : Nat) : ℚ) /
        ((UNIT : ℚ) * (UNIT : ℚ)) := by
    rw [hsplit, Finset.sum_union hdisj]
    have hlow : ∑ z ∈ Finset.range (zmax + 1), binom16Q q z * scoreOf mat z z ≤
        ((∑ z ∈ Finset.range (zmax + 1), b16Pmf q z * (listGetRow mat z).get z : Nat) : ℚ) /
          ((UNIT : ℚ) * (UNIT : ℚ)) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzlt : z < mat.length := by rw [hlen]; exact Finset.mem_range.mp hz
      unfold scoreOf; rw [if_pos hzlt]
      refine le_trans (mul_le_mul_of_nonneg_right (binom16Q_le_b16Pmf q z)
        (div_nonneg (Nat.cast_nonneg _) unit_pos_q.le)) (le_of_eq ?_)
      push_cast; ring
    have hhi : ∑ z ∈ Finset.Ioc zmax q, binom16Q q z * scoreOf mat z z ≤
        ((b16Tail q zmax * UNIT : Nat) : ℚ) / ((UNIT : ℚ) * (UNIT : ℚ)) := by
      have h1 : ∀ z ∈ Finset.Ioc zmax q, binom16Q q z * scoreOf mat z z ≤ binom16Q q z := by
        intro z _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (scoreOf_le_one hunit _ _) (binom16Q_nonneg _ _)
      refine le_trans (Finset.sum_le_sum h1) (le_trans (binom16Q_tail_le_b16Tail q zmax) (le_of_eq ?_))
      push_cast; field_simp [unit_pos_q.ne']
    rw [Nat.cast_add, add_div, add_comm]
    exact add_le_add hhi hlow
  exact le_trans (le_min hle1 hle_sum) (min_one_le_rnd1 _)

/-! ### 4. Full Main & Prefix DP Chains (`diagMat`, `diagVal`, `prefMat`, `prefVal`) -/

def initLMat (q : Nat) : List Row8 := List.replicate (min q ZC + 1) Row8.tvL
def initUnitMat (q : Nat) : List Row8 := List.replicate (min q ZC + 1) Row8.unit

theorem initLMat_length (q : Nat) : (initLMat q).length = min q ZC + 1 := List.length_replicate
theorem initUnitMat_length (q : Nat) : (initUnitMat q).length = min q ZC + 1 := List.length_replicate

theorem initLMat_leUnit (q : Nat) : ∀ r ∈ initLMat q, r.leUnit := by
  intro r hr; rw [initLMat, List.mem_replicate] at hr; rw [hr.2]; exact Row8.tvL_leUnit

theorem initUnitMat_leUnit (q : Nat) : ∀ r ∈ initUnitMat q, r.leUnit := by
  intro r hr; rw [initUnitMat, List.mem_replicate] at hr; rw [hr.2]; exact Row8.unit_leUnit

theorem tvL160_le_scoreOf_initL (q z m : Nat) :
    (tvL160 m : ℚ) / (UNIT : ℚ) ≤ scoreOf (initLMat q) z m := by
  unfold scoreOf
  split_ifs with hz
  · rw [initLMat_length] at hz
    rw [initLMat, listGetRow_replicate _ _ hz, Row8.tvL_get]
  · rw [div_le_one unit_pos_q]; exact_mod_cast tvL160_le_unit m

theorem Row8.unit_get (m : Nat) : Row8.unit.get m = UNIT := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Row8.get_ge7 Row8.unit k

theorem one_le_scoreOf_initUnit (q z m : Nat) :
    (1 : ℚ) ≤ scoreOf (initUnitMat q) z m := by
  unfold scoreOf
  split_ifs with hz
  · rw [initUnitMat_length] at hz
    rw [initUnitMat, listGetRow_replicate _ _ hz, Row8.unit_get, div_self unit_pos_q.ne']
  · exact le_rfl

/-- Structural backward recursion `diagMatRev q d = diagMat q (11 - d)`. -/
def diagMatRev (q : Nat) : Nat → List Row8
  | 0 => initLMat q
  | d + 1 => if d = 10 then stepMatDef true q (diagMatRev q d) else stepMatDef false q (diagMatRev q d)

/-- `diagMat q r` for `r = 0..11`: backward DP state before round `r`. -/
def diagMat (q r : Nat) : List Row8 := diagMatRev q (11 - r)

theorem diagMat_11 (q : Nat) : diagMat q 11 = initLMat q := rfl
theorem diagMat_0 (q : Nat) : diagMat q 0 = stepMatDef true q (diagMat q 1) := rfl
theorem diagMat_mid (q r : Nat) (h1 : 1 ≤ r) (h10 : r ≤ 10) :
    diagMat q r = stepMatDef false q (diagMat q (r + 1)) := by
  have hr : 11 - r = (10 - r) + 1 := by omega
  have hne : 10 - r ≠ 10 := by omega
  have hr1 : 11 - (r + 1) = 10 - r := by omega
  unfold diagMat
  rw [hr, hr1, diagMatRev, if_neg hne]

theorem diagMatRev_length (q d : Nat) : (diagMatRev q d).length = min q ZC + 1 := by
  cases d with
  | zero => exact initLMat_length q
  | succ d =>
    unfold diagMatRev; split_ifs
    · exact stepMatDef_length true q _
    · exact stepMatDef_length false q _

theorem diagMat_length (q r : Nat) (_hr : r ≤ 11) : (diagMat q r).length = min q ZC + 1 :=
  diagMatRev_length q (11 - r)

theorem diagMatRev_leUnit (q d : Nat) : ∀ row ∈ diagMatRev q d, row.leUnit := by
  cases d with
  | zero => exact initLMat_leUnit q
  | succ d =>
    unfold diagMatRev; split_ifs
    · exact stepMatDef_leUnit true q _
    · exact stepMatDef_leUnit false q _

theorem diagMat_leUnit (q r : Nat) (_hr : r ≤ 11) : ∀ row ∈ diagMat q r, row.leUnit :=
  diagMatRev_leUnit q (11 - r)

/-- `diagVal q r`: root-projected `2^160`-scaled DP value for suffix `r..11`. -/
def diagVal (q r : Nat) : Nat := rootProjDef q (diagMat q r)

/-- `prefMat q k`: `k` guardless `shapeM` steps from all-`UNIT` (used for prefix `0..k`). -/
def prefMat (q : Nat) : Nat → List Row8
  | 0 => initUnitMat q
  | k + 1 => stepMatDef false q (prefMat q k)

theorem prefMat_length (q k : Nat) : (prefMat q k).length = min q ZC + 1 := by
  cases k with
  | zero => exact initUnitMat_length q
  | succ k => exact stepMatDef_length false q _

theorem prefMat_leUnit (q k : Nat) : ∀ row ∈ prefMat q k, row.leUnit := by
  cases k with
  | zero => exact initUnitMat_leUnit q
  | succ k => exact stepMatDef_leUnit false q _

/-- `prefVal q k`: root-projected `2^160`-scaled DP value for prefix `0..k` (`1` `shape0` + `k` `shapeM`). -/
def prefVal (q k : Nat) : Nat := rootProjDef q (stepMatDef true q (prefMat q k))

/-! ### 5. Fast Pure-`List` Cached Kernel Evaluator (Provably Identical to `stepMatDef`/`rootProjDef`) -/

def listGetListNat : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetListNat as n

def listGetList2Nat : List (List (List Nat)) → Nat → List (List Nat)
  | [], _ => []
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetList2Nat as n

def dotNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotNat as bs

def b16PmfRowFast (n : Nat) : List Nat :=
  let den := 16 ^ n
  (List.range (min n ZC + 1)).map fun k => cdiv (n.choose k * 15 ^ (n - k) * UNIT) den

private def b16TailGo (n den ps k : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 =>
    let ps' := if k ≤ n then ps + n.choose k * 15 ^ (n - k) else ps
    let t := if k < n then cdiv ((den - ps') * UNIT) den else 0
    t :: b16TailGo n den ps' (k + 1) rem

def b16TailRowFast (n : Nat) : List Nat :=
  b16TailGo n (16 ^ n) 0 0 (ZC + 1)

def b16PmfTbl : List (List Nat) := (List.range (Q_CUT + 1)).map b16PmfRowFast
def b16TailTbl : List (List Nat) := (List.range (Q_CUT + 1)).map b16TailRowFast

private def splitRows26 : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, xs => xs.take (ZC + 1) :: splitRows26 r (xs.drop (ZC + 1))

/-- Convert `loc0Arr160`/`locMArr160` into `28` rows of `26` elements for O(1)-depth list lookup. -/
def locRowsFast (is0 : Bool) : List (List Nat) :=
  splitRows26 28 (if is0 then OccLocalData0.loc0Arr160.toList else OccLocalDataM.locMArr160.toList)

def buildKFast (is0 : Bool) (b16P : List (List Nat)) : List (List (List Nat)) :=
  let locRows := locRowsFast is0
  (List.range (ZC + 1)).map fun z =>
    (List.range (min z 6 + 1)).map fun m =>
      let zm := z - m
      let pm := listGetListNat b16P m
      let pzm := listGetListNat b16P zm
      (List.range (z + 1)).map fun j =>
        let lo := j - zm
        let hi := min m j
        let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
          let o := m - v
          let u := zm - (j - v)
          let lrow := listGetListNat locRows (v * (15 - v) / 2 + o)
          acc + listGetNat pm v * listGetNat lrow u * listGetNat pzm (j - v)) 0
        rnd2 s

private def dropRow : Nat → List Row8 → List Row8
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropRow n xs

private def dotRowCol (col : Nat) : List Nat → List Row8 → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, r :: rs => p * r.get col + dotRowCol col ps rs

private def dotRowDiag (k : Nat) : List Nat → List Row8 → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, r :: rs => p * r.get k + dotRowDiag (k + 1) ps rs

private def mkTmpRow (zmax : Nat) (bqz tqz : List Nat) (old : List Row8) (j : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 =>
    let tail := listGetNat tqz (zmax - j) * UNIT
    let s := tail + dotRowCol j bqz (dropRow j old)
    rnd1 s :: mkTmpRow zmax bqz tqz old (j + 1) rem

private def stepZRows (zmax : Nat) (kTbl : List (List (List Nat)))
    (b16P b16T : List (List Nat)) (old : List Row8) (q : Nat) :
    Nat → List (List (List Nat)) → List Row8
  | _, [] => []
  | z, kz :: krest =>
    if z > zmax then []
    else
      let qz := q - z
      let bqz := listGetListNat b16P qz
      let tqz := listGetListNat b16T qz
      let tmp := mkTmpRow zmax bqz tqz old 0 (z + 1)
      let row : Row8 :=
        match kz with
        | [r0] => ⟨rnd1 (dotNat r0 tmp), UNIT, UNIT, UNIT, UNIT, UNIT, UNIT, UNIT⟩
        | [r0, r1] => ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), UNIT, UNIT, UNIT, UNIT, UNIT, UNIT⟩
        | [r0, r1, r2] => ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), rnd1 (dotNat r2 tmp), UNIT, UNIT, UNIT, UNIT, UNIT⟩
        | [r0, r1, r2, r3] => ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), rnd1 (dotNat r2 tmp), rnd1 (dotNat r3 tmp), UNIT, UNIT, UNIT, UNIT⟩
        | [r0, r1, r2, r3, r4] => ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), rnd1 (dotNat r2 tmp), rnd1 (dotNat r3 tmp), rnd1 (dotNat r4 tmp), UNIT, UNIT, UNIT⟩
        | [r0, r1, r2, r3, r4, r5] => ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), rnd1 (dotNat r2 tmp), rnd1 (dotNat r3 tmp), rnd1 (dotNat r4 tmp), rnd1 (dotNat r5 tmp), UNIT, UNIT⟩
        | [r0, r1, r2, r3, r4, r5, r6] =>
          let c7 := if 7 ≤ z then rnd1 (dotNat (listGetListNat b16P z) tmp) else UNIT
          ⟨rnd1 (dotNat r0 tmp), rnd1 (dotNat r1 tmp), rnd1 (dotNat r2 tmp), rnd1 (dotNat r3 tmp),
           rnd1 (dotNat r4 tmp), rnd1 (dotNat r5 tmp), rnd1 (dotNat r6 tmp), c7⟩
        | _ => Row8.unit
      row :: stepZRows zmax kTbl b16P b16T old q (z + 1) krest

def stepMatCached (q : Nat) (kTbl : List (List (List Nat)))
    (b16P b16T : List (List Nat)) (old : List Row8) : List Row8 :=
  stepZRows (min q ZC) kTbl b16P b16T old q 0 kTbl

def rootProjCached (q : Nat) (b16P b16T : List (List Nat)) (mat : List Row8) : Nat :=
  let zmax := min q ZC
  let bq := listGetListNat b16P q
  let tq := listGetListNat b16T q
  rnd1 (listGetNat tq zmax * UNIT + dotRowDiag 0 bq mat)

/-! ### 6. Exact Equivalence Proofs: Cached Runner = Mathematical Spec (`q ≤ Q_CUT`) -/

private theorem listGetListNat_map_range (n : Nat) (f : Nat → List Nat) {i : Nat} (hi : i < n) :
    listGetListNat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetListNat (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]
  simp

private theorem listGetNat_b16PmfRowFast (n k : Nat) (hk : k ≤ min n ZC) :
    listGetNat (b16PmfRowFast n) k = b16Pmf n k := by
  unfold b16PmfRowFast b16Pmf
  exact listGetNat_map_range (min n ZC + 1) _ (by omega)

private theorem b16TailRowFast_get (n t : Nat) (ht : t ≤ ZC) :
    listGetNat (b16TailRowFast n) t = b16Tail n t := by
  have hgo : ∀ (rem k ps : Nat),
      ps = (∑ i ∈ Finset.range k, n.choose i * 15 ^ (n - i)) →
      ∀ j < rem,
        listGetNat (b16TailGo n (16 ^ n) ps k rem) j = b16Tail n (k + j) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ hj; omega
    | succ rem ih =>
      intro k ps hps j hj
      cases j with
      | zero =>
        simp only [b16TailGo, listGetNat, Nat.add_zero, b16Tail]
        by_cases hkn : k < n
        · have hle : k ≤ n := Nat.le_of_lt hkn
          rw [if_pos hle, if_pos hkn, if_pos hkn, hps, Finset.sum_range_succ]
        · rw [if_neg hkn, if_neg hkn]
      | succ j' =>
        simp only [b16TailGo, listGetNat]
        have hps' : (if k ≤ n then ps + n.choose k * 15 ^ (n - k) else ps) =
            ∑ i ∈ Finset.range (k + 1), n.choose i * 15 ^ (n - i) := by
          rw [Finset.sum_range_succ, hps]
          split_ifs with hle
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.add_zero]
        have hres := ih (k + 1) _ hps' j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
  simpa [b16TailRowFast] using hgo (ZC + 1) 0 0 rfl t (by omega)

private theorem listGetNat_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetNat (xs.take n) u = listGetNat xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      cases u with
      | zero => rfl
      | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGetNat_drop (n u : Nat) (xs : List Nat) :
    listGetNat (xs.drop n) u = listGetNat xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [listGetNat]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetNat_splitRows26 (r k u : Nat) (xs : List Nat) (hk : k < r) (hu : u ≤ ZC) :
    listGetNat (listGetListNat (splitRows26 r xs) k) u = listGetNat xs (k * (ZC + 1) + u) := by
  induction r generalizing k xs with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero =>
      simp only [splitRows26, listGetListNat, Nat.zero_mul, Nat.zero_add]
      exact listGetNat_take (ZC + 1) u xs (by omega)
    | succ k' =>
      simp only [splitRows26, listGetListNat]
      rw [ih k' (xs.drop (ZC + 1)) (Nat.lt_of_succ_lt_succ hk), listGetNat_drop]
      congr 1; ring

private theorem listGetNat_toList_eq_getD (arr : Array Nat) (i : Nat) :
    listGetNat arr.toList i = arr.getD i 0 := by
  have hgen : ∀ (l : List Nat) (j : Nat), listGetNat l j = l.getD j 0 := by
    intro l; induction l with
    | nil => intro j; cases j <;> rfl
    | cons a as ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  rw [hgen, Array.getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < arr.size
  · have hlt : i < arr.toList.length := by simpa using hi
    rw [dif_pos hi, List.getElem?_eq_getElem hlt]
    rfl
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [dif_neg hi, List.getElem?_eq_none hge]
    rfl

private theorem locRowsFast_get (is0 : Bool) {v o u : Nat} (hvo : v + o ≤ 6) (hu : u ≤ ZC) :
    listGetNat (listGetListNat (locRowsFast is0) (v * (15 - v) / 2 + o)) u = locGL160 is0 v o u := by
  have hidx : v * (15 - v) / 2 + o < 28 := by
    have hv : v ≤ 6 := by omega
    have ho : o ≤ 6 := by omega
    interval_cases v <;> omega
  cases is0
  · simp only [locRowsFast, locGL160, hvo, hu, and_self, ↓reduceIte, Bool.false_eq_true]
    rw [listGetNat_splitRows26 28 _ u _ hidx hu, listGetNat_toList_eq_getD]
  · simp only [locRowsFast, locGL160, hvo, hu, and_self, ↓reduceIte]
    rw [listGetNat_splitRows26 28 _ u _ hidx hu, listGetNat_toList_eq_getD]

private theorem foldl_add_range' (lo len : Nat) (f : Nat → Nat) :
    (List.range' lo len).foldl (fun acc v => acc + f v) 0 =
      ∑ v ∈ Finset.Ico lo (lo + len), f v := by
  have hgen : ∀ (n start init : Nat),
      (List.range' start n).foldl (fun acc v => acc + f v) init =
        init + ∑ v ∈ Finset.Ico start (start + n), f v := by
    intro n; induction n with
    | zero => intro start init; simp [List.range']
    | succ n ih =>
      intro start init
      rw [List.range'_succ, List.foldl_cons, ih (start + 1) (init + f start)]
      have hico : Finset.Ico start (start + (n + 1)) = insert start (Finset.Ico (start + 1) (start + 1 + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.add_assoc]
  simpa using hgen len lo 0

private theorem listGetList2Nat_map_range (n : Nat) (f : Nat → List (List Nat)) {i : Nat} (hi : i < n) :
    listGetList2Nat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (k : Nat) (hk : k < l.length),
      listGetList2Nat (l.map f) k = f (l[k]'hk) := by
    intro l; induction l with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem buildKFast_entry (is0 : Bool) {z m j : Nat} (hz : z ≤ ZC) (hm : m ≤ min z 6) (hj : j ≤ z) :
    listGetNat (listGetListNat (listGetList2Nat (buildKFast is0 b16PmfTbl) z) m) j = kEntry is0 z m j := by
  have hmz : m ≤ z := hm.trans (min_le_left _ _)
  have hm6 : m ≤ 6 := hm.trans (min_le_right _ _)
  unfold buildKFast
  rw [listGetList2Nat_map_range (ZC + 1) _ (by omega),
      listGetListNat_map_range (min z 6 + 1) _ (by omega),
      listGetNat_map_range (z + 1) _ (by omega)]
  unfold kEntry
  apply congrArg rnd2
  dsimp only
  rw [foldl_add_range']
  have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
      Finset.Icc (j - (z - m)) (min m j) := by
    ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
  rw [hico]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvb := Finset.mem_Icc.mp hv
  have hv1 : j - (z - m) ≤ v := hvb.1
  have hv2 : v ≤ m := hvb.2.trans (min_le_left _ _)
  have hv3 : v ≤ j := hvb.2.trans (min_le_right _ _)
  have hpm : listGetNat (listGetListNat b16PmfTbl m) v = b16Pmf m v := by
    unfold b16PmfTbl
    rw [listGetListNat_map_range (Q_CUT + 1) _ (by unfold ZC Q_CUT at *; omega)]
    exact listGetNat_b16PmfRowFast m v (by unfold ZC at *; omega)
  have hpzm : listGetNat (listGetListNat b16PmfTbl (z - m)) (j - v) = b16Pmf (z - m) (j - v) := by
    unfold b16PmfTbl
    rw [listGetListNat_map_range (Q_CUT + 1) _ (by unfold ZC Q_CUT at *; omega)]
    exact listGetNat_b16PmfRowFast (z - m) (j - v) (by unfold ZC at *; omega)
  have hloc : listGetNat (listGetListNat (locRowsFast is0) (v * (15 - v) / 2 + (m - v)))
      ((z - m) - (j - v)) = locGL160 is0 v (m - v) ((z - m) - (j - v)) :=
    locRowsFast_get is0 (by omega) (by omega)
  rw [hpm, hpzm, hloc]

private theorem dotNat_eq_sum (xs ys : List Nat) (h : xs.length = ys.length) :
    dotNat xs ys = ∑ i ∈ Finset.range xs.length, listGetNat xs i * listGetNat ys i := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [dotNat]
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [dotNat, ih bs h, List.length_cons, Finset.sum_range_succ']
      rw [Nat.add_comm]
      rfl

private theorem dotRowCol_eq_sum (col : Nat) (ps : List Nat) (rs : List Row8) :
    dotRowCol col ps rs =
      ∑ i ∈ Finset.range (min ps.length rs.length), listGetNat ps i * (listGetRow rs i).get col := by
  induction ps generalizing rs with
  | nil => simp [dotRowCol]
  | cons p ps ih =>
    cases rs with
    | nil => simp [dotRowCol]
    | cons r rs =>
      simp only [dotRowCol, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ', ih rs]
      rw [Nat.add_comm]; rfl

private theorem listGetRow_dropRow (k i : Nat) (rs : List Row8) :
    listGetRow (dropRow k rs) i = listGetRow rs (k + i) := by
  induction k generalizing rs with
  | zero => simp [dropRow]
  | succ k ih =>
    cases rs with
    | nil => simp [dropRow, listGetRow]
    | cons r rs =>
      simp only [dropRow, ih rs]
      rw [show k + 1 + i = (k + i) + 1 by omega]; rfl

private theorem dropRow_length (k : Nat) (rs : List Row8) :
    (dropRow k rs).length = rs.length - k := by
  induction k generalizing rs with
  | zero => simp [dropRow]
  | succ k ih =>
    cases rs with
    | nil => simp [dropRow]
    | cons r rs => simp only [dropRow, List.length_cons, ih rs]; omega

private theorem mkTmpRow_eq (q z : Nat) (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    mkTmpRow (min q ZC) (listGetListNat b16PmfTbl (q - z)) (listGetListNat b16TailTbl (q - z))
      old 0 (z + 1) = (List.range (z + 1)).map (fun j => tmpDef q z j old) := by
  have hgen : ∀ (rem j : Nat), j + rem ≤ z + 1 →
      mkTmpRow (min q ZC) (listGetListNat b16PmfTbl (q - z)) (listGetListNat b16TailTbl (q - z))
        old j rem = (List.range' j rem).map (fun i => tmpDef q z i old) := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro j hjr
      simp only [mkTmpRow, List.range'_succ, List.map_cons]
      refine congrArg₂ List.cons ?_ (ih (j + 1) (by omega))
      unfold tmpDef
      apply congrArg rnd1
      have ht : listGetNat (listGetListNat b16TailTbl (q - z)) (min q ZC - j) =
          b16Tail (q - z) (min q ZC - j) := by
        unfold b16TailTbl
        rw [listGetListNat_map_range (Q_CUT + 1) _ (by omega)]
        exact b16TailRowFast_get (q - z) (min q ZC - j) (by omega)
      rw [ht, dotRowCol_eq_sum]
      have hbp : listGetListNat b16PmfTbl (q - z) = b16PmfRowFast (q - z) := by
        unfold b16PmfTbl; exact listGetListNat_map_range (Q_CUT + 1) _ (by omega)
      have hlen_p : (listGetListNat b16PmfTbl (q - z)).length = min (q - z) ZC + 1 := by
        rw [hbp]; simp [b16PmfRowFast]
      have hlen_d : (dropRow j old).length = min q ZC + 1 - j := by
        rw [dropRow_length, hlen]
      have hmin : min (listGetListNat b16PmfTbl (q - z)).length (dropRow j old).length =
          min (q - z) (min q ZC - j) + 1 := by
        rw [hlen_p, hlen_d]; omega
      rw [hmin]
      apply congrArg (b16Tail (q - z) (min q ZC - j) * UNIT + ·)
      refine Finset.sum_congr rfl fun b hb => ?_
      have hblt : b ≤ min (q - z) ZC := by
        have := Finset.mem_range.mp hb; omega
      rw [hbp, listGetNat_b16PmfRowFast (q - z) b hblt, listGetRow_dropRow]
  simpa [List.range_eq_range'] using hgen (z + 1) 0 (by omega)

theorem stepMatCached_eq (is0 : Bool) {q : Nat} (hq : q ≤ Q_CUT)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    stepMatCached q (buildKFast is0 b16PmfTbl) b16PmfTbl b16TailTbl old =
      stepMatDef is0 q old := by
  let zmax := min q ZC
  let kTbl := buildKFast is0 b16PmfTbl
  have hk_len : kTbl.length = ZC + 1 := by simp [kTbl, buildKFast]
  have hgen : ∀ (z : Nat) (krest : List (List (List Nat))),
      z ≤ zmax + 1 →
      krest = (List.range' z (ZC + 1 - z)).map (fun z' => listGetList2Nat kTbl z') →
      stepZRows zmax kTbl b16PmfTbl b16TailTbl old q z krest =
        (List.range' z (zmax + 1 - z)).map fun z' =>
          let cell (m : Nat) : Nat :=
            if m ≤ z' then
              rnd1 (∑ j ∈ Finset.range (z' + 1), kEntry is0 z' m j * tmpDef q z' j old)
            else UNIT
          let c7 :=
            if 7 ≤ z' then
              rnd1 (∑ j ∈ Finset.range (z' + 1), b16Pmf z' j * tmpDef q z' j old)
            else UNIT
          ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ := by
    intro z; induction hrem : (zmax + 1 - z) generalizing z with
    | zero =>
      intro krest hz hk
      have hgt : z > zmax := by omega
      cases krest with
      | nil => simp [stepZRows, List.range']
      | cons _ _ => simp [stepZRows, hgt, List.range']
    | succ rem ih =>
      intro krest hz hk
      have hzz : z ≤ zmax := by omega
      have hzc : z ≤ ZC := by omega
      have hsplit_r : ZC + 1 - z = (ZC - z) + 1 := by omega
      rw [hsplit_r, List.range'_succ, List.map_cons] at hk
      rw [hk, List.range'_succ, List.map_cons]
      unfold stepZRows
      rw [if_neg (by omega : ¬ (z > zmax))]
      refine congrArg₂ List.cons ?_ (ih (z + 1) (by omega) _ (by omega) (by rw [show ZC + 1 - (z + 1) = ZC - z by omega]))
      have htmp := mkTmpRow_eq q z hq hzz hlen
      have hkz : listGetList2Nat kTbl z =
          (List.range (min z 6 + 1)).map (fun m => listGetListNat (listGetList2Nat kTbl z) m) := by
        have hlen_z : (listGetList2Nat kTbl z).length = min z 6 + 1 := by
          unfold kTbl buildKFast
          rw [listGetList2Nat_map_range (ZC + 1) _ (by omega)]
          simp
        have hlist : ∀ (L : List (List Nat)), L = (List.range L.length).map (listGetListNat L) := by
          intro L; induction L with
          | nil => rfl
          | cons a as ihL =>
            rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
            exact congrArg (a :: ·) ihL
        rw [← hlen_z]; exact hlist (listGetList2Nat kTbl z)
      have hdot (m : Nat) (hm : m ≤ min z 6) :
          dotNat (listGetListNat (listGetList2Nat kTbl z) m)
            (mkTmpRow zmax (listGetListNat b16PmfTbl (q - z)) (listGetListNat b16TailTbl (q - z)) old 0 (z + 1)) =
          ∑ j ∈ Finset.range (z + 1), kEntry is0 z m j * tmpDef q z j old := by
        rw [htmp]
        have hlen_m : (listGetListNat (listGetList2Nat kTbl z) m).length = z + 1 := by
          unfold kTbl buildKFast
          rw [listGetList2Nat_map_range (ZC + 1) _ (by omega),
              listGetListNat_map_range (min z 6 + 1) _ (by omega)]
          simp
        rw [dotNat_eq_sum _ _ (by simp [hlen_m]), hlen_m]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjz : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [buildKFast_entry is0 hzc hm hjz, listGetNat_map_range (z + 1) _ (by omega)]
      have hdot7 (h7 : 7 ≤ z) :
          dotNat (listGetListNat b16PmfTbl z)
            (mkTmpRow zmax (listGetListNat b16PmfTbl (q - z)) (listGetListNat b16TailTbl (q - z)) old 0 (z + 1)) =
          ∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old := by
        rw [htmp]
        have hbp : listGetListNat b16PmfTbl z = b16PmfRowFast z := by
          unfold b16PmfTbl; exact listGetListNat_map_range (Q_CUT + 1) _ (by omega)
        have hlen_p : (listGetListNat b16PmfTbl z).length = z + 1 := by
          rw [hbp]; simp [b16PmfRowFast, Nat.min_eq_left hzc]
        rw [dotNat_eq_sum _ _ (by simp [hlen_p]), hlen_p]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjz : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hbp, listGetNat_b16PmfRowFast z j (by omega), listGetNat_map_range (z + 1) _ (by omega)]
      dsimp only
      by_cases h6 : z < 6
      · interval_cases z
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.reduceLeDiff, ↓reduceIte, hdot 0 (by omega)]
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.zero_le, Nat.reduceLeDiff, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega)]
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.zero_le, Nat.reduceLeDiff, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega)]
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.zero_le, Nat.reduceLeDiff, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega), hdot 3 (by omega)]
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.zero_le, Nat.reduceLeDiff, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega), hdot 3 (by omega),
            hdot 4 (by omega)]
        · rw [hkz]; change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
          simp only [Nat.le_refl, Nat.zero_le, Nat.reduceLeDiff, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega), hdot 3 (by omega),
            hdot 4 (by omega), hdot 5 (by omega)]
      · have hm6 : min z 6 = 6 := Nat.min_eq_right (by omega)
        rw [hkz, hm6]
        change Row8.mk _ _ _ _ _ _ _ _ = Row8.mk _ _ _ _ _ _ _ _
        have h0 : 0 ≤ z := by omega
        have h1 : 1 ≤ z := by omega
        have h2 : 2 ≤ z := by omega
        have h3 : 3 ≤ z := by omega
        have h4 : 4 ≤ z := by omega
        have h5 : 5 ≤ z := by omega
        have h6' : 6 ≤ z := by omega
        by_cases h7 : 7 ≤ z
        · simp only [h0, h1, h2, h3, h4, h5, h6', h7, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega), hdot 3 (by omega),
            hdot 4 (by omega), hdot 5 (by omega), hdot 6 (by omega), hdot7 h7]
        · simp only [h0, h1, h2, h3, h4, h5, h6', h7, ↓reduceIte,
            hdot 0 (by omega), hdot 1 (by omega), hdot 2 (by omega), hdot 3 (by omega),
            hdot 4 (by omega), hdot 5 (by omega), hdot 6 (by omega)]
  have hk_all : kTbl = (List.range' 0 (ZC + 1)).map (fun z' => listGetList2Nat kTbl z') := by
    have hlist : ∀ (L : List (List (List Nat))), L = (List.range L.length).map (listGetList2Nat L) := by
      intro L; induction L with
      | nil => rfl
      | cons a as ihL =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        exact congrArg (a :: ·) ihL
    rw [← List.range_eq_range', ← hk_len]
    exact hlist kTbl
  simpa [stepMatCached, stepMatDef, List.range_eq_range', zmax] using
    hgen 0 kTbl (by omega) hk_all

theorem rootProjCached_eq {q : Nat} (hq : q ≤ Q_CUT)
    {mat : List Row8} (hlen : mat.length = min q ZC + 1) :
    rootProjCached q b16PmfTbl b16TailTbl mat = rootProjDef q mat := by
  unfold rootProjCached rootProjDef
  apply congrArg rnd1
  have ht : listGetNat (listGetListNat b16TailTbl q) (min q ZC) = b16Tail q (min q ZC) := by
    unfold b16TailTbl
    rw [listGetListNat_map_range (Q_CUT + 1) _ (by omega)]
    exact b16TailRowFast_get q (min q ZC) (by omega)
  rw [ht]
  apply congrArg (b16Tail q (min q ZC) * UNIT + ·)
  have hdiag : ∀ (k : Nat) (ps : List Nat) (rs : List Row8),
      dotRowDiag k ps rs =
        ∑ i ∈ Finset.range (min ps.length rs.length), listGetNat ps i * (listGetRow rs i).get (k + i) := by
    intro k ps; induction ps generalizing k with
    | nil => intro rs; simp [dotRowDiag]
    | cons p ps ih =>
      intro rs; cases rs with
      | nil => simp [dotRowDiag]
      | cons r rs =>
        simp only [dotRowDiag, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ', ih (k + 1) rs]
        rw [Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show k + 1 + i = k + (i + 1) by omega]; rfl
  rw [hdiag]
  have hbp : listGetListNat b16PmfTbl q = b16PmfRowFast q := by
    unfold b16PmfTbl; exact listGetListNat_map_range (Q_CUT + 1) _ (by omega)
  have hlen_p : (listGetListNat b16PmfTbl q).length = min q ZC + 1 := by
    rw [hbp]; simp [b16PmfRowFast]
  rw [hlen_p, hlen, min_self]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzm : z ≤ min q ZC := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  rw [hbp, listGetNat_b16PmfRowFast q z hzm, Nat.zero_add]

/-! ### 7. Cached Batch Runners (`runMainCached`, `runPrefCached`) -/

/-- Compute `(diag0, diag4, diag5, diag6, diag7, diag8, diag9, diag10)` for a given `q` in ONE pass. -/
def runMainCached (q : Nat) (k0 km : List (List (List Nat)))
    (b16P b16T : List (List Nat)) : List Nat :=
  let m11 := initLMat q
  let m10 := stepMatCached q km b16P b16T m11
  let d10 := rootProjCached q b16P b16T m10
  let m9  := stepMatCached q km b16P b16T m10
  let d9  := rootProjCached q b16P b16T m9
  let m8  := stepMatCached q km b16P b16T m9
  let d8  := rootProjCached q b16P b16T m8
  let m7  := stepMatCached q km b16P b16T m8
  let d7  := rootProjCached q b16P b16T m7
  let m6  := stepMatCached q km b16P b16T m7
  let d6  := rootProjCached q b16P b16T m6
  let m5  := stepMatCached q km b16P b16T m6
  let d5  := rootProjCached q b16P b16T m5
  let m4  := stepMatCached q km b16P b16T m5
  let d4  := rootProjCached q b16P b16T m4
  let m3  := stepMatCached q km b16P b16T m4
  let m2  := stepMatCached q km b16P b16T m3
  let m1  := stepMatCached q km b16P b16T m2
  let m0  := stepMatCached q k0 b16P b16T m1
  let d0  := rootProjCached q b16P b16T m0
  [d0, d4, d5, d6, d7, d8, d9, d10]

theorem runMainCached_eq {q : Nat} (hq : q ≤ Q_CUT) :
    runMainCached q (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      [diagVal q 0, diagVal q 4, diagVal q 5, diagVal q 6,
       diagVal q 7, diagVal q 8, diagVal q 9, diagVal q 10] := by
  unfold runMainCached diagVal
  have hm11 : initLMat q = diagMat q 11 := rfl
  have hm10 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 11) = diagMat q 10 := by
    rw [stepMatCached_eq false hq (diagMat_length q 11 (by omega)), diagMat_mid q 10 (by omega) (by omega)]
  have hm9 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 10) = diagMat q 9 := by
    rw [stepMatCached_eq false hq (diagMat_length q 10 (by omega)), diagMat_mid q 9 (by omega) (by omega)]
  have hm8 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 9) = diagMat q 8 := by
    rw [stepMatCached_eq false hq (diagMat_length q 9 (by omega)), diagMat_mid q 8 (by omega) (by omega)]
  have hm7 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 8) = diagMat q 7 := by
    rw [stepMatCached_eq false hq (diagMat_length q 8 (by omega)), diagMat_mid q 7 (by omega) (by omega)]
  have hm6 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 7) = diagMat q 6 := by
    rw [stepMatCached_eq false hq (diagMat_length q 7 (by omega)), diagMat_mid q 6 (by omega) (by omega)]
  have hm5 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 6) = diagMat q 5 := by
    rw [stepMatCached_eq false hq (diagMat_length q 6 (by omega)), diagMat_mid q 5 (by omega) (by omega)]
  have hm4 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 5) = diagMat q 4 := by
    rw [stepMatCached_eq false hq (diagMat_length q 5 (by omega)), diagMat_mid q 4 (by omega) (by omega)]
  have hm3 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 4) = diagMat q 3 := by
    rw [stepMatCached_eq false hq (diagMat_length q 4 (by omega)), diagMat_mid q 3 (by omega) (by omega)]
  have hm2 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 3) = diagMat q 2 := by
    rw [stepMatCached_eq false hq (diagMat_length q 3 (by omega)), diagMat_mid q 2 (by omega) (by omega)]
  have hm1 : stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 2) = diagMat q 1 := by
    rw [stepMatCached_eq false hq (diagMat_length q 2 (by omega)), diagMat_mid q 1 (by omega) (by omega)]
  have hm0 : stepMatCached q (buildKFast true b16PmfTbl) b16PmfTbl b16TailTbl (diagMat q 1) = diagMat q 0 := by
    rw [stepMatCached_eq true hq (diagMat_length q 1 (by omega)), diagMat_0]
  dsimp only
  rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  rw [rootProjCached_eq hq (diagMat_length q 10 (by omega)),
      rootProjCached_eq hq (diagMat_length q 9 (by omega)),
      rootProjCached_eq hq (diagMat_length q 8 (by omega)),
      rootProjCached_eq hq (diagMat_length q 7 (by omega)),
      rootProjCached_eq hq (diagMat_length q 6 (by omega)),
      rootProjCached_eq hq (diagMat_length q 5 (by omega)),
      rootProjCached_eq hq (diagMat_length q 4 (by omega)),
      rootProjCached_eq hq (diagMat_length q 0 (by omega))]

/-- Compute `[prefVal q 2, prefVal q 3, prefVal q 4, prefVal q 5, prefVal q 6]` in ONE pass. -/
def runPrefCached (q : Nat) (k0 km : List (List (List Nat)))
    (b16P b16T : List (List Nat)) : List Nat :=
  let p0 := initUnitMat q
  let p1 := stepMatCached q km b16P b16T p0
  let p2 := stepMatCached q km b16P b16T p1
  let v2 := rootProjCached q b16P b16T (stepMatCached q k0 b16P b16T p2)
  let p3 := stepMatCached q km b16P b16T p2
  let v3 := rootProjCached q b16P b16T (stepMatCached q k0 b16P b16T p3)
  let p4 := stepMatCached q km b16P b16T p3
  let v4 := rootProjCached q b16P b16T (stepMatCached q k0 b16P b16T p4)
  let p5 := stepMatCached q km b16P b16T p4
  let v5 := rootProjCached q b16P b16T (stepMatCached q k0 b16P b16T p5)
  let p6 := stepMatCached q km b16P b16T p5
  let v6 := rootProjCached q b16P b16T (stepMatCached q k0 b16P b16T p6)
  [v2, v3, v4, v5, v6]

theorem runPrefCached_eq {q : Nat} (hq : q ≤ Q_CUT) :
    runPrefCached q (buildKFast true b16PmfTbl) (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl =
      [prefVal q 2, prefVal q 3, prefVal q 4, prefVal q 5, prefVal q 6] := by
  unfold runPrefCached prefVal
  have hp0 : initUnitMat q = prefMat q 0 := rfl
  have hps : ∀ k, stepMatCached q (buildKFast false b16PmfTbl) b16PmfTbl b16TailTbl (prefMat q k) = prefMat q (k + 1) :=
    fun k => stepMatCached_eq false hq (prefMat_length q k)
  have hpk : ∀ k, rootProjCached q b16PmfTbl b16TailTbl
      (stepMatCached q (buildKFast true b16PmfTbl) b16PmfTbl b16TailTbl (prefMat q k)) =
      rootProjDef q (stepMatDef true q (prefMat q k)) := fun k => by
    rw [stepMatCached_eq true hq (prefMat_length q k),
        rootProjCached_eq hq (stepMatDef_length true q _)]
  dsimp only
  rw [hp0, hps 0, hps 1, hps 2, hps 3, hps 4, hps 5, hpk 2, hpk 3, hpk 4, hpk 5, hpk 6]

end ShrincsGolfCandidate.M167_2832.OccDP
