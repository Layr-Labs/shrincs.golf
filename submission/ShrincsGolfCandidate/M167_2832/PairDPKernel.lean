import ShrincsGolfCandidate.M167_2832.PairDPLocalData
import ShrincsGolfCandidate.M167_2832.PairDPLocalABData
import ShrincsGolfCandidate.M167_2832.OccDP

/-!
# `M167_2832` (`B_7884_E10`) Factored 3-State 2D PairDP Kernel & Cached Evaluator (`PairDPKernel.lean`)

Implements the `2^256`-scaled 3-state 2D PairDP for `q = 1..17` (`MCAP = 7`):
1. Exact `2^256` rounding (`pRnd1`), structural `ceilSqrt512` (`le_ceilSqrt512_sq`), pure-`ℚ`
   Cauchy-Schwarz rounding lemma (`rat_cs_pair_le`), exact `b16Exact`/`m16Exact` (`16^17 | 2^256`),
   and trinomial Vandermonde identity `multinom16Q_vandermonde`.
2. Local 1-target & 2-target transition kernels `k1Entry`, `k2Entry`, exact 14-leaf `NePair`-averaged
   kernels `k1ABEntry`, `k2ABEntry`, `sqLocM2`, and `sqSEntry`.
3. Clean functional 3-state DP specification `PairState` (`vs`, `v1`, `v2`), 1-step binomial/trinomial
   expectation layers (`esStep`, `e1Step`, `e2Step`), `stepPairDef`, `stepPair0Def`, `rootProjPairDef`,
   and `pairDPVal q`.
4. Fast structural-list cached evaluator `runPairCached` (precomputed closed tables, contiguous
   `stepTri` / `axpy` `E2` sweeps, shared `ts1`/`T_I`/`T_II` across `m1`) plus exact equivalence proof
   `runPairCached_eq : ∀ q ≤ Q_PAIR, runPairCached q pairTables = pairDPVal q`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPKernel

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalABData
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv cdiv_le_rat binom16Q binom16Q_nonneg
  sum_binom16Q_eq_one binom16Q_vandermonde)
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ### 1. Exact `2^256` Rounding, `ceilSqrt512`, `b16Exact`, `m16Exact`, and `capPigeon` -/

def pRnd1 (x : Nat) : Nat := min PUNIT (cdiv x PUNIT)

theorem pUnit_pos_nat : 0 < PUNIT := by unfold PUNIT PBITS; positivity
theorem pUnit_pos_q : (0 : ℚ) < (PUNIT : ℚ) := by exact_mod_cast pUnit_pos_nat
theorem pRnd1_le_unit (x : Nat) : pRnd1 x ≤ PUNIT := Nat.min_le_left _ _

theorem cdiv_le_of_le_mul {x d m : Nat} (hd : 0 < d) (h : x ≤ m * d) : cdiv x d ≤ m := by
  unfold cdiv
  rw [Nat.div_le_iff_le_mul_add_pred hd, Nat.mul_comm d m]
  omega

theorem min_one_le_pRnd1 (x : Nat) :
    min (1 : ℚ) ((x : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) ≤ (pRnd1 x : ℚ) / (PUNIT : ℚ) := by
  unfold pRnd1
  rcases le_total PUNIT (cdiv x PUNIT) with h | h
  · rw [min_eq_left h, div_self pUnit_pos_q.ne']; exact min_le_left _ _
  · rw [min_eq_right h]
    refine le_trans (min_le_right _ _) ?_
    have hc := cdiv_le_rat x PUNIT pUnit_pos_nat
    have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
    simpa [div_div] using hdiv

/-- Structural upper-bound initial guess for `√n` (`n ≤ 2^512`), zero `WellFounded.fix`. -/
def initGuess512 (n : Nat) : Nat :=
  let (x, s) := if n >>> 256 ≠ 0 then (n >>> 256, 128) else (n, 0)
  let (x, s) := if x >>> 128 ≠ 0 then (x >>> 128, s + 64) else (x, s)
  let (x, s) := if x >>> 64 ≠ 0 then (x >>> 64, s + 32) else (x, s)
  let (x, s) := if x >>> 32 ≠ 0 then (x >>> 32, s + 16) else (x, s)
  let (x, s) := if x >>> 16 ≠ 0 then (x >>> 16, s + 8) else (x, s)
  let (x, s) := if x >>> 8 ≠ 0 then (x >>> 8, s + 4) else (x, s)
  let (x, s) := if x >>> 4 ≠ 0 then (x >>> 4, s + 2) else (x, s)
  let s := if x >>> 2 ≠ 0 then s + 1 else s
  1 <<< (s + 2)

def newtonStep (n x : Nat) : Nat :=
  if x = 0 then 0 else (x + n / x) / 2

def newtonIter (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => newtonIter n k (newtonStep n x)

def ceilSqrt512 (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let x := newtonIter n 10 (initGuess512 n)
    if n ≤ (x - 1) * (x - 1) then x - 1
    else if n ≤ x * x then x
    else if n ≤ (x + 1) * (x + 1) then x + 1
    else n

theorem le_ceilSqrt512_sq (n : Nat) : n ≤ ceilSqrt512 n * ceilSqrt512 n := by
  unfold ceilSqrt512
  dsimp only
  split_ifs with h0 h1 h2 h3
  · subst h0; decide
  · exact h1
  · exact h2
  · exact h3
  · exact Nat.le_mul_self n

theorem le_min_unit_ceilSqrt512_sq {a : Nat} (ha : a ≤ PUNIT) :
    a * PUNIT ≤ min PUNIT (ceilSqrt512 (a * PUNIT)) * min PUNIT (ceilSqrt512 (a * PUNIT)) := by
  rcases le_total PUNIT (ceilSqrt512 (a * PUNIT)) with h | h
  · rw [min_eq_left h]
    exact Nat.mul_le_mul_right PUNIT ha
  · rw [min_eq_right h]
    exact le_ceilSqrt512_sq (a * PUNIT)

/-- Pure-`ℚ` Cauchy-Schwarz rounding lemma (no `Real.sqrt` required!). -/
theorem rat_cs_pair_le {E : ℚ} {A B : Nat} (hE0 : 0 ≤ E) (hA : A ≤ PUNIT) (hB : B ≤ PUNIT)
    (hsq : E ^ 2 ≤ ((A : ℚ) / (PUNIT : ℚ)) * ((B : ℚ) / (PUNIT : ℚ))) :
    E ≤ (pRnd1 (min PUNIT (ceilSqrt512 (A * PUNIT)) * min PUNIT (ceilSqrt512 (B * PUNIT))) : ℚ) /
      (PUNIT : ℚ) := by
  set sA := min PUNIT (ceilSqrt512 (A * PUNIT))
  set sB := min PUNIT (ceilSqrt512 (B * PUNIT))
  have h1 : E ≤ 1 := by
    have hA1 : (A : ℚ) / (PUNIT : ℚ) ≤ 1 := (div_le_one pUnit_pos_q).mpr (by exact_mod_cast hA)
    have hB1 : (B : ℚ) / (PUNIT : ℚ) ≤ 1 := (div_le_one pUnit_pos_q).mpr (by exact_mod_cast hB)
    have hEsq1 : E ^ 2 ≤ 1 := hsq.trans (by nlinarith [div_nonneg (Nat.cast_nonneg B) pUnit_pos_q.le])
    nlinarith
  have h2 : E ≤ ((sA * sB : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by
    have hsA : ((A * PUNIT : Nat) : ℚ) ≤ (sA : ℚ) * (sA : ℚ) := by
      exact_mod_cast le_min_unit_ceilSqrt512_sq hA
    have hsB : ((B * PUNIT : Nat) : ℚ) ≤ (sB : ℚ) * (sB : ℚ) := by
      exact_mod_cast le_min_unit_ceilSqrt512_sq hB
    have hPpos : (0 : ℚ) < (PUNIT : ℚ) := pUnit_pos_q
    have hRnn : (0 : ℚ) ≤ ((sA * sB : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) := by positivity
    have hAB_le : ((A : ℚ) / (PUNIT : ℚ)) * ((B : ℚ) / (PUNIT : ℚ)) ≤
        (((sA * sB : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) ^ 2 := by
      rw [div_pow, div_mul_div_comm]
      have hden_pos : (0 : ℚ) < ((PUNIT : ℚ) * (PUNIT : ℚ)) ^ 2 :=
        pow_pos (mul_pos hPpos hPpos) 2
      have hmul := mul_le_mul hsA hsB (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [Nat.cast_mul, Nat.cast_mul] at hmul
      have hLHS : (A : ℚ) * (B : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ)) =
          ((A : ℚ) * (PUNIT : ℚ) * ((B : ℚ) * (PUNIT : ℚ))) / ((PUNIT : ℚ) * (PUNIT : ℚ)) ^ 2 := by
        field_simp [hPpos.ne']
      rw [hLHS]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc (A : ℚ) * (PUNIT : ℚ) * ((B : ℚ) * (PUNIT : ℚ))
          ≤ (sA : ℚ) * (sA : ℚ) * ((sB : ℚ) * (sB : ℚ)) := hmul
        _ = ((sA * sB : Nat) : ℚ) ^ 2 := by push_cast; ring
    have hEsqR : E ^ 2 ≤ (((sA * sB : Nat) : ℚ) / ((PUNIT : ℚ) * (PUNIT : ℚ))) ^ 2 := hsq.trans hAB_le
    nlinarith
  exact (le_min h1 h2).trans (min_one_le_pRnd1 (sA * sB))

/-- Exact `2^256`-scaled `Bin(n, 1/16)` PMF (zero rounding error for `n ≤ 17` since `16^17 | 2^256`). -/
def b16Exact (n k : Nat) : Nat :=
  n.choose k * 15 ^ (n - k) * 2 ^ (PBITS - 4 * n)

/-- Exact rational trinomial `(1/16, 1/16, 14/16)` PMF. -/
def multinom16Q (n a b : Nat) : ℚ :=
  ((n.choose a * (n - a).choose b * 14 ^ (n - a - b) : Nat) : ℚ) / (16 : ℚ) ^ n

/-- Exact `2^256`-scaled trinomial `(1/16, 1/16, 14/16)` PMF (zero rounding error for `n ≤ 17`). -/
def m16Exact (n a b : Nat) : Nat :=
  n.choose a * (n - a).choose b * 14 ^ (n - a - b) * 2 ^ (PBITS - 4 * n)

theorem multinom16Q_nonneg (n a b : Nat) : 0 ≤ multinom16Q n a b := by
  unfold multinom16Q; positivity

theorem sum_multinom16_nat (n : Nat) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1),
      n.choose a * (n - a).choose b * 14 ^ (n - a - b) = 16 ^ n := by
  have h1 (a : Nat) :
      ∑ b ∈ Finset.range (n - a + 1), n.choose a * (n - a).choose b * 14 ^ (n - a - b) =
        n.choose a * 15 ^ (n - a) := by
    have hp := add_pow (1 : Nat) 14 (n - a)
    simp only [one_pow, one_mul, Nat.cast_id, show (1 : Nat) + 14 = 15 from rfl] at hp
    calc ∑ b ∈ Finset.range (n - a + 1), n.choose a * (n - a).choose b * 14 ^ (n - a - b)
        = n.choose a * ∑ b ∈ Finset.range (n - a + 1), 14 ^ (n - a - b) * (n - a).choose b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = n.choose a * 15 ^ (n - a) := by rw [← hp]
  simp_rw [h1]
  have hp2 := add_pow (1 : Nat) 15 n
  simp only [one_pow, one_mul, Nat.cast_id, show (1 : Nat) + 15 = 16 from rfl] at hp2
  rw [hp2]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_multinom16Q_eq_one (n : Nat) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), multinom16Q n a b = 1 := by
  unfold multinom16Q
  simp_rw [← Finset.sum_div, ← Nat.cast_sum]
  rw [sum_multinom16_nat]
  have hpos : (16 : ℚ) ^ n ≠ 0 := by positivity
  exact_mod_cast div_self hpos

theorem b16Exact_eq {n : Nat} (hn : n ≤ Q_PAIR) (k : Nat) :
    (b16Exact n k : ℚ) / (PUNIT : ℚ) = binom16Q n k := by
  unfold b16Exact binom16Q PUNIT PBITS
  have hle : 4 * n ≤ 256 := by unfold Q_PAIR at hn; omega
  have hpow : (2 ^ 256 : Nat) = 16 ^ n * 2 ^ (256 - 4 * n) := by
    have h16 : (16 : Nat) ^ n = 2 ^ (4 * n) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
    rw [h16, ← pow_add, show 4 * n + (256 - 4 * n) = 256 by omega]
  rw [hpow]
  push_cast
  have hne : (2 : ℚ) ^ (256 - 4 * n) ≠ 0 := by positivity
  have hne16 : (16 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hne, hne16]

theorem m16Exact_eq {n : Nat} (hn : n ≤ Q_PAIR) (a b : Nat) :
    (m16Exact n a b : ℚ) / (PUNIT : ℚ) = multinom16Q n a b := by
  unfold m16Exact multinom16Q PUNIT PBITS
  have hle : 4 * n ≤ 256 := by unfold Q_PAIR at hn; omega
  have hpow : (2 ^ 256 : Nat) = 16 ^ n * 2 ^ (256 - 4 * n) := by
    have h16 : (16 : Nat) ^ n = 2 ^ (4 * n) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
    rw [h16, ← pow_add, show 4 * n + (256 - 4 * n) = 256 by omega]
  rw [hpow]
  push_cast
  have hne : (2 : ℚ) ^ (256 - 4 * n) ≠ 0 := by positivity
  have hne16 : (16 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hne, hne16]

theorem b16Exact_le_unit {n : Nat} (hn : n ≤ Q_PAIR) (k : Nat) : b16Exact n k ≤ PUNIT := by
  have hq : (b16Exact n k : ℚ) / (PUNIT : ℚ) ≤ 1 := by
    rw [b16Exact_eq hn]
    by_cases hk : k ≤ n
    · calc binom16Q n k ≤ ∑ j ∈ Finset.range (n + 1), binom16Q n j :=
            Finset.single_le_sum (fun _ _ => binom16Q_nonneg _ _) (Finset.mem_range.mpr (by omega))
        _ = 1 := sum_binom16Q_eq_one n
    · unfold binom16Q; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hle : (b16Exact n k : ℚ) ≤ (PUNIT : ℚ) := (div_le_one pUnit_pos_q).mp hq
  exact_mod_cast hle

theorem m16Exact_le_unit {n : Nat} (hn : n ≤ Q_PAIR) (a b : Nat) : m16Exact n a b ≤ PUNIT := by
  have hq : (m16Exact n a b : ℚ) / (PUNIT : ℚ) ≤ 1 := by
    rw [m16Exact_eq hn]
    by_cases hab : a + b ≤ n
    · have ha : a ≤ n := by omega
      have hb : b ≤ n - a := by omega
      calc multinom16Q n a b
          ≤ ∑ b' ∈ Finset.range (n - a + 1), multinom16Q n a b' :=
            Finset.single_le_sum (fun _ _ => multinom16Q_nonneg _ _ _) (Finset.mem_range.mpr (by omega))
        _ ≤ ∑ a' ∈ Finset.range (n + 1), ∑ b' ∈ Finset.range (n - a' + 1), multinom16Q n a' b' :=
            Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun _ _ => multinom16Q_nonneg _ _ _)
              (Finset.mem_range.mpr (by omega))
        _ = 1 := sum_multinom16Q_eq_one n
    · unfold multinom16Q
      by_cases ha : a ≤ n
      · rw [Nat.choose_eq_zero_of_lt (show n - a < b by omega)]; simp
      · rw [Nat.choose_eq_zero_of_lt (show n < a by omega)]; simp
  have hle : (m16Exact n a b : ℚ) ≤ (PUNIT : ℚ) := (div_le_one pUnit_pos_q).mp hq
  exact_mod_cast hle

theorem multinom16Q_vandermonde (n1 n2 a b : Nat) (hab : a + b ≤ n1 + n2) :
    ∑ v ∈ Finset.range (min n1 a + 1), ∑ bo ∈ Finset.range (min (n1 - v) b + 1),
      multinom16Q n1 v bo * multinom16Q n2 (a - v) (b - bo) =
    multinom16Q (n1 + n2) a b := by
  have h16 : (16 : ℚ) ^ n1 * (16 : ℚ) ^ n2 = (16 : ℚ) ^ (n1 + n2) := (pow_add _ _ _).symm
  have hterm (v bo : Nat) (hv : v ≤ min n1 a) (hbo : bo ≤ min (n1 - v) b) :
      multinom16Q n1 v bo * multinom16Q n2 (a - v) (b - bo) =
        ((n1.choose v * (n1 - v).choose bo * n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) *
          14 ^ (n1 + n2 - a - b) : Nat) : ℚ) / (16 : ℚ) ^ (n1 + n2) := by
    unfold multinom16Q
    rw [div_mul_div_comm, h16]
    by_cases hle : (a - v) + (b - bo) ≤ n2
    · congr 1
      have hexp : (n1 - v - bo) + (n2 - (a - v) - (b - bo)) = n1 + n2 - a - b := by omega
      push_cast; rw [← hexp, pow_add]; ring
    · have hz : n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) = 0 := by
        by_cases ha : a - v ≤ n2
        · rw [Nat.choose_eq_zero_of_lt (show n2 - (a - v) < b - bo by omega), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (show n2 < a - v by omega), zero_mul]
      have hL : n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) * 14 ^ (n2 - (a - v) - (b - bo)) = 0 := by
        rw [hz, zero_mul]
      have hR : n1.choose v * (n1 - v).choose bo * n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) *
          14 ^ (n1 + n2 - a - b) = 0 := by
        calc _ = n1.choose v * (n1 - v).choose bo *
              (n2.choose (a - v) * (n2 - (a - v)).choose (b - bo)) * 14 ^ (n1 + n2 - a - b) := by ring
          _ = 0 := by rw [hz]; ring
      rw [hL, hR]; simp
  rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun bo hbo =>
        hterm v bo (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hbo))]
  simp_rw [← Finset.sum_div, ← Nat.cast_sum]
  unfold multinom16Q
  congr 1; norm_cast
  have hsum_nat :
      ∑ v ∈ Finset.range (min n1 a + 1), ∑ bo ∈ Finset.range (min (n1 - v) b + 1),
        n1.choose v * (n1 - v).choose bo * n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) =
      (n1 + n2).choose a * (n1 + n2 - a).choose b := by
    have hinner (v : Nat) (hv : v ≤ min n1 a) :
        ∑ bo ∈ Finset.range (min (n1 - v) b + 1),
          n1.choose v * (n1 - v).choose bo * n2.choose (a - v) * (n2 - (a - v)).choose (b - bo) =
        n1.choose v * n2.choose (a - v) * (n1 + n2 - a).choose b := by
      by_cases hau : a - v ≤ n2
      · have hsub : ∑ bo ∈ Finset.range (min (n1 - v) b + 1),
            (n1 - v).choose bo * (n2 - (a - v)).choose (b - bo) =
          ∑ bo ∈ Finset.range (b + 1), (n1 - v).choose bo * (n2 - (a - v)).choose (b - bo) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun bo hbo hni => ?_
          have hgt : n1 - v < bo := by
            have := Finset.mem_range.mp hbo
            have : ¬ bo < min (n1 - v) b + 1 := fun h => hni (Finset.mem_range.mpr h)
            omega
          rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
        have hvand : ∑ bo ∈ Finset.range (b + 1), (n1 - v).choose bo * (n2 - (a - v)).choose (b - bo) =
            (n1 + n2 - a).choose b := by
          rw [show n1 + n2 - a = (n1 - v) + (n2 - (a - v)) by omega, Nat.add_choose_eq,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (n1 - v).choose x * (n2 - (a - v)).choose y)]
        calc ∑ bo ∈ Finset.range (min (n1 - v) b + 1),
              n1.choose v * (n1 - v).choose bo * n2.choose (a - v) * (n2 - (a - v)).choose (b - bo)
            = n1.choose v * n2.choose (a - v) *
                ∑ bo ∈ Finset.range (min (n1 - v) b + 1), (n1 - v).choose bo * (n2 - (a - v)).choose (b - bo) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bo _ => by ring
          _ = n1.choose v * n2.choose (a - v) * (n1 + n2 - a).choose b := by rw [hsub, hvand]
      · rw [Nat.choose_eq_zero_of_lt (show n2 < a - v by omega)]
        simp
    rw [Finset.sum_congr rfl fun v hv => hinner v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))]
    rw [← Finset.sum_mul]
    congr 1
    have hsub : ∑ v ∈ Finset.range (min n1 a + 1), n1.choose v * n2.choose (a - v) =
        ∑ v ∈ Finset.range (a + 1), n1.choose v * n2.choose (a - v) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun v hv hni => ?_
      have hgt : n1 < v := by
        have := Finset.mem_range.mp hv
        have : ¬ v < min n1 a + 1 := fun h => hni (Finset.mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    rw [hsub, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => n1.choose x * n2.choose y)]
  simp_rw [← Finset.sum_mul]
  rw [hsum_nat]

/-- Integer-floor Pigeonhole cap for off-diagonal `(l₁ ≠ l₂)` transition weight (retained for compatibility). -/
def capPigeon (z a b val : Nat) : Nat :=
  let pm := m16Exact z a b
  if b = 0 then min pm val
  else
    let t := (z - a) / b
    if 15 ≤ t then min pm val
    else min pm (cdiv (t * val) 15)

theorem capPigeon_le_unit {z : Nat} (hz : z ≤ Q_PAIR) (a b val : Nat) :
    capPigeon z a b val ≤ PUNIT := by
  unfold capPigeon
  dsimp only
  split_ifs <;> exact (Nat.min_le_left _ _).trans (m16Exact_le_unit hz a b)

theorem capPigeon_sound {z a b val : Nat} (hz : z ≤ Q_PAIR) {x : ℚ}
    (hpm : x ≤ multinom16Q z a b) (hval : x ≤ (val : ℚ) / (PUNIT : ℚ))
    (hpig : 0 < b → x ≤ (((z - a) / b : Nat) : ℚ) / 15 * ((val : ℚ) / (PUNIT : ℚ))) :
    x ≤ (capPigeon z a b val : ℚ) / (PUNIT : ℚ) := by
  unfold capPigeon
  dsimp only
  have hpm' : x ≤ (m16Exact z a b : ℚ) / (PUNIT : ℚ) := by rwa [m16Exact_eq hz]
  split_ifs with hb ht
  · rcases le_total (m16Exact z a b) val with h | h
    · rw [min_eq_left h]; exact hpm'
    · rw [min_eq_right h]; exact hval
  · rcases le_total (m16Exact z a b) val with h | h
    · rw [min_eq_left h]; exact hpm'
    · rw [min_eq_right h]; exact hval
  · rcases le_total (m16Exact z a b) (cdiv ((z - a) / b * val) 15) with h | h
    · rw [min_eq_left h]; exact hpm'
    · rw [min_eq_right h]
      have hp := hpig (Nat.pos_of_ne_zero hb)
      have hc := cdiv_le_rat ((z - a) / b * val) 15 (by decide)
      have hdiv := div_le_div_of_nonneg_right hc pUnit_pos_q.le
      refine hp.trans (le_trans (le_of_eq ?_) hdiv)
      push_cast; ring

/-! ### 2. Local Transition Kernels `k1Entry`, `k2Entry`, `sqLocM2`, `sqSEntry` -/

def k1Entry (is0 : Bool) (z m j : Nat) : Nat :=
  if MCAP ≤ m then b16Exact z j
  else
    let zm := z - m
    let s := ∑ v ∈ Finset.Icc (j - zm) (min m j),
      m.choose v * zm.choose (j - v) * 15 ^ (z - j) * loc1GL256 is0 v (m - v) (zm - (j - v))
    min (b16Exact z j) (cdiv s (16 ^ z))

def k2Entry (is0 : Bool) (z m j : Nat) : Nat :=
  if MCAP ≤ m then b16Exact z j
  else
    let zm := z - m
    let s := ∑ v ∈ Finset.Icc (j - zm) (min m j),
      m.choose v * zm.choose (j - v) * 15 ^ (z - j) * loc2GL256 is0 v (m - v) (zm - (j - v))
    min (b16Exact z j) (cdiv s (16 ^ z))

theorem k1Entry_le_b16 (is0 : Bool) (z m j : Nat) : k1Entry is0 z m j ≤ b16Exact z j := by
  unfold k1Entry; split_ifs; exact le_rfl; exact Nat.min_le_left _ _

theorem k2Entry_le_b16 (is0 : Bool) (z m j : Nat) : k2Entry is0 z m j ≤ b16Exact z j := by
  unfold k2Entry; split_ifs; exact le_rfl; exact Nat.min_le_left _ _

theorem k1Entry_le_unit (is0 : Bool) {z : Nat} (hz : z ≤ Q_PAIR) (m j : Nat) :
    k1Entry is0 z m j ≤ PUNIT := (k1Entry_le_b16 is0 z m j).trans (b16Exact_le_unit hz j)

theorem k2Entry_le_unit (is0 : Bool) {z : Nat} (hz : z ≤ Q_PAIR) (m j : Nat) :
    k2Entry is0 z m j ≤ PUNIT := (k2Entry_le_b16 is0 z m j).trans (b16Exact_le_unit hz j)

theorem k1Entry_min_mcap (is0 : Bool) (z m j : Nat) :
    k1Entry is0 z (min m MCAP) j = k1Entry is0 z m j := by
  unfold k1Entry
  by_cases hm : MCAP ≤ m
  · rw [Nat.min_eq_right hm, if_pos le_rfl, if_pos hm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hm), if_neg hm]

theorem k2Entry_min_mcap (is0 : Bool) (z m j : Nat) :
    k2Entry is0 z (min m MCAP) j = k2Entry is0 z m j := by
  unfold k2Entry
  by_cases hm : MCAP ≤ m
  · rw [Nat.min_eq_right hm, if_pos le_rfl, if_pos hm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hm), if_neg hm]

private theorem ker_sum_sound {loc : Nat → Nat → Nat → Nat} (hloc : ∀ v o u, loc v o u ≤ PUNIT)
    {z m j : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hj : j ≤ z) :
    ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) * ((loc v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) ≤
    ((if MCAP ≤ m then b16Exact z j
      else min (b16Exact z j)
        (cdiv (∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
          m.choose v * (z - m).choose (j - v) * 15 ^ (z - j) * loc v (m - v) ((z - m) - (j - v))) (16 ^ z)) : Nat) : ℚ) /
      (PUNIT : ℚ) := by
  have hle_b16 : ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) * ((loc v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) ≤
      (b16Exact z j : ℚ) / (PUNIT : ℚ) := by
    rw [b16Exact_eq hz]
    calc _ ≤ ∑ v ∈ Finset.Icc (j - (z - m)) (min m j), binom16Q m v * binom16Q (z - m) (j - v) * 1 := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (binom16Q_nonneg _ _) (binom16Q_nonneg _ _))
          rw [div_le_one pUnit_pos_q]; exact_mod_cast hloc _ _ _
      _ = binom16Q z j := by
          simp only [mul_one]
          simpa [show m + (z - m) = z by omega] using binom16Q_vandermonde m (z - m) j (by omega)
  split_ifs with hm
  · exact hle_b16
  · rcases le_total (b16Exact z j)
      (cdiv (∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
        m.choose v * (z - m).choose (j - v) * 15 ^ (z - j) * loc v (m - v) ((z - m) - (j - v))) (16 ^ z)) with h | h
    · rw [min_eq_left h]; exact hle_b16
    · rw [min_eq_right h]
      have hterm : ∀ v ∈ Finset.Icc (j - (z - m)) (min m j),
          binom16Q m v * binom16Q (z - m) (j - v) * ((loc v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) =
          ((m.choose v * (z - m).choose (j - v) * 15 ^ (z - j) * loc v (m - v) ((z - m) - (j - v)) : Nat) : ℚ) /
            ((16 : ℚ) ^ z * (PUNIT : ℚ)) := by
        intro v hv
        simp only [Finset.mem_Icc, le_min_iff] at hv
        have hexp : (m - v) + ((z - m) - (j - v)) = z - j := by omega
        have h16 : (16 : ℚ) ^ m * (16 : ℚ) ^ (z - m) = (16 : ℚ) ^ z := by
          rw [← pow_add, show m + (z - m) = z by omega]
        unfold binom16Q
        rw [div_mul_div_comm, div_mul_div_comm, h16]
        congr 1; push_cast; rw [← hexp, pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, ← div_div]
      rw [show ((16 : ℚ) ^ z) = ((16 ^ z : Nat) : ℚ) by push_cast; rfl]
      exact div_le_div_of_nonneg_right (cdiv_le_rat _ (16 ^ z) (by positivity)) pUnit_pos_q.le

theorem k1Entry_sound (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hj : j ≤ z) :
    ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) * ((loc1GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) ≤
    (k1Entry is0 z m j : ℚ) / (PUNIT : ℚ) :=
  ker_sum_sound (loc1GL256_le_unit is0) hz hmz hj

theorem k2Entry_sound (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hj : j ≤ z) :
    ∑ v ∈ Finset.Icc (j - (z - m)) (min m j),
      binom16Q m v * binom16Q (z - m) (j - v) * ((loc2GL256 is0 v (m - v) ((z - m) - (j - v)) : ℚ) / (PUNIT : ℚ)) ≤
    (k2Entry is0 z m j : ℚ) / (PUNIT : ℚ) :=
  ker_sum_sound (loc2GL256_le_unit is0) hz hmz hj

/-- Exact 14-leaf `NePair`-averaged 1-target transition kernel `k1ABEntry`. -/
def k1ABEntry (is0 : Bool) (z m a b : Nat) : Nat :=
  if MCAP ≤ m then m16Exact z a b
  else
    let zm := z - m
    let s := ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      if (a - v) + (b - bo) ≤ zm then
        m.choose v * (m - v).choose bo * zm.choose (a - v) * (zm - (a - v)).choose (b - bo) *
          14 ^ (z - a - b) *
          loc1AB256 is0 v bo (m - v - bo) (if bo < b then 1 else 0) (zm - (a - v) - (b - bo))
      else 0
    min (m16Exact z a b) (cdiv s (16 ^ z))

/-- Exact 14-leaf `NePair`-averaged 2-target transition kernel `k2ABEntry`. -/
def k2ABEntry (is0 : Bool) (z m a b : Nat) : Nat :=
  if MCAP ≤ m then m16Exact z a b
  else
    let zm := z - m
    let s := ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      if (a - v) + (b - bo) ≤ zm then
        m.choose v * (m - v).choose bo * zm.choose (a - v) * (zm - (a - v)).choose (b - bo) *
          14 ^ (z - a - b) *
          loc2AB256 is0 v bo (m - v - bo) (if bo < b then 1 else 0) (zm - (a - v) - (b - bo))
      else 0
    min (m16Exact z a b) (cdiv s (16 ^ z))

theorem k1ABEntry_le_m16 (is0 : Bool) (z m a b : Nat) : k1ABEntry is0 z m a b ≤ m16Exact z a b := by
  unfold k1ABEntry; split_ifs; exact le_rfl; exact Nat.min_le_left _ _

theorem k2ABEntry_le_m16 (is0 : Bool) (z m a b : Nat) : k2ABEntry is0 z m a b ≤ m16Exact z a b := by
  unfold k2ABEntry; split_ifs; exact le_rfl; exact Nat.min_le_left _ _

theorem k1ABEntry_le_unit (is0 : Bool) {z : Nat} (hz : z ≤ Q_PAIR) (m a b : Nat) :
    k1ABEntry is0 z m a b ≤ PUNIT := (k1ABEntry_le_m16 is0 z m a b).trans (m16Exact_le_unit hz a b)

theorem k2ABEntry_le_unit (is0 : Bool) {z : Nat} (hz : z ≤ Q_PAIR) (m a b : Nat) :
    k2ABEntry is0 z m a b ≤ PUNIT := (k2ABEntry_le_m16 is0 z m a b).trans (m16Exact_le_unit hz a b)

theorem k1ABEntry_min_mcap (is0 : Bool) (z m a b : Nat) :
    k1ABEntry is0 z (min m MCAP) a b = k1ABEntry is0 z m a b := by
  unfold k1ABEntry
  by_cases hm : MCAP ≤ m
  · rw [Nat.min_eq_right hm, if_pos le_rfl, if_pos hm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hm), if_neg hm]

theorem k2ABEntry_min_mcap (is0 : Bool) (z m a b : Nat) :
    k2ABEntry is0 z (min m MCAP) a b = k2ABEntry is0 z m a b := by
  unfold k2ABEntry
  by_cases hm : MCAP ≤ m
  · rw [Nat.min_eq_right hm, if_pos le_rfl, if_pos hm]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge hm), if_neg hm]

private theorem kerAB_sum_sound {loc : Nat → Nat → Nat → Nat → Nat → Nat}
    (hloc : ∀ v bo op buPos up, loc v bo op buPos up ≤ PUNIT)
    {z m a b : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hab : a + b ≤ z) :
    ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) *
        ((loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo)) : ℚ) / (PUNIT : ℚ)) ≤
    ((if MCAP ≤ m then m16Exact z a b
      else min (m16Exact z a b)
        (cdiv (∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
          if (a - v) + (b - bo) ≤ z - m then
            m.choose v * (m - v).choose bo * (z - m).choose (a - v) * ((z - m) - (a - v)).choose (b - bo) *
              14 ^ (z - a - b) *
              loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo))
          else 0) (16 ^ z)) : Nat) : ℚ) /
      (PUNIT : ℚ) := by
  have hle_m16 : ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) *
        ((loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo)) : ℚ) / (PUNIT : ℚ)) ≤
      (m16Exact z a b : ℚ) / (PUNIT : ℚ) := by
    rw [m16Exact_eq hz]
    calc _ ≤ ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
              multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) * 1 := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun bo _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (multinom16Q_nonneg _ _ _) (multinom16Q_nonneg _ _ _))
          rw [div_le_one pUnit_pos_q]; exact_mod_cast hloc _ _ _ _ _
      _ = multinom16Q z a b := by
          simp only [mul_one]
          simpa [show m + (z - m) = z by omega] using multinom16Q_vandermonde m (z - m) a b (by omega)
  split_ifs with hm
  · exact hle_m16
  · rcases le_total (m16Exact z a b)
      (cdiv (∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
        if (a - v) + (b - bo) ≤ z - m then
          m.choose v * (m - v).choose bo * (z - m).choose (a - v) * ((z - m) - (a - v)).choose (b - bo) *
            14 ^ (z - a - b) *
            loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo))
        else 0) (16 ^ z)) with h | h
    · rw [min_eq_left h]; exact hle_m16
    · rw [min_eq_right h]
      have hterm : ∀ v ∈ Finset.range (min m a + 1), ∀ bo ∈ Finset.range (min (m - v) b + 1),
          multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) *
            ((loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo)) : ℚ) / (PUNIT : ℚ)) =
          ((if (a - v) + (b - bo) ≤ z - m then
              m.choose v * (m - v).choose bo * (z - m).choose (a - v) * ((z - m) - (a - v)).choose (b - bo) *
                14 ^ (z - a - b) *
                loc v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo))
            else 0 : Nat) : ℚ) / ((16 : ℚ) ^ z * (PUNIT : ℚ)) := by
        intro v hv bo hbo
        have hv' : v ≤ min m a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hbo' : bo ≤ min (m - v) b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbo)
        have h16 : (16 : ℚ) ^ m * (16 : ℚ) ^ (z - m) = (16 : ℚ) ^ z := by
          rw [← pow_add, show m + (z - m) = z by omega]
        unfold multinom16Q
        rw [div_mul_div_comm, div_mul_div_comm, h16]
        by_cases hle : (a - v) + (b - bo) ≤ z - m
        · rw [if_pos hle]; congr 1
          have hexp : (m - v - bo) + ((z - m) - (a - v) - (b - bo)) = z - a - b := by omega
          push_cast; rw [← hexp, pow_add]; ring
        · rw [if_neg hle]
          have hz0 : (z - m).choose (a - v) * ((z - m) - (a - v)).choose (b - bo) = 0 := by
            by_cases ha : a - v ≤ z - m
            · rw [Nat.choose_eq_zero_of_lt (show (z - m) - (a - v) < b - bo by omega), mul_zero]
            · rw [Nat.choose_eq_zero_of_lt (show z - m < a - v by omega), zero_mul]
          have hL : (z - m).choose (a - v) * ((z - m) - (a - v)).choose (b - bo) *
              14 ^ ((z - m) - (a - v) - (b - bo)) = 0 := by rw [hz0, zero_mul]
          rw [hL]; simp
      rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun bo hbo => hterm v hv bo hbo]
      simp_rw [← Finset.sum_div, ← Nat.cast_sum]
      rw [← div_div, show ((16 : ℚ) ^ z) = ((16 ^ z : Nat) : ℚ) by push_cast; rfl]
      exact div_le_div_of_nonneg_right (cdiv_le_rat _ (16 ^ z) (by positivity)) pUnit_pos_q.le

theorem k1ABEntry_sound (is0 : Bool) {z m a b : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hab : a + b ≤ z) :
    ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) *
        ((loc1AB256 is0 v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo)) : ℚ) / (PUNIT : ℚ)) ≤
    (k1ABEntry is0 z m a b : ℚ) / (PUNIT : ℚ) :=
  kerAB_sum_sound (loc1AB256_le_unit is0) hz hmz hab

theorem k2ABEntry_sound (is0 : Bool) {z m a b : Nat} (hz : z ≤ Q_PAIR) (hmz : m ≤ z) (hab : a + b ≤ z) :
    ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
      multinom16Q m v bo * multinom16Q (z - m) (a - v) (b - bo) *
        ((loc2AB256 is0 v bo (m - v - bo) (if bo < b then 1 else 0) ((z - m) - (a - v) - (b - bo)) : ℚ) / (PUNIT : ℚ)) ≤
    (k2ABEntry is0 z m a b : ℚ) / (PUNIT : ℚ) :=
  kerAB_sum_sound (loc2AB256_le_unit is0) hz hmz hab

def sqLocM2 (v o u : Nat) : Nat :=
  min PUNIT (ceilSqrt512 (loc2GL256 false v o u * PUNIT))

def sqSEntry (is0 : Bool) (z m a b : Nat) : Nat :=
  min PUNIT (ceilSqrt512 (k2ABEntry is0 z m a b * PUNIT))

theorem sqLocM2_le_unit (v o u : Nat) : sqLocM2 v o u ≤ PUNIT := Nat.min_le_left _ _
theorem sqSEntry_le_unit (is0 : Bool) (z m a b : Nat) : sqSEntry is0 z m a b ≤ PUNIT := Nat.min_le_left _ _

/-! ### 3. Clean Functional 3-State DP Specification (`PairState`, `stepPairDef`, `pairDPVal`) -/

structure PairState where
  vs : Nat → Nat → Nat
  v1 : Nat → Nat → Nat → Nat
  v2 : Nat → Nat → Nat → Nat → Nat

def PairState.leUnit (st : PairState) : Prop :=
  (∀ z m, st.vs z m ≤ PUNIT) ∧
  (∀ z m1 m2, st.v1 z m1 m2 ≤ PUNIT) ∧
  (∀ z1 m1 z2 m2, st.v2 z1 m1 z2 m2 ≤ PUNIT)

def PairState.v2Symm (st : PairState) : Prop :=
  ∀ z1 m1 z2 m2, st.v2 z1 m1 z2 m2 = st.v2 z2 m2 z1 m1

def initPairState : PairState where
  vs _ m := tvL2_256 (min m MCAP)
  v1 _ m1 m2 := pRnd1 (tvL1_256 (min m1 MCAP) * tvL1_256 (min m2 MCAP))
  v2 _ m1 _ m2 := pRnd1 (tvL1_256 (min m1 MCAP) * tvL1_256 (min m2 MCAP))

theorem initPairState_leUnit : initPairState.leUnit :=
  ⟨fun _ _ => tvL2_256_le_unit _, fun _ _ _ => pRnd1_le_unit _, fun _ _ _ _ => pRnd1_le_unit _⟩

theorem initPairState_v2Symm : initPairState.v2Symm := by
  intro _ m1 _ m2; simp only [initPairState, Nat.mul_comm]

/-- 1-step exact binomial expectation layer over `rem` non-`Z` draws. -/
def esStep (vs : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, z0, m0 => vs z0 m0
  | rem + 1, z0, m0 => cdiv (esStep vs rem (z0 + 1) m0 + 15 * esStep vs rem z0 m0) 16

def e1Step (v1 : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, z0, m1, m2 => v1 z0 m1 m2
  | rem + 1, z0, m1, m2 => cdiv (e1Step v1 rem (z0 + 1) m1 m2 + 15 * e1Step v1 rem z0 m1 m2) 16

def e2Step (v2 : Nat → Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, z1, m1, z2, m2 => v2 z1 m1 z2 m2
  | rem + 1, z1, m1, z2, m2 =>
      cdiv (e2Step v2 rem (z1 + 1) m1 z2 m2 + e2Step v2 rem z1 m1 (z2 + 1) m2 +
        14 * e2Step v2 rem z1 m1 z2 m2) 16

theorem esStep_le_unit {vs : Nat → Nat → Nat} (h : ∀ z m, vs z m ≤ PUNIT) :
    ∀ rem z0 m0, esStep vs rem z0 m0 ≤ PUNIT
  | 0, z0, m0 => h z0 m0
  | rem + 1, z0, m0 =>
      cdiv_le_of_le_mul (by decide) (by
        have h1 := esStep_le_unit h rem (z0 + 1) m0
        have h2 := esStep_le_unit h rem z0 m0
        omega)

theorem e1Step_le_unit {v1 : Nat → Nat → Nat → Nat} (h : ∀ z m1 m2, v1 z m1 m2 ≤ PUNIT) :
    ∀ rem z0 m1 m2, e1Step v1 rem z0 m1 m2 ≤ PUNIT
  | 0, z0, m1, m2 => h z0 m1 m2
  | rem + 1, z0, m1, m2 =>
      cdiv_le_of_le_mul (by decide) (by
        have h1 := e1Step_le_unit h rem (z0 + 1) m1 m2
        have h2 := e1Step_le_unit h rem z0 m1 m2
        omega)

theorem e2Step_le_unit {v2 : Nat → Nat → Nat → Nat → Nat} (h : ∀ z1 m1 z2 m2, v2 z1 m1 z2 m2 ≤ PUNIT) :
    ∀ rem z1 m1 z2 m2, e2Step v2 rem z1 m1 z2 m2 ≤ PUNIT
  | 0, z1, m1, z2, m2 => h z1 m1 z2 m2
  | rem + 1, z1, m1, z2, m2 =>
      cdiv_le_of_le_mul (by decide) (by
        have h1 := e2Step_le_unit h rem (z1 + 1) m1 z2 m2
        have h2 := e2Step_le_unit h rem z1 m1 (z2 + 1) m2
        have h3 := e2Step_le_unit h rem z1 m1 z2 m2
        omega)

theorem e2Step_symm {v2 : Nat → Nat → Nat → Nat → Nat}
    (hs : ∀ z1 m1 z2 m2, v2 z1 m1 z2 m2 = v2 z2 m2 z1 m1) :
    ∀ rem z1 m1 z2 m2, e2Step v2 rem z1 m1 z2 m2 = e2Step v2 rem z2 m2 z1 m1
  | 0, z1, m1, z2, m2 => hs z1 m1 z2 m2
  | rem + 1, z1, m1, z2, m2 => by
      simp only [e2Step]
      rw [e2Step_symm hs rem (z1 + 1) m1 z2 m2, e2Step_symm hs rem z1 m1 (z2 + 1) m2,
        e2Step_symm hs rem z1 m1 z2 m2]
      congr 1; omega

/-- `S0` (`t₁ = t₂`) transition specification. -/
def stepVsDef (q : Nat) (is0 : Bool) (st : PairState) (z m : Nat) : Nat :=
  let mc := min m MCAP
  let rem := q - z
  let sSame := ∑ j ∈ Finset.range (z + 1),
    k2Entry is0 z mc j * esStep st.vs rem j (min j MCAP)
  let sDiff := ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
    pRnd1 (sqSEntry is0 z mc a b * sqSEntry is0 z mc b a) *
      e2Step st.v2 rem a (min a MCAP) b (min b MCAP)
  min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

/-- `S1` (`t₁ ≠ t₂`, same `recent`, `M₁ ∩ M₂ = ∅`) raw transition for `m1c ≤ m2c`. -/
def stepV1Raw (q : Nat) (st : PairState) (z m1c m2c : Nat) : Nat :=
  if m1c + m2c ≤ z then
    let rem := q - z
    let c := z - m1c - m2c
    let sSameNum := ∑ v1 ∈ Finset.range (m1c + 1), ∑ v2 ∈ Finset.range (m2c + 1),
      ∑ jc ∈ Finset.range (c + 1),
        let j := v1 + v2 + jc
        let sq1 := if m1c = MCAP then PUNIT else sqLocM2 v1 (m1c - v1) ((m2c - v2) + (c - jc))
        let sq2 := if m2c = MCAP then PUNIT else sqLocM2 v2 (m2c - v2) ((m1c - v1) + (c - jc))
        m1c.choose v1 * m2c.choose v2 * c.choose jc * 15 ^ (z - j) *
          pRnd1 (sq1 * sq2) * esStep st.vs rem j (min j MCAP)
    let sSame := cdiv sSameNum (16 ^ z)
    let sDiff := ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
      pRnd1 (sqSEntry false z m1c a b * sqSEntry false z m2c b a) *
        e2Step st.v2 rem a (min a MCAP) b (min b MCAP)
    min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))
  else PUNIT

def stepV1Def (q : Nat) (st : PairState) (z m1 m2 : Nat) : Nat :=
  let m1c := min m1 MCAP
  let m2c := min m2 MCAP
  if m1c ≤ m2c then stepV1Raw q st z m1c m2c else stepV1Raw q st z m2c m1c

/-- Shared `ts1`, `T_I`, `T_II` factors for `S2` (`t₁.recent ≠ t₂.recent`, `Z₁ ∩ Z₂ = ∅`). -/
def s2Ts1 (q : Nat) (is0 : Bool) (st : PairState) (z1 z2 m2c j1 : Nat) : Nat :=
  let rem := q - z1 - z2
  pRnd1 (∑ j2 ∈ Finset.range (z2 + 1),
    k1Entry is0 z2 m2c j2 * e1Step st.v1 rem (j1 + j2) (min j1 MCAP) (min j2 MCAP))

def s2TI (q : Nat) (is0 : Bool) (st : PairState) (z1 z2 m2c j1 k2 : Nat) : Nat :=
  let rem := q - z1 - z2
  pRnd1 (∑ j2 ∈ Finset.range (z2 + 1),
    min (m16Exact z2 j2 0) (k1Entry is0 z2 m2c j2) *
      e2Step st.v2 rem j1 (min j1 MCAP) (j2 + k2) (min j2 MCAP))

def s2TII (q : Nat) (is0 : Bool) (st : PairState) (z1 z2 m2c j1 k2 : Nat) : Nat :=
  let rem := q - z1 - z2
  pRnd1 (∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
    k1ABEntry is0 z2 m2c j2 k1 *
      e2Step st.v2 rem (j1 + k1) (min j1 MCAP) (j2 + k2) (min j2 MCAP))

def stepV2Raw (q : Nat) (is0 : Bool) (st : PairState) (z1 m1c z2 m2c : Nat) : Nat :=
  let sSame := ∑ j1 ∈ Finset.range (z1 + 1),
    k1Entry is0 z1 m1c j1 * s2Ts1 q is0 st z1 z2 m2c j1
  let sI := ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
    k1ABEntry is0 z1 m1c j1 k2 * s2TI q is0 st z1 z2 m2c j1 k2
  let sII := ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
    min (m16Exact z1 j1 k2) (k1Entry is0 z1 m1c j1) * s2TII q is0 st z1 z2 m2c j1 k2
  let sSameR := pRnd1 sSame
  let sDiff := pRnd1 (sI + sII)
  min PUNIT (cdiv (sSameR + 15 * sDiff) 16)

def stepV2Def (q : Nat) (is0 : Bool) (st : PairState) (z1 m1 z2 m2 : Nat) : Nat :=
  let m1c := min m1 MCAP
  let m2c := min m2 MCAP
  if z1 < z2 ∨ (z1 = z2 ∧ m1c ≤ m2c) then stepV2Raw q is0 st z1 m1c z2 m2c
  else stepV2Raw q is0 st z2 m2c z1 m1c

def stepPairDef (q : Nat) (is0 : Bool) (st : PairState) : PairState where
  vs z m := stepVsDef q is0 st z m
  v1 z m1 m2 := if is0 then PUNIT else stepV1Def q st z m1 m2
  v2 z1 m1 z2 m2 := stepV2Def q is0 st z1 m1 z2 m2

theorem stepPairDef_leUnit (q : Nat) (is0 : Bool) (st : PairState) : (stepPairDef q is0 st).leUnit := by
  refine ⟨fun _ _ => Nat.min_le_left _ _, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩
  · dsimp only [stepPairDef, stepV1Def, stepV1Raw]; split_ifs <;> first | exact Nat.min_le_left _ _ | exact le_rfl
  · dsimp only [stepPairDef, stepV2Def, stepV2Raw]; split_ifs <;> exact Nat.min_le_left _ _

theorem stepPairDef_v2Symm (q : Nat) (is0 : Bool) (st : PairState) : (stepPairDef q is0 st).v2Symm := by
  intro z1 m1 z2 m2
  dsimp only [stepPairDef, stepV2Def]
  by_cases h1 : z1 < z2 ∨ (z1 = z2 ∧ min m1 MCAP ≤ min m2 MCAP)
  · rw [if_pos h1]
    rcases h1 with hlt | ⟨rfl, hle⟩
    · rw [if_neg (by omega)]
    · by_cases heq : min m1 MCAP = min m2 MCAP
      · rw [heq, if_pos (Or.inr ⟨rfl, le_rfl⟩)]
      · rw [if_neg (by omega)]
  · rw [if_neg h1, if_pos (by omega)]

/-- Structural backward recursion: `pairStateRev q d` is state at round `11 - d` (`d = 0..11`). -/
def pairStateRev (q : Nat) : Nat → PairState
  | 0 => initPairState
  | d + 1 => stepPairDef q (d == 10) (pairStateRev q d)

theorem pairStateRev_leUnit (q : Nat) : ∀ d, (pairStateRev q d).leUnit
  | 0 => initPairState_leUnit
  | d + 1 => stepPairDef_leUnit q (d == 10) (pairStateRev q d)

theorem pairStateRev_v2Symm (q : Nat) : ∀ d, (pairStateRev q d).v2Symm
  | 0 => initPairState_v2Symm
  | d + 1 => stepPairDef_v2Symm q (d == 10) (pairStateRev q d)

/-- Root projection over initial `(u₁, u₂) : Nibble × Nibble` (exact for `q ≤ Q_PAIR`). -/
def rootProjPairDef (q : Nat) (st : PairState) : Nat :=
  let sSame := ∑ z ∈ Finset.range (q + 1), b16Exact q z * st.vs z (min z MCAP)
  let sDiff := ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1),
    m16Exact q z1 z2 * st.v2 z1 (min z1 MCAP) z2 (min z2 MCAP)
  min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

theorem rootProjPairDef_le_unit (q : Nat) (st : PairState) : rootProjPairDef q st ≤ PUNIT :=
  Nat.min_le_left _ _

/-- Exact `2^256`-scaled 3-state 2D PairDP upper bound on `E_H[(Pr_x[ForgeDirectFrom H x 0])^2]`. -/
def pairDPVal (q : Nat) : Nat := rootProjPairDef q (pairStateRev q 11)

/-! ### 4. Fast Structural-List Cached Evaluator (`runPairCached`) -/

def listGet {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGet d as n

def listGetN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetN as n

def dotNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotNat as bs

def axpyNat (w : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, e :: es => (a + w * e) :: axpyNat w as es

private def pascalNext : List Nat → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: rest => (a + b) :: pascalNext (b :: rest)

private def buildPascalGo (row : List Nat) : Nat → List (List Nat)
  | 0 => [row]
  | n + 1 => row :: buildPascalGo (1 :: pascalNext row) n

def choose17Tbl : List (List Nat) := buildPascalGo [1] Q_PAIR

private def buildPowGo (base cur : Nat) : Nat → List Nat
  | 0 => [cur]
  | n + 1 => cur :: buildPowGo base (cur * base) n

def pow15Tbl : List Nat := buildPowGo 15 1 Q_PAIR
def pow16Tbl : List Nat := buildPowGo 16 1 Q_PAIR
def pow2ShiftTbl : List Nat := (List.range (Q_PAIR + 1)).map fun n => 2 ^ (PBITS - 4 * n)

def b16ExactTbl : List (List Nat) :=
  (List.range (Q_PAIR + 1)).map fun n =>
    let ch := listGet [] choose17Tbl n
    let sh := listGetN pow2ShiftTbl n
    (List.range (n + 1)).map fun k => listGetN ch k * listGetN pow15Tbl (n - k) * sh

def pow14Tbl : List Nat := buildPowGo 14 1 Q_PAIR

def m16ExactTbl : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun n =>
    let chn := listGet [] choose17Tbl n
    let sh := listGetN pow2ShiftTbl n
    (List.range (n + 1)).map fun a =>
      let ca := listGetN chn a
      let chna := listGet [] choose17Tbl (n - a)
      (List.range (n - a + 1)).map fun b =>
        ca * listGetN chna b * listGetN pow14Tbl (n - a - b) * sh

private def splitRows18 : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, xs => xs.take (Q_PAIR + 1) :: splitRows18 r (xs.drop (Q_PAIR + 1))

def buildK1Tbl (is0 : Bool) : List (List (List Nat)) :=
  let locRows := splitRows18 28 (if is0 then loc1Arr0.toList else loc1ArrM.toList)
  (List.range (Q_PAIR + 1)).map fun z =>
    let b16z := listGet [] b16ExactTbl z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      if MCAP ≤ m then b16z
      else
        let zm := z - m
        let chm := listGet [] choose17Tbl m
        let chzm := listGet [] choose17Tbl zm
        (List.range (z + 1)).map fun j =>
          let lo := j - zm
          let hi := min m j
          let p15 := listGetN pow15Tbl (z - j)
          let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
            let o := m - v
            let u := zm - (j - v)
            let lrow := listGet [] locRows (glCellIdx v o)
            acc + listGetN chm v * listGetN chzm (j - v) * p15 * listGetN lrow u) 0
          min (listGetN b16z j) (cdiv s p16z)

def buildK2Tbl (is0 : Bool) : List (List (List Nat)) :=
  let locRows := splitRows18 28 (if is0 then loc2Arr0.toList else loc2ArrM.toList)
  (List.range (Q_PAIR + 1)).map fun z =>
    let b16z := listGet [] b16ExactTbl z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      if MCAP ≤ m then b16z
      else
        let zm := z - m
        let chm := listGet [] choose17Tbl m
        let chzm := listGet [] choose17Tbl zm
        (List.range (z + 1)).map fun j =>
          let lo := j - zm
          let hi := min m j
          let p15 := listGetN pow15Tbl (z - j)
          let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
            let o := m - v
            let u := zm - (j - v)
            let lrow := listGet [] locRows (glCellIdx v o)
            acc + listGetN chm v * listGetN chzm (j - v) * p15 * listGetN lrow u) 0
          min (listGetN b16z j) (cdiv s p16z)

def buildKAB_zm (locTbl : List (List (List (List (List Nat))))) (z m : Nat) : List (List Nat) :=
  let m16z := listGet [] m16ExactTbl z
  if MCAP ≤ m then m16z
  else
    let zm := z - m
    let chm := listGet [] choose17Tbl m
    let chzm := listGet [] choose17Tbl zm
    let p16z := listGetN pow16Tbl z
    (List.range (z + 1)).map fun a =>
      let m16za := listGet [] m16z a
      (List.range (z - a + 1)).map fun b =>
        let p14 := listGetN pow14Tbl (z - a - b)
        let s := (List.range (min m a + 1)).foldl (fun acc1 v =>
          let au := a - v
          if zm < au then acc1
          else
            let cv := listGetN chm v
            let chmv := listGet [] choose17Tbl (m - v)
            let c_au := listGetN chzm au
            let chzm_au := listGet [] choose17Tbl (zm - au)
            let locV := listGetAB [] locTbl v
            (List.range (min (m - v) b + 1)).foldl (fun acc2 bo =>
              let bu := b - bo
              if zm < au + bu then acc2
              else
                let op := m - v - bo
                let up := zm - au - bu
                let buPos := if bo < b then 1 else 0
                let lv := listGetABN (listGetAB [] (listGetAB [] (listGetAB [] locV bo) op) buPos) up
                acc2 + cv * listGetN chmv bo * c_au * listGetN chzm_au bu * p14 * lv) acc1) 0
        min (listGetN m16za b) (cdiv s p16z)

def buildK1AB_z (is0 : Bool) (z : Nat) : List (List (List Nat)) :=
  let locTbl := if is0 then loc1AB0Tbl else loc1ABMTbl
  (List.range (min z MCAP + 1)).map fun m => buildKAB_zm locTbl z m

def buildK2AB_z (is0 : Bool) (z : Nat) : List (List (List Nat)) :=
  let locTbl := if is0 then loc2AB0Tbl else loc2ABMTbl
  (List.range (min z MCAP + 1)).map fun m => buildKAB_zm locTbl z m

def buildK1ABTbl (is0 : Bool) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map (buildK1AB_z is0)

def buildK2ABTbl (is0 : Bool) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map (buildK2AB_z is0)

def buildK1ABDiag (is0 : Bool) : List (List (List Nat)) :=
  let locTbl := if is0 then loc1AB0Tbl else loc1ABMTbl
  (List.range (Q_PAIR + 1)).map fun z => buildKAB_zm locTbl z (min z MCAP)

def buildK2ABDiag (is0 : Bool) : List (List (List Nat)) :=
  let locTbl := if is0 then loc2AB0Tbl else loc2ABMTbl
  (List.range (Q_PAIR + 1)).map fun z => buildKAB_zm locTbl z (min z MCAP)

def buildSqLocM2Tbl : List (List (List Nat)) :=
  let locRows := splitRows18 28 loc2ArrM.toList
  (List.range 7).map fun v =>
    (List.range (7 - v)).map fun o =>
      let lrow := listGet [] locRows (glCellIdx v o)
      lrow.map fun x => min PUNIT (ceilSqrt512 (x * PUNIT))

def buildSqSTbl_z (k2ABz : List (List (List Nat))) : List (List (List Nat)) :=
  k2ABz.map fun r1 => r1.map fun r2 => r2.map fun x => min PUNIT (ceilSqrt512 (x * PUNIT))

def buildSqSTbl (k2ABTbl : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  k2ABTbl.map buildSqSTbl_z

def buildSqS0Diag (k2ABDiag : List (List (List Nat))) : List (List (List Nat)) :=
  k2ABDiag.map fun r1 => r1.map fun r2 => r2.map fun x => min PUNIT (ceilSqrt512 (x * PUNIT))

structure PairTables where
  k10 : List (List (List Nat))
  k1M : List (List (List Nat))
  k20 : List (List (List Nat))
  k2M : List (List (List Nat))
  k1AB0 : List (List (List (List Nat)))
  k1ABM : List (List (List (List Nat)))
  sqLoc : List (List (List Nat))
  sqS0 : List (List (List (List Nat)))
  sqSM : List (List (List (List Nat)))
  b16 : List (List Nat)
  m16 : List (List (List Nat))
  ch : List (List Nat)
  p15 : List Nat
  p16 : List Nat

def buildPairTables : PairTables :=
  { k10 := buildK1Tbl true
    k1M := buildK1Tbl false
    k20 := buildK2Tbl true
    k2M := buildK2Tbl false
    k1AB0 := buildK1ABTbl true
    k1ABM := buildK1ABTbl false
    sqLoc := buildSqLocM2Tbl
    sqS0 := buildSqSTbl (buildK2ABTbl true)
    sqSM := buildSqSTbl (buildK2ABTbl false)
    b16 := b16ExactTbl
    m16 := m16ExactTbl
    ch := choose17Tbl
    p15 := pow15Tbl
    p16 := pow16Tbl }

/-- Fast state layout:
    - `vs`: `[z][m]` (`0 ≤ z ≤ q, 0 ≤ m ≤ min z MCAP`)
    - `v1`: `[z][m1][m2]` (`0 ≤ z ≤ q, 0 ≤ m1 ≤ min z MCAP, 0 ≤ m2 ≤ min z MCAP`)
    - `v2`: `[m1][m2][dz1][dz2]` (`0 ≤ m1 ≤ min q MCAP, 0 ≤ m2 ≤ min (q - m1) MCAP,
              0 ≤ dz1 ≤ q - m1 - m2, 0 ≤ dz2 ≤ q - m1 - m2 - dz1`, representing `z1 = m1 + dz1, z2 = m2 + dz2`). -/
structure PairStateFast where
  vs : List (List Nat)
  v1 : List (List (List Nat))
  v2 : List (List (List (List Nat)))

def initPairStateFast (q : Nat) : PairStateFast :=
  let tvL1s := (List.range (MCAP + 1)).map tvL1_256
  let tvL2s := (List.range (MCAP + 1)).map tvL2_256
  let prod1 := (List.range (MCAP + 1)).map fun m1 =>
    let a := listGetN tvL1s m1
    (List.range (MCAP + 1)).map fun m2 => pRnd1 (a * listGetN tvL1s m2)
  { vs := (List.range (q + 1)).map fun z => tvL2s.take (min z MCAP + 1)
    v1 := (List.range (q + 1)).map fun z =>
      let w := min z MCAP + 1
      (prod1.take w).map fun r => r.take w
    v2 := (List.range (min q MCAP + 1)).map fun m1 =>
      let r1 := listGet [] prod1 m1
      (List.range (min (q - m1) MCAP + 1)).map fun m2 =>
        let v := listGetN r1 m2
        let side := q - m1 - m2
        (List.range (side + 1)).map fun dz1 => List.replicate (side - dz1 + 1) v }

/-! #### Structural 1-Step Layer Builders (`Es`, `E1`, `E2`) -/

def stepRow16 : List Nat → List Nat → List Nat
  | a :: as, b :: bs => cdiv (b + 15 * a) 16 :: stepRow16 as bs
  | _, _ => []

def stepEsLayer : List (List Nat) → List (List Nat)
  | r0 :: r1 :: rest => stepRow16 r0 r1 :: stepEsLayer (r1 :: rest)
  | _ => []

def buildEsLayers (cur : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [cur]
  | n + 1 => cur :: buildEsLayers (stepEsLayer cur) n

def stepMat16 : List (List Nat) → List (List Nat) → List (List Nat)
  | a :: as, b :: bs => stepRow16 a b :: stepMat16 as bs
  | _, _ => []

def stepE1Layer : List (List (List Nat)) → List (List (List Nat))
  | m0 :: m1 :: rest => stepMat16 m0 m1 :: stepE1Layer (m1 :: rest)
  | _ => []

def buildE1Layers (cur : List (List (List Nat))) : Nat → List (List (List (List Nat)))
  | 0 => [cur]
  | n + 1 => cur :: buildE1Layers (stepE1Layer cur) n

def zipRow16 : List Nat → List Nat → List Nat
  | a :: a' :: as, b :: bs => cdiv (b + a' + 14 * a) 16 :: zipRow16 (a' :: as) bs
  | _, _ => []

def stepTri : List (List Nat) → List (List Nat)
  | r0 :: r1 :: rest => zipRow16 r0 r1 :: stepTri (r1 :: rest)
  | _ => []

def stepE2Layer (e2 : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  e2.map fun rows => rows.map stepTri

def buildE2Layers (cur : List (List (List (List Nat)))) : Nat → List (List (List (List (List Nat))))
  | 0 => [cur]
  | n + 1 => cur :: buildE2Layers (stepE2Layer cur) n

/-- Fast lookup of `E2[rem]` at `(z1, m1, z2, m2)` (`m1 ≤ z1, m2 ≤ z2`). -/
def getE2Fast (e2r : List (List (List (List Nat)))) (z1 m1 z2 m2 : Nat) : Nat :=
  listGetN (listGet [] (listGet [] (listGet [] e2r m1) m2) (z1 - m1)) (z2 - m2)

/-- Fast `S0` step for `(z, m)` using precomputed `esr`, `e2r`, `k2zm`, `sqSzm`. -/
def stepVsCellFast (z : Nat) (k2zm : List Nat) (sqSzm : List (List Nat))
    (esr : List (List Nat)) (e2r : List (List (List (List Nat)))) : Nat :=
  let sSame := (List.range (z + 1)).foldl (fun acc j =>
    acc + listGetN k2zm j * listGetN (listGet [] esr j) (min j MCAP)) 0
  let sDiff := (List.range (z + 1)).foldl (fun acc1 a =>
    let sqA := listGet [] sqSzm a
    let ac := min a MCAP
    let e2a := listGet [] e2r ac
    (List.range (z - a + 1)).foldl (fun acc2 b =>
      let w := pRnd1 (listGetN sqA b * listGetN (listGet [] sqSzm b) a)
      let bc := min b MCAP
      acc2 + w * listGetN (listGet [] (listGet [] e2a bc) (a - ac)) (b - bc)) acc1) 0
  min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

/-- Fast `S1` step for `(z, m1, m2)` (`m1 ≤ m2, m1 + m2 ≤ z`). -/
def stepV1CellFast (tbl : PairTables) (z m1 m2 : Nat)
    (esr : List (List Nat)) (e2r : List (List (List (List Nat)))) : Nat :=
  if m1 + m2 ≤ z then
    let c := z - m1 - m2
    let ch1 := listGet [] tbl.ch m1
    let ch2 := listGet [] tbl.ch m2
    let chc := listGet [] tbl.ch c
    let sSameNum := (List.range (m1 + 1)).foldl (fun acc1 v1 =>
      let c1 := listGetN ch1 v1
      let sq1Row := if m1 = MCAP then [] else listGet [] (listGet [] tbl.sqLoc v1) (m1 - v1)
      (List.range (m2 + 1)).foldl (fun acc2 v2 =>
        let c12 := c1 * listGetN ch2 v2
        let sq2Row := if m2 = MCAP then [] else listGet [] (listGet [] tbl.sqLoc v2) (m2 - v2)
        (List.range (c + 1)).foldl (fun acc3 jc =>
          let j := v1 + v2 + jc
          let sq1 := if m1 = MCAP then PUNIT else listGetN sq1Row ((m2 - v2) + (c - jc))
          let sq2 := if m2 = MCAP then PUNIT else listGetN sq2Row ((m1 - v1) + (c - jc))
          let coef := c12 * listGetN chc jc * listGetN tbl.p15 (z - j)
          acc3 + coef * pRnd1 (sq1 * sq2) * listGetN (listGet [] esr j) (min j MCAP)) acc2) acc1) 0
    let sSame := cdiv sSameNum (listGetN tbl.p16 z)
    let sqSz := listGet [] tbl.sqSM z
    let sqS1 := listGet [] sqSz m1
    let sqS2 := listGet [] sqSz m2
    let sDiff := (List.range (z + 1)).foldl (fun acc1 a =>
      let sq1a := listGet [] sqS1 a
      let ac := min a MCAP
      let e2a := listGet [] e2r ac
      (List.range (z - a + 1)).foldl (fun acc2 b =>
        let w := pRnd1 (listGetN sq1a b * listGetN (listGet [] sqS2 b) a)
        let bc := min b MCAP
        acc2 + w * listGetN (listGet [] (listGet [] e2a bc) (a - ac)) (b - bc)) acc1) 0
    min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))
  else PUNIT

/-- Contiguous `axpy` accumulation for `T_II[j1][0..z1-j1]` across `k1 = 1..z2-j2`. -/
private def axpyK1Loop (dj2 : Nat) : List Nat → List (List Nat) → List Nat → List Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | w :: ws, row :: rows, acc =>
    let acc' := if w = 0 then acc else axpyNat w acc (row.drop dj2)
    axpyK1Loop dj2 ws rows acc'

/-- Compute `(ts1, T_I, T_II)` shared across ALL `m1` for a fixed `(z1, z2, m2)` (`z1 ≤ z2`). -/
def computeS2Shared (tbl : PairTables) (is0 : Bool) (z1 z2 m2 : Nat)
    (e1r : List (List (List Nat))) (e2r : List (List (List (List Nat)))) :
    List Nat × List (List Nat) × List (List Nat) :=
  let k1Tbl := if is0 then tbl.k10 else tbl.k1M
  let k1ABTbl := if is0 then tbl.k1AB0 else tbl.k1ABM
  let k1_2 := listGet [] (listGet [] k1Tbl z2) m2
  let k1ab_2 := listGet [] (listGet [] k1ABTbl z2) m2
  let m16_2 := listGet [] tbl.m16 z2
  -- Precompute M20[j2] and W2[j2][k1-1] once for all j1!
  let m20s := (List.range (z2 + 1)).map fun j2 =>
    min (listGetN (listGet [] m16_2 j2) 0) (listGetN k1_2 j2)
  let w2Tbl := (List.range (z2 + 1)).map fun j2 =>
    (listGet [] k1ab_2 j2).drop 1
  let ts1 := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let s := (List.range (z2 + 1)).foldl (fun acc j2 =>
      let kv := listGetN k1_2 j2
      if kv = 0 then acc
      else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)) 0
    pRnd1 s
  let pairs := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let lenK2 := z1 - j1 + 1
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate lenK2 0
    let (accI, accII) := (List.range (z2 + 1)).foldl (fun (aI, aII) j2 =>
      let j2c := min j2 MCAP
      let dj2 := j2 - j2c
      let tri := listGet [] e2_j1 j2c
      let m20 := listGetN m20s j2
      let aI' :=
        if m20 = 0 then aI
        else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
      let w2j := listGet [] w2Tbl j2
      let aII' := axpyK1Loop dj2 w2j (tri.drop (dj1 + 1)) aII
      (aI', aII')) (init, init)
    (accI.map pRnd1, accII.map pRnd1)
  (ts1, pairs.map Prod.fst, pairs.map Prod.snd)

/-- Evaluate one `S2` entry `(z1, m1, z2, m2)` from shared `(ts1, tI, tII)`. -/
def evalS2FromShared (tbl : PairTables) (is0 : Bool) (z1 m1 : Nat)
    (ts1 : List Nat) (tI tII : List (List Nat)) : Nat :=
  let k1Tbl := if is0 then tbl.k10 else tbl.k1M
  let k1ABTbl := if is0 then tbl.k1AB0 else tbl.k1ABM
  let k1_1 := listGet [] (listGet [] k1Tbl z1) m1
  let k1ab_1 := listGet [] (listGet [] k1ABTbl z1) m1
  let m16_1 := listGet [] tbl.m16 z1
  let sSame := dotNat k1_1 ts1
  let (sI, sII) := (List.range (z1 + 1)).foldl (fun (aI, aII) j1 =>
    let k1v := listGetN k1_1 j1
    let rI := listGet [] tI j1
    let rII := listGet [] tII j1
    let m16j := listGet [] m16_1 j1
    let k1abj := listGet [] k1ab_1 j1
    (List.range (z1 - j1 + 1)).foldl (fun (bI, bII) k2 =>
      let pm := listGetN m16j k2
      let w1 := listGetN k1abj k2
      let m1v := min pm k1v
      (bI + w1 * listGetN rI k2, bII + m1v * listGetN rII k2)) (aI, aII)) (0, 0)
  min PUNIT (cdiv (pRnd1 sSame + 15 * pRnd1 (sI + sII)) 16)

/-- Complete fast mid-round step (`is0 = false`, rounds 10..1). -/
def stepPairMidCached (q : Nat) (tbl : PairTables) (st : PairStateFast) : PairStateFast :=
  let esL := buildEsLayers st.vs q
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  let nVs := (List.range (q + 1)).map fun z =>
    let rem := q - z
    let esr := listGet [] esL rem
    let e2r := listGet [] e2L rem
    let k2z := listGet [] tbl.k2M z
    let sqSz := listGet [] tbl.sqSM z
    (List.range (min z MCAP + 1)).map fun m =>
      stepVsCellFast z (listGet [] k2z m) (listGet [] sqSz m) esr e2r
  -- Upper triangle for V1 (`m1 ≤ m2`), then symmetrize
  let nV1 := (List.range (q + 1)).map fun z =>
    let rem := q - z
    let esr := listGet [] esL rem
    let e2r := listGet [] e2L rem
    let upper := (List.range (min z MCAP + 1)).map fun m1 =>
      (List.range (min z MCAP + 1 - m1)).map fun dm =>
        stepV1CellFast tbl z m1 (m1 + dm) esr e2r
    (List.range (min z MCAP + 1)).map fun m1 =>
      (List.range (min z MCAP + 1)).map fun m2 =>
        if m1 ≤ m2 then listGetN (listGet [] upper m1) (m2 - m1)
        else listGetN (listGet [] upper m2) (m1 - m2)
  -- Upper triangle for V2 (`z1 ≤ z2`, `z1 = z2 → m1 ≤ m2`), then repack into `[m1][m2][dz1][dz2]`
  let v2Upper : List (List (List (List Nat))) :=
    -- v2Upper[z1][z2 - z1][m2][m1] for z1 ≤ z2, z1 + z2 ≤ q
    (List.range (q / 2 + 1)).map fun z1 =>
      (List.range (q - 2 * z1 + 1)).map fun dz =>
        let z2 := z1 + dz
        let rem := q - z1 - z2
        let e1r := listGet [] e1L rem
        let e2r := listGet [] e2L rem
        (List.range (min z2 MCAP + 1)).map fun m2 =>
          let (ts1, tI, tII) := computeS2Shared tbl false z1 z2 m2 e1r e2r
          let m1Max := if z1 = z2 then m2 else min z1 MCAP
          (List.range (m1Max + 1)).map fun m1 =>
            evalS2FromShared tbl false z1 m1 ts1 tI tII
  let getV2U (z1 m1 z2 m2 : Nat) : Nat :=
    if z1 < z2 ∨ (z1 = z2 ∧ m1 ≤ m2) then
      listGetN (listGet [] (listGet [] (listGet [] v2Upper z1) (z2 - z1)) m2) m1
    else
      listGetN (listGet [] (listGet [] (listGet [] v2Upper z2) (z1 - z2)) m1) m2
  let nV2 := (List.range (min q MCAP + 1)).map fun m1 =>
    (List.range (min (q - m1) MCAP + 1)).map fun m2 =>
      let side := q - m1 - m2
      (List.range (side + 1)).map fun dz1 =>
        let z1 := m1 + dz1
        (List.range (side - dz1 + 1)).map fun dz2 =>
          getV2U z1 m1 (m2 + dz2) m2
  { vs := nVs, v1 := nV1, v2 := nV2 }

/-- Round-0 (`is0 = true`) + Root Projection fused into ONE minimal pass (only `m = min z MCAP`!). -/
def step0AndRootCached (q : Nat) (tbl : PairTables) (st : PairStateFast) : Nat :=
  let esL := buildEsLayers st.vs q
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  let b16q := listGet [] tbl.b16 q
  let m16q := listGet [] tbl.m16 q
  -- Same initial nibble (weight 1/16): only need Vs[z][min z MCAP]
  let sSame := (List.range (q + 1)).foldl (fun acc z =>
    let mc := min z MCAP
    let rem := q - z
    let esr := listGet [] esL rem
    let e2r := listGet [] e2L rem
    let k2zm := listGet [] (listGet [] tbl.k20 z) mc
    let sqSzm := listGet [] (listGet [] tbl.sqS0 z) mc
    let vsVal := stepVsCellFast z k2zm sqSzm esr e2r
    acc + listGetN b16q z * vsVal) 0
  -- Distinct initial nibbles (weight 15/16): only need V2[z1][min z1 MCAP][z2][min z2 MCAP], exploit symmetry!
  let sDiff := (List.range (q / 2 + 1)).foldl (fun acc1 z1 =>
    let m1c := min z1 MCAP
    let m16z1 := listGet [] m16q z1
    (List.range (q - 2 * z1 + 1)).foldl (fun acc2 dz =>
      let z2 := z1 + dz
      let m2c := min z2 MCAP
      let rem := q - z1 - z2
      let e1r := listGet [] e1L rem
      let e2r := listGet [] e2L rem
      let (ts1, tI, tII) := computeS2Shared tbl true z1 z2 m2c e1r e2r
      let v2Val := evalS2FromShared tbl true z1 m1c ts1 tI tII
      let pm := listGetN m16z1 z2
      let mult := if z1 = z2 then 1 else 2
      acc2 + mult * pm * v2Val) acc1) 0
  min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

def iterMidCached (q : Nat) (tbl : PairTables) : Nat → PairStateFast → PairStateFast
  | 0, st => st
  | k + 1, st => iterMidCached q tbl k (stepPairMidCached q tbl st)

/-- Top-level cached runner for `q ≤ Q_PAIR`. -/
def runPairCached (q : Nat) (tbl : PairTables) : Nat :=
  step0AndRootCached q tbl (iterMidCached q tbl 10 (initPairStateFast q))

/-! ### 5. Exact Equivalence Proof: `runPairCached q buildPairTables = pairDPVal q` (`q ≤ Q_PAIR`) -/

private theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetN (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetN_map (f : Nat → Nat) (l : List Nat) {i : Nat} (hi : i < l.length) :
    listGetN (l.map f) i = f (listGetN l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetN (xs.take n) u = listGetN xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGet_take {α : Type} (d : α) (n u : Nat) (xs : List α) (hu : u < n) :
    listGet d (xs.take n) u = listGet d xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGetN_drop (n u : Nat) (xs : List Nat) :
    listGetN (xs.drop n) u = listGetN xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [listGetN]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGet_drop {α : Type} (d : α) (n u : Nat) (xs : List α) :
    listGet d (xs.drop n) u = listGet d xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [listGet]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetN_replicate (n v i : Nat) (hi : i < n) :
    listGetN (List.replicate n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_splitRows18 (r k u : Nat) (xs : List Nat) (hk : k < r) (hu : u ≤ Q_PAIR) :
    listGetN (listGet [] (splitRows18 r xs) k) u = listGetN xs (k * (Q_PAIR + 1) + u) := by
  induction r generalizing k xs with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero =>
      simp only [splitRows18, listGet, Nat.zero_mul, Nat.zero_add]
      exact listGetN_take (Q_PAIR + 1) u xs (by omega)
    | succ k' =>
      simp only [splitRows18, listGet]
      rw [ih k' (xs.drop (Q_PAIR + 1)) (Nat.lt_of_succ_lt_succ hk), listGetN_drop]
      congr 1; ring

private theorem listGetN_toList_eq_getD (arr : Array Nat) (i : Nat) :
    listGetN arr.toList i = arr.getD i 0 := by
  have hgen : ∀ (l : List Nat) (j : Nat), listGetN l j = l.getD j 0 := by
    intro l; induction l with
    | nil => intro j; cases j <;> rfl
    | cons a as ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  rw [hgen, Array.getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < arr.size
  · have hlt : i < arr.toList.length := by simpa using hi
    rw [dif_pos hi, List.getElem?_eq_getElem hlt]; rfl
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [dif_neg hi, List.getElem?_eq_none hge]; rfl

private theorem foldl_add_range (n : Nat) (f : Nat → Nat) :
    ∀ init, (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    omega

private theorem foldl_add_range' (lo len : Nat) (f : Nat → Nat) :
    ∀ init, (List.range' lo len).foldl (fun acc v => acc + f v) init =
      init + ∑ v ∈ Finset.Ico lo (lo + len), f v := by
  induction len generalizing lo with
  | zero => intro init; simp [List.range']
  | succ len ih =>
    intro init
    rw [List.range'_succ, List.foldl_cons, ih (lo + 1) (init + f lo)]
    have hico : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    omega

private theorem dotNat_eq_sum (xs ys : List Nat) (n : Nat) (hx : xs.length = n) (hy : ys.length = n) :
    dotNat xs ys = ∑ i ∈ Finset.range n, listGetN xs i * listGetN ys i := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [dotNat]
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
        rw [dotNat, ih as bs hx hy, Finset.sum_range_succ']
        simp only [listGetN, Nat.add_comm]

private theorem axpyNat_length (w : Nat) (acc row : List Nat) :
    (axpyNat w acc row).length = acc.length := by
  induction acc generalizing row with
  | nil => rfl
  | cons a as ih =>
    cases row with
    | nil => simp [axpyNat]
    | cons e es => simp [axpyNat, ih es]

private theorem listGetN_axpyNat (w : Nat) (acc row : List Nat) {k : Nat}
    (h1 : k < acc.length) (h2 : k < row.length) :
    listGetN (axpyNat w acc row) k = listGetN acc k + w * listGetN row k := by
  induction acc generalizing row k with
  | nil => simp at h1
  | cons a as ih =>
    cases row with
    | nil => simp at h2
    | cons e es =>
      cases k with
      | zero => rfl
      | succ k' => exact ih es (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Small `decide +kernel` checks for the 18-row precomputed arithmetic tables (`< 10 ms`). -/
private theorem choose17Tbl_ok :
    (List.range (Q_PAIR + 1)).all (fun n =>
      (List.range (n + 1)).all fun k =>
        decide (listGetN (listGet [] choose17Tbl n) k = n.choose k)) = true := by
  decide +kernel

private theorem pow15Tbl_ok :
    (List.range (Q_PAIR + 1)).all (fun k => decide (listGetN pow15Tbl k = 15 ^ k)) = true := by
  decide +kernel

private theorem pow14Tbl_ok :
    (List.range (Q_PAIR + 1)).all (fun k => decide (listGetN pow14Tbl k = 14 ^ k)) = true := by
  decide +kernel

private theorem pow16Tbl_ok :
    (List.range (Q_PAIR + 1)).all (fun k => decide (listGetN pow16Tbl k = 16 ^ k)) = true := by
  decide +kernel

private theorem choose17Tbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] choose17Tbl n) k = n.choose k := by
  have h1 := List.all_eq_true.mp choose17Tbl_ok n (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega)))

private theorem pow15Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow15Tbl k = 15 ^ k :=
  of_decide_eq_true (List.all_eq_true.mp pow15Tbl_ok k (List.mem_range.mpr (by omega)))

private theorem pow14Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow14Tbl k = 14 ^ k :=
  of_decide_eq_true (List.all_eq_true.mp pow14Tbl_ok k (List.mem_range.mpr (by omega)))

private theorem pow16Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow16Tbl k = 16 ^ k :=
  of_decide_eq_true (List.all_eq_true.mp pow16Tbl_ok k (List.mem_range.mpr (by omega)))

private theorem b16ExactTbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] b16ExactTbl n) k = b16Exact n k := by
  unfold b16ExactTbl b16Exact
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), listGetN_map_range (n + 1) _ (by omega)]
  rw [choose17Tbl_get hn hk, pow15Tbl_get (by omega)]
  unfold pow2ShiftTbl
  rw [listGetN_map_range (Q_PAIR + 1) _ (by omega)]

private theorem m16ExactTbl_get {n a b : Nat} (hn : n ≤ Q_PAIR) (hab : a + b ≤ n) :
    listGetN (listGet [] (listGet [] m16ExactTbl n) a) b = m16Exact n a b := by
  unfold m16ExactTbl m16Exact
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (n + 1) _ (by omega),
      listGetN_map_range (n - a + 1) _ (by omega)]
  rw [choose17Tbl_get hn (by omega), choose17Tbl_get (by omega) (by omega), pow14Tbl_get (by omega)]
  unfold pow2ShiftTbl
  rw [listGetN_map_range (Q_PAIR + 1) _ (by omega)]

private theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) {i : Nat}
    (hi : i < l.length) : listGet d2 (l.map f) i = f (listGet d1 l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem m16ExactTbl_len {n : Nat} (hn : n ≤ Q_PAIR) :
    (listGet [] m16ExactTbl n).length = n + 1 ∧
    ∀ a ≤ n, (listGet [] (listGet [] m16ExactTbl n) a).length = n - a + 1 := by
  unfold m16ExactTbl
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  refine ⟨by simp, fun a ha => ?_⟩
  rw [listGet_map_range [] (n + 1) _ (by omega)]; simp

private theorem buildKAB_zm_len (locTbl : List (List (List (List (List Nat)))))
    {z m : Nat} (hz : z ≤ Q_PAIR) :
    (buildKAB_zm locTbl z m).length = z + 1 ∧
    ∀ a ≤ z, (listGet [] (buildKAB_zm locTbl z m) a).length = z - a + 1 := by
  unfold buildKAB_zm; dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc]; exact m16ExactTbl_len hz
  · rw [if_neg hmc]
    refine ⟨by simp, fun a ha => ?_⟩
    rw [listGet_map_range [] (z + 1) _ (by omega)]; simp

private theorem buildKAB_zm_get (locTbl : List (List (List (List (List Nat)))))
    (locFn : Nat → Nat → Nat → Nat → Nat → Nat)
    (hloc : ∀ v bo op buPos up, v + bo + op ≤ 6 → buPos < 2 → up ≤ Q_PAIR →
      listGetABN (listGetAB [] (listGetAB [] (listGetAB [] (listGetAB [] locTbl v) bo) op) buPos) up =
        locFn v bo op buPos up)
    {z m a b : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (buildKAB_zm locTbl z m) a) b =
      if MCAP ≤ m then m16Exact z a b
      else
        let zm := z - m
        let s := ∑ v ∈ Finset.range (min m a + 1), ∑ bo ∈ Finset.range (min (m - v) b + 1),
          if (a - v) + (b - bo) ≤ zm then
            m.choose v * (m - v).choose bo * zm.choose (a - v) * (zm - (a - v)).choose (b - bo) *
              14 ^ (z - a - b) *
              locFn v bo (m - v - bo) (if bo < b then 1 else 0) (zm - (a - v) - (b - bo))
          else 0
        min (m16Exact z a b) (cdiv s (16 ^ z)) := by
  unfold buildKAB_zm; dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact m16ExactTbl_get hz hab
  · rw [if_neg hmc, if_neg hmc]
    rw [listGet_map_range [] (z + 1) _ (by omega),
        listGetN_map_range (z - a + 1) _ (by omega),
        m16ExactTbl_get hz hab, pow16Tbl_get hz]
    congr 2
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    have houter : ∀ (n : Nat), n ≤ min m a + 1 →
        (List.range n).foldl (fun acc1 v =>
          let au := a - v
          if z - m < au then acc1
          else
            let cv := listGetN (listGet [] choose17Tbl m) v
            let chmv := listGet [] choose17Tbl (m - v)
            let c_au := listGetN (listGet [] choose17Tbl (z - m)) au
            let chzm_au := listGet [] choose17Tbl (z - m - au)
            let locV := listGetAB [] locTbl v
            (List.range (min (m - v) b + 1)).foldl (fun acc2 bo =>
              let bu := b - bo
              if z - m < au + bu then acc2
              else
                let op := m - v - bo
                let up := z - m - au - bu
                let buPos := if bo < b then 1 else 0
                let lv := listGetABN (listGetAB [] (listGetAB [] (listGetAB [] locV bo) op) buPos) up
                acc2 + cv * listGetN chmv bo * c_au * listGetN chzm_au bu * listGetN pow14Tbl (z - a - b) * lv) acc1) 0 =
        ∑ v ∈ Finset.range n, ∑ bo ∈ Finset.range (min (m - v) b + 1),
          if (a - v) + (b - bo) ≤ z - m then
            m.choose v * (m - v).choose bo * (z - m).choose (a - v) * (z - m - (a - v)).choose (b - bo) *
              14 ^ (z - a - b) *
              locFn v bo (m - v - bo) (if bo < b then 1 else 0) (z - m - (a - v) - (b - bo))
          else 0 := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), Finset.sum_range_succ]
        dsimp only
        by_cases hau : z - m < a - n
        · rw [if_pos hau]
          have h0 : ∑ bo ∈ Finset.range (min (m - n) b + 1),
              (if (a - n) + (b - bo) ≤ z - m then
                m.choose n * (m - n).choose bo * (z - m).choose (a - n) * (z - m - (a - n)).choose (b - bo) *
                  14 ^ (z - a - b) *
                  locFn n bo (m - n - bo) (if bo < b then 1 else 0) (z - m - (a - n) - (b - bo))
               else 0) = 0 := Finset.sum_eq_zero fun bo _ => by rw [if_neg (by omega)]
          rw [h0, Nat.add_zero]
        · rw [if_neg hau]
          have hinner : ∀ (k : Nat), k ≤ min (m - n) b + 1 → ∀ (acc : Nat),
              (List.range k).foldl (fun acc2 bo =>
                if z - m < a - n + (b - bo) then acc2
                else
                  acc2 + listGetN (listGet [] choose17Tbl m) n *
                    listGetN (listGet [] choose17Tbl (m - n)) bo *
                    listGetN (listGet [] choose17Tbl (z - m)) (a - n) *
                    listGetN (listGet [] choose17Tbl (z - m - (a - n))) (b - bo) *
                    listGetN pow14Tbl (z - a - b) *
                    listGetABN (listGetAB [] (listGetAB [] (listGetAB [] (listGetAB [] locTbl n) bo)
                      (m - n - bo)) (if bo < b then 1 else 0)) (z - m - (a - n) - (b - bo))) acc =
              acc + ∑ bo ∈ Finset.range k,
                if (a - n) + (b - bo) ≤ z - m then
                  m.choose n * (m - n).choose bo * (z - m).choose (a - n) * (z - m - (a - n)).choose (b - bo) *
                    14 ^ (z - a - b) *
                    locFn n bo (m - n - bo) (if bo < b then 1 else 0) (z - m - (a - n) - (b - bo))
                else 0 := by
            intro k; induction k with
            | zero => intro _ acc; simp
            | succ k ihk =>
              intro hk acc
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega) acc,
                  Finset.sum_range_succ]
              by_cases hbu : z - m < a - n + (b - k)
              · rw [if_pos hbu, if_neg (show ¬((a - n) + (b - k) ≤ z - m) by omega), Nat.add_zero]
              · rw [if_neg hbu, if_pos (show (a - n) + (b - k) ≤ z - m by omega)]
                rw [choose17Tbl_get (by omega) (by omega),
                    choose17Tbl_get (by omega) (by omega),
                    choose17Tbl_get (by omega) (by omega),
                    choose17Tbl_get (by omega) (by omega),
                    pow14Tbl_get (by omega),
                    hloc n k (m - n - k) (if k < b then 1 else 0) (z - m - (a - n) - (b - k))
                      (by omega) (by split_ifs <;> omega) (by omega)]
                omega
          exact hinner (min (m - n) b + 1) le_rfl _
    exact houter (min m a + 1) le_rfl

theorem buildK1AB_z_get (is0 : Bool) {z m a b : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (buildK1AB_z is0 z) m) a) b = k1ABEntry is0 z m a b := by
  unfold buildK1AB_z k1ABEntry
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  exact buildKAB_zm_get _ (loc1AB256 is0) (fun v bo op buPos up h1 h2 h3 => by
    cases is0 <;> (unfold loc1AB256; simp only [h1, h2, h3, and_self, ↓reduceIte])) hz hm hab

theorem buildK2AB_z_get (is0 : Bool) {z m a b : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (buildK2AB_z is0 z) m) a) b = k2ABEntry is0 z m a b := by
  unfold buildK2AB_z k2ABEntry
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  exact buildKAB_zm_get _ (loc2AB256 is0) (fun v bo op buPos up h1 h2 h3 => by
    cases is0 <;> (unfold loc2AB256; simp only [h1, h2, h3, and_self, ↓reduceIte])) hz hm hab

theorem buildK1ABTbl_get (is0 : Bool) {z m a b : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] (buildK1ABTbl is0) z) m) a) b = k1ABEntry is0 z m a b := by
  unfold buildK1ABTbl
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildK1AB_z_get is0 hz hm hab

theorem buildK2ABTbl_get (is0 : Bool) {z m a b : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] (buildK2ABTbl is0) z) m) a) b = k2ABEntry is0 z m a b := by
  unfold buildK2ABTbl
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildK2AB_z_get is0 hz hm hab

theorem buildK1ABDiag_get (is0 : Bool) {z a b : Nat} (hz : z ≤ Q_PAIR) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (buildK1ABDiag is0) z) a) b = k1ABEntry is0 z (min z MCAP) a b := by
  unfold buildK1ABDiag k1ABEntry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildKAB_zm_get _ (loc1AB256 is0) (fun v bo op buPos up h1 h2 h3 => by
    cases is0 <;> (unfold loc1AB256; simp only [h1, h2, h3, and_self, ↓reduceIte])) hz le_rfl hab

theorem buildK2ABDiag_get (is0 : Bool) {z a b : Nat} (hz : z ≤ Q_PAIR) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (buildK2ABDiag is0) z) a) b = k2ABEntry is0 z (min z MCAP) a b := by
  unfold buildK2ABDiag k2ABEntry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildKAB_zm_get _ (loc2AB256 is0) (fun v bo op buPos up h1 h2 h3 => by
    cases is0 <;> (unfold loc2AB256; simp only [h1, h2, h3, and_self, ↓reduceIte])) hz le_rfl hab

private theorem buildK1AB_z_len (is0 : Bool) {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (buildK1AB_z is0 z) m).length = z + 1 ∧
    ∀ a ≤ z, (listGet [] (listGet [] (buildK1AB_z is0 z) m) a).length = z - a + 1 := by
  unfold buildK1AB_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  exact buildKAB_zm_len _ hz

private theorem buildK2AB_z_len (is0 : Bool) {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (buildK2AB_z is0 z) m).length = z + 1 ∧
    ∀ a ≤ z, (listGet [] (listGet [] (buildK2AB_z is0 z) m) a).length = z - a + 1 := by
  unfold buildK2AB_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  exact buildKAB_zm_len _ hz

private theorem glCellIdx_lt_28 {v o : Nat} (hvo : v + o ≤ 6) : glCellIdx v o < 28 := by
  unfold glCellIdx
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> omega

private theorem buildK1Tbl_get (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] (buildK1Tbl is0) z) m) j = k1Entry is0 z m j := by
  unfold buildK1Tbl k1Entry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact b16ExactTbl_get hz hj
  · rw [if_neg hmc, if_neg hmc]
    rw [listGetN_map_range (z + 1) _ (by omega), b16ExactTbl_get hz hj, pow16Tbl_get hz]
    congr 2
    rw [foldl_add_range', Nat.zero_add]
    have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
        Finset.Icc (j - (z - m)) (min m j) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
    rw [hico]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hv
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    rw [choose17Tbl_get (by omega) hv.2.1, choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
    congr 1
    have hvo : v + (m - v) ≤ 6 := by omega
    have hu : (z - m) - (j - v) ≤ Q_PAIR := by omega
    rw [listGetN_splitRows18 28 _ _ _ (glCellIdx_lt_28 hvo) hu]
    unfold loc1GL256
    cases is0
    · simp only [Bool.false_eq_true, ↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]
    · simp only [↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]

private theorem buildK2Tbl_get (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] (buildK2Tbl is0) z) m) j = k2Entry is0 z m j := by
  unfold buildK2Tbl k2Entry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact b16ExactTbl_get hz hj
  · rw [if_neg hmc, if_neg hmc]
    rw [listGetN_map_range (z + 1) _ (by omega), b16ExactTbl_get hz hj, pow16Tbl_get hz]
    congr 2
    rw [foldl_add_range', Nat.zero_add]
    have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
        Finset.Icc (j - (z - m)) (min m j) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
    rw [hico]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hv
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    rw [choose17Tbl_get (by omega) hv.2.1, choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
    congr 1
    have hvo : v + (m - v) ≤ 6 := by omega
    have hu : (z - m) - (j - v) ≤ Q_PAIR := by omega
    rw [listGetN_splitRows18 28 _ _ _ (glCellIdx_lt_28 hvo) hu]
    unfold loc2GL256
    cases is0
    · simp only [Bool.false_eq_true, ↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]
    · simp only [↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]

private theorem buildSqLocM2Tbl_get {v o u : Nat} (hvo : v + o ≤ 6) (hu : u ≤ Q_PAIR) :
    listGetN (listGet [] (listGet [] buildSqLocM2Tbl v) o) u = sqLocM2 v o u := by
  unfold buildSqLocM2Tbl sqLocM2
  rw [listGet_map_range [] 7 _ (by omega), listGet_map_range [] (7 - v) _ (by omega)]
  have hlen_arr : loc2ArrM.toList.length = 28 * (Q_PAIR + 1) := by decide
  have hlen_row : (listGet [] (splitRows18 28 loc2ArrM.toList) (glCellIdx v o)).length = Q_PAIR + 1 := by
    have hgen : ∀ (r k : Nat) (xs : List Nat), k < r → r * (Q_PAIR + 1) ≤ xs.length →
        (listGet [] (splitRows18 r xs) k).length = Q_PAIR + 1 := by
      intro r; induction r with
      | zero => intro _ _ hk; omega
      | succ r ih =>
        intro k xs hk hlen
        rw [Nat.succ_mul] at hlen
        cases k with
        | zero =>
          simp only [splitRows18, listGet, List.length_take]
          exact Nat.min_eq_left (by omega)
        | succ k' =>
          simp only [splitRows18, listGet]
          exact ih k' (xs.drop (Q_PAIR + 1)) (Nat.lt_of_succ_lt_succ hk) (by rw [List.length_drop]; omega)
    exact hgen 28 (glCellIdx v o) loc2ArrM.toList (glCellIdx_lt_28 hvo) (by omega)
  rw [listGetN_map _ _ (by omega), listGetN_splitRows18 28 _ _ _ (glCellIdx_lt_28 hvo) hu,
    listGetN_toList_eq_getD]
  unfold loc2GL256
  rw [if_pos ⟨hvo, hu⟩]; rfl

theorem buildSqSTbl_get (is0 : Bool) {z m a b : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] (buildSqSTbl (buildK2ABTbl is0)) z) m) a) b =
      sqSEntry is0 z m a b := by
  have hlenZ : (buildK2ABTbl is0).length = Q_PAIR + 1 := by simp [buildK2ABTbl]
  have hgetZ : listGet [] (buildK2ABTbl is0) z = buildK2AB_z is0 z := by
    unfold buildK2ABTbl; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  have hlenM : (buildK2AB_z is0 z).length = min z MCAP + 1 := by simp [buildK2AB_z]
  have ⟨hlenA, hlenB⟩ := buildK2AB_z_len is0 hz hm
  unfold buildSqSTbl buildSqSTbl_z sqSEntry
  rw [listGet_map [] [] _ (buildK2ABTbl is0) (by rw [hlenZ]; omega), hgetZ,
      listGet_map [] [] _ (buildK2AB_z is0 z) (by rw [hlenM]; omega),
      listGet_map [] [] _ _ (by rw [hlenA]; omega),
      listGetN_map _ _ (by rw [hlenB a (by omega)]; omega)]
  rw [buildK2AB_z_get is0 hz hm hab]

theorem buildSqS0Diag_get (is0 : Bool) {z a b : Nat} (hz : z ≤ Q_PAIR) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (buildSqS0Diag (buildK2ABDiag is0)) z) a) b =
      sqSEntry is0 z (min z MCAP) a b := by
  have hlenZ : (buildK2ABDiag is0).length = Q_PAIR + 1 := by simp [buildK2ABDiag]
  have hgetZ : listGet [] (buildK2ABDiag is0) z = buildKAB_zm (if is0 then loc2AB0Tbl else loc2ABMTbl) z (min z MCAP) := by
    unfold buildK2ABDiag; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  have ⟨hlenA, hlenB⟩ := buildKAB_zm_len (if is0 then loc2AB0Tbl else loc2ABMTbl) (m := min z MCAP) hz
  unfold buildSqS0Diag sqSEntry
  rw [listGet_map [] [] _ (buildK2ABDiag is0) (by rw [hlenZ]; omega), hgetZ,
      listGet_map [] [] _ _ (by rw [hlenA]; omega),
      listGetN_map _ _ (by rw [hlenB a (by omega)]; omega)]
  have h := buildK2ABDiag_get is0 hz hab
  rw [hgetZ] at h
  rw [h]

private theorem bpt_b16 : buildPairTables.b16 = b16ExactTbl := rfl
private theorem bpt_m16 : buildPairTables.m16 = m16ExactTbl := rfl
private theorem bpt_ch : buildPairTables.ch = choose17Tbl := rfl
private theorem bpt_p15 : buildPairTables.p15 = pow15Tbl := rfl
private theorem bpt_p16 : buildPairTables.p16 = pow16Tbl := rfl
private theorem bpt_k10 : buildPairTables.k10 = buildK1Tbl true := rfl
private theorem bpt_k1M : buildPairTables.k1M = buildK1Tbl false := rfl
private theorem bpt_k20 : buildPairTables.k20 = buildK2Tbl true := rfl
private theorem bpt_k2M : buildPairTables.k2M = buildK2Tbl false := rfl
private theorem bpt_k1AB0 : buildPairTables.k1AB0 = buildK1ABTbl true := rfl
private theorem bpt_k1ABM : buildPairTables.k1ABM = buildK1ABTbl false := rfl
private theorem bpt_sqLoc : buildPairTables.sqLoc = buildSqLocM2Tbl := rfl
private theorem bpt_sqS0 : buildPairTables.sqS0 = buildSqSTbl (buildK2ABTbl true) := rfl
private theorem bpt_sqSM : buildPairTables.sqSM = buildSqSTbl (buildK2ABTbl false) := rfl

/-! #### Invariant `StateRel q st stF` & Layer Equivalence Proofs -/

def StateRel (q : Nat) (st : PairState) (stF : PairStateFast) : Prop :=
  (stF.vs.length = q + 1) ∧
  (∀ z ≤ q, (listGet [] stF.vs z).length = min z MCAP + 1) ∧
  (∀ z ≤ q, ∀ m ≤ min z MCAP, listGetN (listGet [] stF.vs z) m = st.vs z m) ∧
  (stF.v1.length = q + 1) ∧
  (∀ z ≤ q, (listGet [] stF.v1 z).length = min z MCAP + 1) ∧
  (∀ z ≤ q, ∀ m1 ≤ min z MCAP, (listGet [] (listGet [] stF.v1 z) m1).length = min z MCAP + 1) ∧
  (∀ z ≤ q, ∀ m1 ≤ min z MCAP, ∀ m2 ≤ min z MCAP,
    listGetN (listGet [] (listGet [] stF.v1 z) m1) m2 = st.v1 z m1 m2) ∧
  (stF.v2.length = min q MCAP + 1) ∧
  (∀ m1 ≤ min q MCAP, (listGet [] stF.v2 m1).length = min (q - m1) MCAP + 1) ∧
  (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
    (listGet [] (listGet [] stF.v2 m1) m2).length = q - m1 - m2 + 1) ∧
  (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP, ∀ dz1 ≤ q - m1 - m2,
    (listGet [] (listGet [] (listGet [] stF.v2 m1) m2) dz1).length = q - m1 - m2 - dz1 + 1) ∧
  (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP, ∀ dz1 ≤ q - m1 - m2, ∀ dz2 ≤ q - m1 - m2 - dz1,
    listGetN (listGet [] (listGet [] (listGet [] stF.v2 m1) m2) dz1) dz2 =
      st.v2 (m1 + dz1) m1 (m2 + dz2) m2)

private theorem initPairState_rel (q : Nat) : StateRel q initPairState (initPairStateFast q) := by
  refine ⟨by simp [initPairStateFast], ?_, ?_, by simp [initPairStateFast], ?_, ?_, ?_,
    by simp [initPairStateFast], ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_take, List.length_map, List.length_range]
    omega
  · intro z hz m hm
    simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (q + 1) _ (by omega), listGetN_take _ _ _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega), Nat.min_eq_left (hm.trans (min_le_right _ _))]
  · intro z hz
    simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_take, List.length_map, List.length_range]
    omega
  · intro z hz m1 hm1
    simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega)]
    have hlt : m1 < (((List.range (MCAP + 1)).map (fun m1 => (List.range (MCAP + 1)).map fun m2 =>
        pRnd1 (listGetN ((List.range (MCAP + 1)).map tvL1_256) m1 * listGetN ((List.range (MCAP + 1)).map tvL1_256) m2))).take (min z MCAP + 1)).length := by
      rw [List.length_take, List.length_map, List.length_range]; omega
    have hmap : ∀ {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) (i : Nat), i < l.length →
        listGet d2 (l.map f) i = f (listGet d1 l i) := by
      intro α β d1 d2 f l; induction l with
      | nil => intro i hi; simp at hi
      | cons a as ih => intro i hi; cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
    rw [hmap [] [] _ _ m1 hlt, listGet_take [] _ _ _ (by omega), listGet_map_range [] (MCAP + 1) _ (by omega)]
    rw [List.length_take, List.length_map, List.length_range]; omega
  · intro z hz m1 hm1 m2 hm2
    simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (q + 1) _ (by omega)]
    have hmap : ∀ {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) (i : Nat), i < l.length →
        listGet d2 (l.map f) i = f (listGet d1 l i) := by
      intro α β d1 d2 f l; induction l with
      | nil => intro i hi; simp at hi
      | cons a as ih => intro i hi; cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
    have hlt : m1 < (((List.range (MCAP + 1)).map (fun m1 => (List.range (MCAP + 1)).map fun m2 =>
        pRnd1 (listGetN ((List.range (MCAP + 1)).map tvL1_256) m1 * listGetN ((List.range (MCAP + 1)).map tvL1_256) m2))).take (min z MCAP + 1)).length := by
      rw [List.length_take, List.length_map, List.length_range]; omega
    rw [hmap [] [] _ _ m1 hlt, listGet_take [] _ _ _ (by omega), listGet_map_range [] (MCAP + 1) _ (by omega),
        listGetN_take _ _ _ (by omega), listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega), listGetN_map_range (MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)), Nat.min_eq_left (hm2.trans (min_le_right _ _))]
  · intro m1 hm1
    simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2
    simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1
    simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega), List.length_replicate]
  · intro m1 hm1 m2 hm2 dz1 hdz1 dz2 hdz2
    simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega),
        listGetN_replicate _ _ _ (by omega),
        listGet_map_range [] (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)), Nat.min_eq_left (hm2.trans (min_le_right _ _))]

/-! #### Structural Layer Indexing Lemmas for `Es`, `E1`, `E2` -/

private theorem stepRow16_length (r0 r1 : List Nat) : (stepRow16 r0 r1).length = min r0.length r1.length := by
  induction r0 generalizing r1 with
  | nil => simp [stepRow16]
  | cons a as ih =>
    cases r1 with
    | nil => simp [stepRow16]
    | cons b bs => simp [stepRow16, ih bs]

private theorem listGetN_stepRow16 (r0 r1 : List Nat) {m : Nat} (h0 : m < r0.length) (h1 : m < r1.length) :
    listGetN (stepRow16 r0 r1) m = cdiv (listGetN r1 m + 15 * listGetN r0 m) 16 := by
  induction r0 generalizing r1 m with
  | nil => simp at h0
  | cons a as ih =>
    cases r1 with
    | nil => simp at h1
    | cons b bs =>
      cases m with
      | zero => rfl
      | succ m' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepEsLayer_length (ls : List (List Nat)) : (stepEsLayer ls).length = ls.length - 1 := by
  induction ls with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs => simp only [stepEsLayer, List.length_cons, ih]; omega

private theorem listGet_stepEsLayer (ls : List (List Nat)) {z : Nat} (hz : z + 1 < ls.length) :
    listGet [] (stepEsLayer ls) z = stepRow16 (listGet [] ls z) (listGet [] ls (z + 1)) := by
  induction ls generalizing z with
  | nil => simp at hz
  | cons r0 rest ih =>
    cases rest with
    | nil => simp at hz
    | cons r1 rs =>
      cases z with
      | zero => rfl
      | succ z' => exact ih (Nat.lt_of_succ_lt_succ hz)

private theorem buildEsLayers_spec (vs : Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List Nat)) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = q - (n - rem) + 1 →
      (∀ z ≤ q - (n - rem), (listGet [] cur z).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m ≤ min z MCAP, listGetN (listGet [] cur z) m = esStep vs (n - rem) z m) →
      ∀ r ≤ rem, ∀ z ≤ q - (n - rem + r), ∀ m ≤ min z MCAP,
        listGetN (listGet [] (listGet [] (buildEsLayers cur rem) r) z) m = esStep vs (n - rem + r) z m := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ hval r hr z hz m hm
    have hr0 : r = 0 := by omega
    subst hr0; simpa [buildEsLayers, listGet] using hval z hz m hm
  | succ rem ih =>
    intro cur n hle hnq hlen hrow hval r hr z hz m hm
    cases r with
    | zero => simpa [buildEsLayers, listGet] using hval z hz m hm
    | succ r' =>
      simp only [buildEsLayers, listGet]
      have hlen' : (stepEsLayer cur).length = q - (n - rem) + 1 := by
        rw [stepEsLayer_length, hlen]; omega
      have hrow' : ∀ z' ≤ q - (n - rem), (listGet [] (stepEsLayer cur) z').length = min z' MCAP + 1 := by
        intro z' hz'
        rw [listGet_stepEsLayer cur (by omega), stepRow16_length, hrow z' (by omega), hrow (z' + 1) (by omega)]
        omega
      have hval' : ∀ z' ≤ q - (n - rem), ∀ m' ≤ min z' MCAP,
          listGetN (listGet [] (stepEsLayer cur) z') m' = esStep vs (n - rem) z' m' := by
        intro z' hz' m' hm'
        rw [listGet_stepEsLayer cur (by omega), listGetN_stepRow16 _ _ (by rw [hrow z' (by omega)]; omega)
          (by rw [hrow (z' + 1) (by omega)]; omega)]
        rw [hval (z' + 1) (by omega) m' (by omega), hval z' (by omega) m' hm']
        rw [show n - rem = (n - (rem + 1)) + 1 by omega]; rfl
      have hres := ih (stepEsLayer cur) n (by omega) hnq hlen' hrow' hval' r' (by omega) z (by omega) m hm
      rwa [show n - rem + r' = n - (rem + 1) + (r' + 1) by omega] at hres

private theorem buildEsLayers_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem z m : Nat} (hrem : rem ≤ q) (hz : z ≤ q - rem) (hm : m ≤ min z MCAP) :
    listGetN (listGet [] (listGet [] (buildEsLayers stF.vs q) rem) z) m = esStep st.vs rem z m := by
  have h := buildEsLayers_spec st.vs q q stF.vs q le_rfl le_rfl (by simpa using hrel.1)
    (by simpa using hrel.2.1) (by simpa [esStep] using hrel.2.2.1) rem hrem z (by omega) m hm
  simpa using h

private theorem stepMat16_length (m0 m1 : List (List Nat)) :
    (stepMat16 m0 m1).length = min m0.length m1.length := by
  induction m0 generalizing m1 with
  | nil => simp [stepMat16]
  | cons a as ih =>
    cases m1 with
    | nil => simp [stepMat16]
    | cons b bs => simp [stepMat16, ih bs]

private theorem listGet_stepMat16 (m0 m1 : List (List Nat)) {i : Nat} (h0 : i < m0.length) (h1 : i < m1.length) :
    listGet [] (stepMat16 m0 m1) i = stepRow16 (listGet [] m0 i) (listGet [] m1 i) := by
  induction m0 generalizing m1 i with
  | nil => simp at h0
  | cons a as ih =>
    cases m1 with
    | nil => simp at h1
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepE1Layer_length (ls : List (List (List Nat))) : (stepE1Layer ls).length = ls.length - 1 := by
  induction ls with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs => simp only [stepE1Layer, List.length_cons, ih]; omega

private theorem listGet_stepE1Layer (ls : List (List (List Nat))) {z : Nat} (hz : z + 1 < ls.length) :
    listGet [] (stepE1Layer ls) z = stepMat16 (listGet [] ls z) (listGet [] ls (z + 1)) := by
  induction ls generalizing z with
  | nil => simp at hz
  | cons r0 rest ih =>
    cases rest with
    | nil => simp at hz
    | cons r1 rs =>
      cases z with
      | zero => rfl
      | succ z' => exact ih (Nat.lt_of_succ_lt_succ hz)

private theorem buildE1Layers_spec (v1 : Nat → Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List (List Nat))) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = q - (n - rem) + 1 →
      (∀ z ≤ q - (n - rem), (listGet [] cur z).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m1 ≤ min z MCAP, (listGet [] (listGet [] cur z) m1).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m1 ≤ min z MCAP, ∀ m2 ≤ min z MCAP,
        listGetN (listGet [] (listGet [] cur z) m1) m2 = e1Step v1 (n - rem) z m1 m2) →
      ∀ r ≤ rem, ∀ z ≤ q - (n - rem + r), ∀ m1 ≤ min z MCAP, ∀ m2 ≤ min z MCAP,
        listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers cur rem) r) z) m1) m2 =
          e1Step v1 (n - rem + r) z m1 m2 := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ _ hval r hr z hz m1 hm1 m2 hm2
    have hr0 : r = 0 := by omega
    subst hr0; simpa [buildE1Layers, listGet] using hval z hz m1 hm1 m2 hm2
  | succ rem ih =>
    intro cur n hle hnq hlen hrow1 hrow2 hval r hr z hz m1 hm1 m2 hm2
    cases r with
    | zero => simpa [buildE1Layers, listGet] using hval z hz m1 hm1 m2 hm2
    | succ r' =>
      simp only [buildE1Layers, listGet]
      have hlen' : (stepE1Layer cur).length = q - (n - rem) + 1 := by
        rw [stepE1Layer_length, hlen]; omega
      have hrow1' : ∀ z' ≤ q - (n - rem), (listGet [] (stepE1Layer cur) z').length = min z' MCAP + 1 := by
        intro z' hz'
        rw [listGet_stepE1Layer cur (by omega), stepMat16_length, hrow1 z' (by omega), hrow1 (z' + 1) (by omega)]
        omega
      have hrow2' : ∀ z' ≤ q - (n - rem), ∀ m1' ≤ min z' MCAP,
          (listGet [] (listGet [] (stepE1Layer cur) z') m1').length = min z' MCAP + 1 := by
        intro z' hz' m1' hm1'
        rw [listGet_stepE1Layer cur (by omega),
            listGet_stepMat16 _ _ (by rw [hrow1 z' (by omega)]; omega) (by rw [hrow1 (z' + 1) (by omega)]; omega),
            stepRow16_length, hrow2 z' (by omega) m1' hm1', hrow2 (z' + 1) (by omega) m1' (by omega)]
        omega
      have hval' : ∀ z' ≤ q - (n - rem), ∀ m1' ≤ min z' MCAP, ∀ m2' ≤ min z' MCAP,
          listGetN (listGet [] (listGet [] (stepE1Layer cur) z') m1') m2' = e1Step v1 (n - rem) z' m1' m2' := by
        intro z' hz' m1' hm1' m2' hm2'
        rw [listGet_stepE1Layer cur (by omega),
            listGet_stepMat16 _ _ (by rw [hrow1 z' (by omega)]; omega) (by rw [hrow1 (z' + 1) (by omega)]; omega),
            listGetN_stepRow16 _ _ (by rw [hrow2 z' (by omega) m1' hm1']; omega)
              (by rw [hrow2 (z' + 1) (by omega) m1' (by omega)]; omega)]
        rw [hval (z' + 1) (by omega) m1' (by omega) m2' (by omega), hval z' (by omega) m1' hm1' m2' hm2']
        rw [show n - rem = (n - (rem + 1)) + 1 by omega]; rfl
      have hres := ih (stepE1Layer cur) n (by omega) hnq hlen' hrow1' hrow2' hval' r' (by omega) z (by omega) m1 hm1 m2 hm2
      rwa [show n - rem + r' = n - (rem + 1) + (r' + 1) by omega] at hres

private theorem buildE1Layers_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem z m1 m2 : Nat} (hrem : rem ≤ q) (hz : z ≤ q - rem)
    (hm1 : m1 ≤ min z MCAP) (hm2 : m2 ≤ min z MCAP) :
    listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) rem) z) m1) m2 =
      e1Step st.v1 rem z m1 m2 := by
  have h := buildE1Layers_spec st.v1 q q stF.v1 q le_rfl le_rfl (by simpa using hrel.2.2.2.1)
    (by simpa using hrel.2.2.2.2.1) (by simpa using hrel.2.2.2.2.2.1)
    (by simpa [e1Step] using hrel.2.2.2.2.2.2.1) rem hrem z (by omega) m1 hm1 m2 hm2
  simpa using h

private theorem zipRow16_length (r0 r1 : List Nat) :
    (zipRow16 r0 r1).length = min (r0.length - 1) r1.length := by
  induction r0 generalizing r1 with
  | nil => simp [zipRow16]
  | cons a rest ih =>
    cases rest with
    | nil => simp [zipRow16]
    | cons a' as =>
      cases r1 with
      | nil => simp [zipRow16]
      | cons b bs =>
        simp only [zipRow16, List.length_cons, ih bs]; omega

private theorem listGetN_zipRow16 (r0 r1 : List Nat) {j : Nat}
    (h0 : j + 1 < r0.length) (h1 : j < r1.length) :
    listGetN (zipRow16 r0 r1) j =
      cdiv (listGetN r1 j + listGetN r0 (j + 1) + 14 * listGetN r0 j) 16 := by
  induction r0 generalizing r1 j with
  | nil => simp at h0
  | cons a rest ih =>
    cases rest with
    | nil => simp at h0
    | cons a' as =>
      cases r1 with
      | nil => simp at h1
      | cons b bs =>
        cases j with
        | zero => rfl
        | succ j' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepTri_length (tri : List (List Nat)) : (stepTri tri).length = tri.length - 1 := by
  induction tri with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs => simp only [stepTri, List.length_cons, ih]; omega

private theorem listGet_stepTri (tri : List (List Nat)) {i : Nat} (hi : i + 1 < tri.length) :
    listGet [] (stepTri tri) i = zipRow16 (listGet [] tri i) (listGet [] tri (i + 1)) := by
  induction tri generalizing i with
  | nil => simp at hi
  | cons r0 rest ih =>
    cases rest with
    | nil => simp at hi
    | cons r1 rs =>
      cases i with
      | zero => rfl
      | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem buildE2Layers_spec (v2 : Nat → Nat → Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List (List (List Nat)))) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = min q MCAP + 1 →
      (∀ m1 ≤ min q MCAP, (listGet [] cur m1).length = min (q - m1) MCAP + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        (listGet [] (listGet [] cur m1) m2).length = q - (n - rem) - m1 - m2 + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        ∀ dz1 ≤ q - (n - rem) - m1 - m2,
          (listGet [] (listGet [] (listGet [] cur m1) m2) dz1).length =
            q - (n - rem) - m1 - m2 - dz1 + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        ∀ dz1 ≤ q - (n - rem) - m1 - m2, ∀ dz2 ≤ q - (n - rem) - m1 - m2 - dz1,
          listGetN (listGet [] (listGet [] (listGet [] cur m1) m2) dz1) dz2 =
            e2Step v2 (n - rem) (m1 + dz1) m1 (m2 + dz2) m2) →
      ∀ r ≤ rem, ∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem + r) ≤ q →
        (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2).length =
          q - (n - rem + r) - m1 - m2 + 1 ∧
        (∀ dz1 ≤ q - (n - rem + r) - m1 - m2,
          (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2) dz1).length =
            q - (n - rem + r) - m1 - m2 - dz1 + 1) ∧
        (∀ dz1 ≤ q - (n - rem + r) - m1 - m2, ∀ dz2 ≤ q - (n - rem + r) - m1 - m2 - dz1,
          listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2) dz1) dz2 =
            e2Step v2 (n - rem + r) (m1 + dz1) m1 (m2 + dz2) m2) := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ htlen hrlen hval r hr m1 hm1 m2 hm2 hsum
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [buildE2Layers, listGet, Nat.add_zero]
    exact ⟨htlen m1 hm1 m2 hm2 hsum, hrlen m1 hm1 m2 hm2 hsum, hval m1 hm1 m2 hm2 hsum⟩
  | succ rem ih =>
    intro cur n hle hnq hlen1 hlen2 htlen hrlen hval r hr m1 hm1 m2 hm2 hsum
    cases r with
    | zero =>
      simp only [buildE2Layers, listGet, Nat.add_zero]
      exact ⟨htlen m1 hm1 m2 hm2 hsum, hrlen m1 hm1 m2 hm2 hsum, hval m1 hm1 m2 hm2 hsum⟩
    | succ r' =>
      simp only [buildE2Layers, listGet]
      have hget_step : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP,
          listGet [] (listGet [] (stepE2Layer cur) m1') m2' =
            stepTri (listGet [] (listGet [] cur m1') m2') := by
        intro m1' hm1' m2' hm2'
        unfold stepE2Layer
        rw [listGet_map [] [] _ cur (by omega),
            listGet_map [] [] stepTri (listGet [] cur m1') (by rw [hlen2 m1' hm1']; omega)]
      have hlen1' : (stepE2Layer cur).length = min q MCAP + 1 := by
        unfold stepE2Layer; rw [List.length_map, hlen1]
      have hlen2' : ∀ m1' ≤ min q MCAP, (listGet [] (stepE2Layer cur) m1').length = min (q - m1') MCAP + 1 := by
        intro m1' hm1'
        unfold stepE2Layer
        rw [listGet_map [] [] _ cur (by omega), List.length_map, hlen2 m1' hm1']
      have htlen' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          (listGet [] (listGet [] (stepE2Layer cur) m1') m2').length = q - (n - rem) - m1' - m2' + 1 := by
        intro m1' hm1' m2' hm2' hs
        rw [hget_step m1' hm1' m2' hm2', stepTri_length, htlen m1' hm1' m2' hm2' (by omega)]
        omega
      have hrlen' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          ∀ dz1 ≤ q - (n - rem) - m1' - m2',
            (listGet [] (listGet [] (listGet [] (stepE2Layer cur) m1') m2') dz1).length =
              q - (n - rem) - m1' - m2' - dz1 + 1 := by
        intro m1' hm1' m2' hm2' hs dz1 hdz1
        rw [hget_step m1' hm1' m2' hm2',
            listGet_stepTri _ (by rw [htlen m1' hm1' m2' hm2' (by omega)]; omega),
            zipRow16_length,
            hrlen m1' hm1' m2' hm2' (by omega) dz1 (by omega),
            hrlen m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega)]
        omega
      have hval' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          ∀ dz1 ≤ q - (n - rem) - m1' - m2', ∀ dz2 ≤ q - (n - rem) - m1' - m2' - dz1,
            listGetN (listGet [] (listGet [] (listGet [] (stepE2Layer cur) m1') m2') dz1) dz2 =
              e2Step v2 (n - rem) (m1' + dz1) m1' (m2' + dz2) m2' := by
        intro m1' hm1' m2' hm2' hs dz1 hdz1 dz2 hdz2
        rw [hget_step m1' hm1' m2' hm2',
            listGet_stepTri _ (by rw [htlen m1' hm1' m2' hm2' (by omega)]; omega),
            listGetN_zipRow16 _ _ (by rw [hrlen m1' hm1' m2' hm2' (by omega) dz1 (by omega)]; omega)
              (by rw [hrlen m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega)]; omega)]
        rw [hval m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega) dz2 (by omega),
            hval m1' hm1' m2' hm2' (by omega) dz1 (by omega) (dz2 + 1) (by omega),
            hval m1' hm1' m2' hm2' (by omega) dz1 (by omega) dz2 (by omega)]
        rw [show n - rem = (n - (rem + 1)) + 1 by omega,
            show m1' + (dz1 + 1) = (m1' + dz1) + 1 by omega,
            show m2' + (dz2 + 1) = (m2' + dz2) + 1 by omega]
        rfl
      have hres := ih (stepE2Layer cur) n (by omega) hnq hlen1' hlen2' htlen' hrlen' hval'
        r' (by omega) m1 hm1 m2 hm2 (by omega)
      have heq : n - rem + r' = n - (rem + 1) + (r' + 1) := by omega
      rwa [heq] at hres

private theorem buildE2Layers_all {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem m1 m2 : Nat}
    (hrem : rem ≤ q) (hm1 : m1 ≤ min q MCAP) (hm2 : m2 ≤ min (q - m1) MCAP) (hsum : m1 + m2 + rem ≤ q) :
    (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2).length = q - rem - m1 - m2 + 1 ∧
    (∀ dz1 ≤ q - rem - m1 - m2,
      (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2) dz1).length =
        q - rem - m1 - m2 - dz1 + 1) ∧
    (∀ dz1 ≤ q - rem - m1 - m2, ∀ dz2 ≤ q - rem - m1 - m2 - dz1,
      listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2) dz1) dz2 =
        e2Step st.v2 rem (m1 + dz1) m1 (m2 + dz2) m2) := by
  have h := buildE2Layers_spec st.v2 q q stF.v2 q le_rfl le_rfl
    hrel.2.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.1
    (fun m1 hm1 m2 hm2 _ => by simpa using hrel.2.2.2.2.2.2.2.2.2.1 m1 hm1 m2 hm2)
    (fun m1 hm1 m2 hm2 _ dz1 hdz1 => by simpa using hrel.2.2.2.2.2.2.2.2.2.2.1 m1 hm1 m2 hm2 dz1 (by omega))
    (fun m1 hm1 m2 hm2 _ dz1 hdz1 dz2 hdz2 => by
      simpa [e2Step] using hrel.2.2.2.2.2.2.2.2.2.2.2 m1 hm1 m2 hm2 dz1 (by omega) dz2 (by omega))
    rem hrem m1 hm1 m2 hm2 (by omega)
  simpa using h

/-! #### Equivalence of `stepVsCellFast`, `stepV1CellFast`, `computeS2Shared`/`evalS2FromShared` -/

private theorem stepVsCellFast_eq {q : Nat} (hq : q ≤ Q_PAIR) (is0 : Bool)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z m : Nat} (hz : z ≤ q) (hm : m ≤ min z MCAP) :
    stepVsCellFast z
      (listGet [] (listGet [] (if is0 then buildPairTables.k20 else buildPairTables.k2M) z) m)
      (listGet [] (listGet [] (if is0 then buildPairTables.sqS0 else buildPairTables.sqSM) z) m)
      (listGet [] (buildEsLayers stF.vs q) (q - z))
      (listGet [] (buildE2Layers stF.v2 q) (q - z)) =
    stepVsDef q is0 st z m := by
  have hm_eq : min m MCAP = m := Nat.min_eq_left (hm.trans (min_le_right _ _))
  unfold stepVsCellFast stepVsDef
  rw [hm_eq, foldl_add_range, Nat.zero_add]
  have hsame : ∑ j ∈ Finset.range (z + 1),
      listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k20 else buildPairTables.k2M) z) m) j *
        listGetN (listGet [] (listGet [] (buildEsLayers stF.vs q) (q - z)) j) (min j MCAP) =
      ∑ j ∈ Finset.range (z + 1), k2Entry is0 z m j * esStep st.vs (q - z) j (min j MCAP) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjz : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk : listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k20 else buildPairTables.k2M) z) m) j =
        k2Entry is0 z m j := by
      cases is0 <;> exact buildK2Tbl_get _ (by omega) hm hjz
    rw [hk, buildEsLayers_get hrel (by omega) (by omega) le_rfl]
  have hdiff_fold : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
      (List.range n).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (g a), f a b := by
    intro n f g
    have hstep : ∀ (a : Nat) (acc1 : Nat),
        (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1 =
          acc1 + ∑ b ∈ Finset.range (g a), f a b := fun a acc1 => foldl_add_range (g a) (f a) acc1
    simp_rw [hstep]
    simpa using foldl_add_range n (fun a => ∑ b ∈ Finset.range (g a), f a b) 0
  rw [hdiff_fold]
  have hdiff : ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
      pRnd1 (listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.sqS0 else buildPairTables.sqSM) z) m) a) b *
        listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.sqS0 else buildPairTables.sqSM) z) m) b) a) *
        listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) (q - z)) (min a MCAP)) (min b MCAP)) (a - min a MCAP)) (b - min b MCAP) =
      ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        pRnd1 (sqSEntry is0 z m a b * sqSEntry is0 z m b a) *
          e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have haz : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hbz : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hs1 : listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.sqS0 else buildPairTables.sqSM) z) m) a) b =
        sqSEntry is0 z m a b := by cases is0 <;> exact buildSqSTbl_get _ (by omega) hm (by omega)
    have hs2 : listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.sqS0 else buildPairTables.sqSM) z) m) b) a =
        sqSEntry is0 z m b a := by cases is0 <;> exact buildSqSTbl_get _ (by omega) hm (by omega)
    have he2 := (buildE2Layers_all hrel (rem := q - z) (m1 := min a MCAP) (m2 := min b MCAP)
      (by omega) (by omega) (by omega) (by omega)).2.2 (a - min a MCAP) (by omega) (b - min b MCAP) (by omega)
    rw [show min a MCAP + (a - min a MCAP) = a by omega, show min b MCAP + (b - min b MCAP) = b by omega] at he2
    rw [hs1, hs2, he2]
  rw [hsame, hdiff]

private theorem stepV1CellFast_eq {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z m1 m2 : Nat} (hz : z ≤ q) (hm1 : m1 ≤ min z MCAP) (hm2 : m2 ≤ min z MCAP) :
    stepV1CellFast buildPairTables z m1 m2
      (listGet [] (buildEsLayers stF.vs q) (q - z))
      (listGet [] (buildE2Layers stF.v2 q) (q - z)) =
    stepV1Raw q st z m1 m2 := by
  unfold stepV1CellFast stepV1Raw
  by_cases hsum : m1 + m2 ≤ z
  · rw [if_pos hsum, if_pos hsum]
    have hfold3 : ∀ (n1 n2 n3 : Nat) (f : Nat → Nat → Nat → Nat),
        (List.range n1).foldl (fun a1 x => (List.range n2).foldl (fun a2 y =>
          (List.range n3).foldl (fun a3 z => a3 + f x y z) a2) a1) 0 =
        ∑ x ∈ Finset.range n1, ∑ y ∈ Finset.range n2, ∑ z ∈ Finset.range n3, f x y z := by
      intro n1 n2 n3 f
      have h3 (x y a2) := foldl_add_range n3 (f x y) a2
      simp_rw [h3]
      have h2 (x a1) := foldl_add_range n2 (fun y => ∑ z ∈ Finset.range n3, f x y z) a1
      simp_rw [h2]
      simpa using foldl_add_range n1 (fun x => ∑ y ∈ Finset.range n2, ∑ z ∈ Finset.range n3, f x y z) 0
    have hfold2 : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
        (List.range n).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (g a), f a b := by
      intro n f g
      have hs (a acc1) := foldl_add_range (g a) (f a) acc1
      simp_rw [hs]; simpa using foldl_add_range n (fun a => ∑ b ∈ Finset.range (g a), f a b) 0
    dsimp only
    rw [hfold3, hfold2, bpt_p16, pow16Tbl_get (by omega)]
    have hsame : ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (z - m1 - m2 + 1),
        (listGetN (listGet [] buildPairTables.ch m1) v1 * listGetN (listGet [] buildPairTables.ch m2) v2 *
         listGetN (listGet [] buildPairTables.ch (z - m1 - m2)) jc * listGetN buildPairTables.p15 (z - (v1 + v2 + jc))) *
        pRnd1 ((if m1 = MCAP then PUNIT else listGetN (if m1 = MCAP then [] else listGet [] (listGet [] buildPairTables.sqLoc v1) (m1 - v1)) (m2 - v2 + (z - m1 - m2 - jc))) *
               (if m2 = MCAP then PUNIT else listGetN (if m2 = MCAP then [] else listGet [] (listGet [] buildPairTables.sqLoc v2) (m2 - v2)) (m1 - v1 + (z - m1 - m2 - jc)))) *
        listGetN (listGet [] (listGet [] (buildEsLayers stF.vs q) (q - z)) (v1 + v2 + jc)) (min (v1 + v2 + jc) MCAP) =
      ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (z - m1 - m2 + 1),
        m1.choose v1 * m2.choose v2 * (z - m1 - m2).choose jc * 15 ^ (z - (v1 + v2 + jc)) *
        pRnd1 ((if m1 = MCAP then PUNIT else sqLocM2 v1 (m1 - v1) (m2 - v2 + (z - m1 - m2 - jc))) *
               (if m2 = MCAP then PUNIT else sqLocM2 v2 (m2 - v2) (m1 - v1 + (z - m1 - m2 - jc)))) *
        esStep st.vs (q - z) (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP) := by
      refine Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun v2 hv2 => Finset.sum_congr rfl fun jc hjc => ?_
      have hv1' : v1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
      have hv2' : v2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv2)
      have hjc' : jc ≤ z - m1 - m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjc)
      rw [bpt_ch, bpt_p15, choose17Tbl_get (by omega) hv1', choose17Tbl_get (by omega) hv2',
          choose17Tbl_get (by omega) hjc', pow15Tbl_get (by omega),
          buildEsLayers_get hrel (by omega) (by omega) le_rfl]
      congr 2
      have hsq1 : (if m1 = MCAP then PUNIT else listGetN (if m1 = MCAP then [] else listGet [] (listGet [] buildPairTables.sqLoc v1) (m1 - v1)) (m2 - v2 + (z - m1 - m2 - jc))) =
          (if m1 = MCAP then PUNIT else sqLocM2 v1 (m1 - v1) (m2 - v2 + (z - m1 - m2 - jc))) := by
        by_cases h1 : m1 = MCAP
        · simp [h1]
        · simp only [h1, ↓reduceIte, bpt_sqLoc]
          have hm16 : m1 ≤ 6 := by have := hm1.trans (min_le_right _ _); unfold MCAP at *; omega
          exact buildSqLocM2Tbl_get (by omega) (by omega)
      have hsq2 : (if m2 = MCAP then PUNIT else listGetN (if m2 = MCAP then [] else listGet [] (listGet [] buildPairTables.sqLoc v2) (m2 - v2)) (m1 - v1 + (z - m1 - m2 - jc))) =
          (if m2 = MCAP then PUNIT else sqLocM2 v2 (m2 - v2) (m1 - v1 + (z - m1 - m2 - jc))) := by
        by_cases h2 : m2 = MCAP
        · simp [h2]
        · simp only [h2, ↓reduceIte, bpt_sqLoc]
          have hm26 : m2 ≤ 6 := by have := hm2.trans (min_le_right _ _); unfold MCAP at *; omega
          exact buildSqLocM2Tbl_get (by omega) (by omega)
      rw [hsq1, hsq2]
    have hdiff : ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        pRnd1 (listGetN (listGet [] (listGet [] (listGet [] buildPairTables.sqSM z) m1) a) b *
               listGetN (listGet [] (listGet [] (listGet [] buildPairTables.sqSM z) m2) b) a) *
        listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) (q - z)) (min a MCAP)) (min b MCAP)) (a - min a MCAP)) (b - min b MCAP) =
      ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        pRnd1 (sqSEntry false z m1 a b * sqSEntry false z m2 b a) *
        e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have haz : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hbz : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have he2 := (buildE2Layers_all hrel (rem := q - z) (m1 := min a MCAP) (m2 := min b MCAP)
        (by omega) (by omega) (by omega) (by omega)).2.2 (a - min a MCAP) (by omega) (b - min b MCAP) (by omega)
      rw [show min a MCAP + (a - min a MCAP) = a by omega, show min b MCAP + (b - min b MCAP) = b by omega] at he2
      rw [bpt_sqSM, buildSqSTbl_get false (by omega) hm1 (by omega), buildSqSTbl_get false (by omega) hm2 (by omega), he2]
    rw [hsame, hdiff]
  · rw [if_neg hsum, if_neg hsum]

private theorem axpyK1Loop_spec (dj2 : Nat) :
    ∀ (ws : List Nat) (rows : List (List Nat)) (acc : List Nat),
      ws.length ≤ rows.length →
      (∀ i < ws.length, dj2 + acc.length ≤ (listGet [] rows i).length) →
      (axpyK1Loop dj2 ws rows acc).length = acc.length ∧
      ∀ k < acc.length,
        listGetN (axpyK1Loop dj2 ws rows acc) k =
          listGetN acc k + ∑ i ∈ Finset.range ws.length, listGetN ws i * listGetN (listGet [] rows i) (dj2 + k) := by
  intro ws; induction ws with
  | nil => intro rows acc _ _; simp [axpyK1Loop]
  | cons w ws ih =>
    intro rows acc hlen hrows
    cases rows with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons] at hlen
      have hrow0 : dj2 + acc.length ≤ r.length := hrows 0 (Nat.zero_lt_succ _)
      have hacc' : (if w = 0 then acc else axpyNat w acc (r.drop dj2)).length = acc.length := by
        split_ifs
        · rfl
        · exact axpyNat_length w acc (r.drop dj2)
      have hih := ih rs (if w = 0 then acc else axpyNat w acc (r.drop dj2)) (by omega)
        (fun i hi => by rw [hacc']; exact hrows (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨hih.1.trans hacc', fun k hk => ?_⟩
      simp only [axpyK1Loop]
      rw [hih.2 k (by omega), List.length_cons, Finset.sum_range_succ']
      have h0 : listGetN (if w = 0 then acc else axpyNat w acc (r.drop dj2)) k =
          listGetN acc k + w * listGetN r (dj2 + k) := by
        split_ifs with hw
        · subst hw; simp
        · rw [listGetN_axpyNat w acc (r.drop dj2) hk (by simp; omega), listGetN_drop]
      rw [h0]; simp only [listGetN, listGet]; omega

private theorem computeS2Shared_spec {q : Nat} (hq : q ≤ Q_PAIR) (is0 : Bool)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 z2 m2 : Nat} (hz12 : z1 + z2 ≤ q) (hm2 : m2 ≤ min z2 MCAP) :
    let res := computeS2Shared buildPairTables is0 z1 z2 m2
      (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2))
      (listGet [] (buildE2Layers stF.v2 q) (q - z1 - z2))
    res.1.length = z1 + 1 ∧
    (∀ j1 ≤ z1, listGetN res.1 j1 = s2Ts1 q is0 st z1 z2 m2 j1) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.1 j1) k2 = s2TI q is0 st z1 z2 m2 j1 k2) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.2 j1) k2 = s2TII q is0 st z1 z2 m2 j1 k2) := by
  intro res
  have hk1_2 (j2 : Nat) (hj2 : j2 ≤ z2) :
      listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2 =
        k1Entry is0 z2 m2 j2 := by
    cases is0 <;> exact buildK1Tbl_get _ (by omega) hm2 hj2
  refine ⟨by simp [res, computeS2Shared], ?_, ?_, ?_⟩
  · intro j1 hj1
    simp only [res, computeS2Shared, s2Ts1]
    rw [listGetN_map_range (z1 + 1) _ (by omega)]
    congr 1
    have hfold : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
        (List.range n).foldl (fun acc j => if g j = 0 then acc else acc + g j * f j (g j)) 0 =
          ∑ j ∈ Finset.range n, g j * f j (g j) := by
      intro n f g
      have hstep : ∀ (j : Nat) (acc : Nat),
          (if g j = 0 then acc else acc + g j * f j (g j)) = acc + g j * f j (g j) := by
        intro j acc; split_ifs with h <;> simp [h]
      simp_rw [hstep]; simpa using foldl_add_range n (fun j => g j * f j (g j)) 0
    rw [show (List.range (z2 + 1)).foldl (fun acc j2 =>
        let kv := listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2
        if kv = 0 then acc
        else acc + kv * listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2)) (j1 + j2)) (min j1 MCAP)) (min j2 MCAP)) 0 =
      ∑ j2 ∈ Finset.range (z2 + 1),
        listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2 *
        listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2)) (j1 + j2)) (min j1 MCAP)) (min j2 MCAP) by
      have hst : ∀ (j2 acc : Nat),
          (let kv := listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2
           if kv = 0 then acc
           else acc + kv * listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2)) (j1 + j2)) (min j1 MCAP)) (min j2 MCAP)) =
          acc + listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2 *
            listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2)) (j1 + j2)) (min j1 MCAP)) (min j2 MCAP) := by
        intro j2 acc; dsimp only
        by_cases h : listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2 = 0 <;>
          simp [h]
      simp_rw [hst]; simpa using foldl_add_range (z2 + 1) _ 0]
    refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ z2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    rw [hk1_2 j2 hj2', buildE1Layers_get hrel (by omega) (by omega) (by omega) (by omega)]
  · intro j1 hj1 k2 hk2
    simp only [res, computeS2Shared, s2TI]
    rw [listGet_map ( [], [] ) [] Prod.fst _ (by simp; omega),
        listGet_map_range ([], []) (z1 + 1) _ (by omega)]
    dsimp only
    let step (p : List Nat × List Nat) (j2 : Nat) : List Nat × List Nat :=
      let j2c := min j2 MCAP
      let dj2 := j2 - j2c
      let tri := listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) (q - z1 - z2)) (min j1 MCAP)) j2c
      let m20 := listGetN ((List.range (z2 + 1)).map fun j2 =>
        min (listGetN (listGet [] (listGet [] buildPairTables.m16 z2) j2) 0)
            (listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2)) j2
      let aI' := if m20 = 0 then p.1 else axpyNat m20 p.1 ((listGet [] tri (j1 - min j1 MCAP)).drop dj2)
      let w2j := listGet [] ((List.range (z2 + 1)).map fun j2 =>
        (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) j2).drop 1) j2
      let aII' := axpyK1Loop dj2 w2j (tri.drop (j1 - min j1 MCAP + 1)) p.2
      (aI', aII')
    have hfold_I : ∀ (n : Nat), n ≤ z2 + 1 →
        ((List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)).1.length = z1 - j1 + 1 ∧
        ∀ k < z1 - j1 + 1,
          listGetN ((List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)).1 k =
            ∑ j2 ∈ Finset.range n,
              min (m16Exact z2 j2 0) (k1Entry is0 z2 m2 j2) *
                e2Step st.v2 (q - z1 - z2) j1 (min j1 MCAP) (j2 + k) (min j2 MCAP) := by
      intro n; induction n with
      | zero => intro _; refine ⟨List.length_replicate, fun k hk => by simp [listGetN_replicate _ _ _ hk]⟩
      | succ n ih =>
        intro hn
        have ⟨hlen, hval⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set p := (List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)
        have hm20 : listGetN ((List.range (z2 + 1)).map fun j2 =>
            min (listGetN (listGet [] (listGet [] buildPairTables.m16 z2) j2) 0)
                (listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2)) n =
            min (m16Exact z2 n 0) (k1Entry is0 z2 m2 n) := by
          rw [listGetN_map_range (z2 + 1) _ (by omega), bpt_m16, m16ExactTbl_get (by omega) (by omega), hk1_2 n (by omega)]
        have he2all := buildE2Layers_all hrel (rem := q - z1 - z2) (m1 := min j1 MCAP) (m2 := min n MCAP)
          (by omega) (by omega) (by omega) (by omega)
        have hrow_len := he2all.2.1 (j1 - min j1 MCAP) (by omega)
        refine ⟨?_, fun k hk => ?_⟩
        · dsimp only [step]
          rw [hm20]
          split_ifs
          · exact hlen
          · rw [axpyNat_length, hlen]
        dsimp only [step]
        rw [hm20, Finset.sum_range_succ, ← hval k hk]
        split_ifs with hz0
        · rw [hz0, zero_mul, Nat.add_zero]
        · rw [listGetN_axpyNat _ _ _ (by omega) (by simp only [List.length_drop, hrow_len]; omega), listGetN_drop]
          have he2v := he2all.2.2 (j1 - min j1 MCAP) (by omega) (n - min n MCAP + k) (by omega)
          rw [show min j1 MCAP + (j1 - min j1 MCAP) = j1 by omega,
              show min n MCAP + (n - min n MCAP + k) = n + k by omega] at he2v
          rw [he2v]
    have ⟨hlenI, hvalI⟩ := hfold_I (z2 + 1) le_rfl
    rw [listGetN_map pRnd1 _ (by rw [hlenI]; omega), hvalI k2 (by omega)]
  · intro j1 hj1 k2 hk2
    simp only [res, computeS2Shared, s2TII]
    rw [listGet_map ([], []) [] Prod.snd _ (by simp; omega),
        listGet_map_range ([], []) (z1 + 1) _ (by omega)]
    dsimp only
    let step (p : List Nat × List Nat) (j2 : Nat) : List Nat × List Nat :=
      let j2c := min j2 MCAP
      let dj2 := j2 - j2c
      let tri := listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) (q - z1 - z2)) (min j1 MCAP)) j2c
      let m20 := listGetN ((List.range (z2 + 1)).map fun j2 =>
        min (listGetN (listGet [] (listGet [] buildPairTables.m16 z2) j2) 0)
            (listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z2) m2) j2)) j2
      let aI' := if m20 = 0 then p.1 else axpyNat m20 p.1 ((listGet [] tri (j1 - min j1 MCAP)).drop dj2)
      let w2j := listGet [] ((List.range (z2 + 1)).map fun j2 =>
        (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) j2).drop 1) j2
      let aII' := axpyK1Loop dj2 w2j (tri.drop (j1 - min j1 MCAP + 1)) p.2
      (aI', aII')
    have hk1ab_2_len (n : Nat) (hn : n ≤ z2) :
        (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) n).length =
          z2 - n + 1 := by
      cases is0 <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, bpt_k1AB0, bpt_k1ABM]
        unfold buildK1ABTbl
        rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
        exact (buildK1AB_z_len _ (by omega) hm2).2 n hn)
    have hk1ab_2_get (n k1 : Nat) (hnk : n + k1 ≤ z2) :
        listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) n) k1 =
          k1ABEntry is0 z2 m2 n k1 := by
      cases is0 <;> exact buildK1ABTbl_get _ (by omega) hm2 hnk
    have hfold_II : ∀ (n : Nat), n ≤ z2 + 1 →
        ((List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)).2.length = z1 - j1 + 1 ∧
        ∀ k < z1 - j1 + 1,
          listGetN ((List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)).2 k =
            ∑ j2 ∈ Finset.range n, ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
              k1ABEntry is0 z2 m2 j2 k1 *
                e2Step st.v2 (q - z1 - z2) (j1 + k1) (min j1 MCAP) (j2 + k) (min j2 MCAP) := by
      intro n; induction n with
      | zero => intro _; refine ⟨List.length_replicate, fun k hk => by simp [listGetN_replicate _ _ _ hk]⟩
      | succ n ih =>
        intro hn
        have ⟨hlen, hval⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set p := (List.range n).foldl step (List.replicate (z1 - j1 + 1) 0, List.replicate (z1 - j1 + 1) 0)
        set w2n := (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) n).drop 1
        have hw2j : listGet [] ((List.range (z2 + 1)).map fun j2 =>
            (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z2) m2) j2).drop 1) n =
            w2n := listGet_map_range [] (z2 + 1) _ (by omega)
        have hw2n_len : w2n.length = z2 - n := by
          dsimp only [w2n]; rw [List.length_drop, hk1ab_2_len n (by omega)]; omega
        have he2all := buildE2Layers_all hrel (rem := q - z1 - z2) (m1 := min j1 MCAP) (m2 := min n MCAP)
          (by omega) (by omega) (by omega) (by omega)
        set tri := listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) (q - z1 - z2)) (min j1 MCAP)) (min n MCAP)
        have hax := axpyK1Loop_spec (n - min n MCAP) w2n (tri.drop (j1 - min j1 MCAP + 1)) p.2
          (by rw [hw2n_len, List.length_drop, he2all.1]; omega)
          (fun i hi => by
            rw [hw2n_len] at hi
            rw [listGet_drop, he2all.2.1 (j1 - min j1 MCAP + 1 + i) (by omega)]; omega)
        refine ⟨by dsimp only [step]; rw [hw2j]; exact hax.1.trans hlen, fun k hk => ?_⟩
        dsimp only [step]
        rw [hw2j, hax.2 k (by omega), hval k hk, Finset.sum_range_succ]
        congr 1
        rw [hw2n_len]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro k1 hk1; simp only [Finset.mem_Icc] at hk1
          exact ⟨k1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have hilt : i < z2 - n := Finset.mem_range.mp hi
          have hgetw : listGetN w2n i = k1ABEntry is0 z2 m2 n (i + 1) := by
            dsimp only [w2n]; rw [listGetN_drop, Nat.add_comm 1 i]
            exact hk1ab_2_get n (i + 1) (by omega)
          rw [hgetw, listGet_drop]
          have he2v := he2all.2.2 (j1 - min j1 MCAP + 1 + i) (by omega) (n - min n MCAP + k) (by omega)
          rw [show min j1 MCAP + (j1 - min j1 MCAP + 1 + i) = j1 + (i + 1) by omega,
              show min n MCAP + (n - min n MCAP + k) = n + k by omega] at he2v
          rw [he2v]
    have ⟨hlenII, hvalII⟩ := hfold_II (z2 + 1) le_rfl
    rw [listGetN_map pRnd1 _ (by rw [hlenII]; omega), hvalII k2 (by omega)]

private theorem evalS2FromShared_eq {q : Nat} (hq : q ≤ Q_PAIR) (is0 : Bool)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 m1 z2 m2 : Nat} (hz12 : z1 + z2 ≤ q) (hm1 : m1 ≤ min z1 MCAP) (hm2 : m2 ≤ min z2 MCAP) :
    let sh := computeS2Shared buildPairTables is0 z1 z2 m2
      (listGet [] (buildE1Layers stF.v1 q) (q - z1 - z2))
      (listGet [] (buildE2Layers stF.v2 q) (q - z1 - z2))
    evalS2FromShared buildPairTables is0 z1 m1 sh.1 sh.2.1 sh.2.2 =
      stepV2Raw q is0 st z1 m1 z2 m2 := by
  intro sh
  have ⟨hshLen, hts1, htI, htII⟩ := computeS2Shared_spec hq is0 hrel hz12 hm2
  have hk1_1 (j1 : Nat) (hj1 : j1 ≤ z1) :
      listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z1) m1) j1 =
        k1Entry is0 z1 m1 j1 := by
    cases is0 <;> exact buildK1Tbl_get _ (by omega) hm1 hj1
  have hk1ab_1 (j1 k2 : Nat) (hjk : j1 + k2 ≤ z1) :
      listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z1) m1) j1) k2 =
        k1ABEntry is0 z1 m1 j1 k2 := by
    cases is0 <;> exact buildK1ABTbl_get _ (by omega) hm1 hjk
  have hk1_len : (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z1) m1).length = z1 + 1 := by
    cases is0 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, bpt_k10, bpt_k1M]
      unfold buildK1Tbl
      rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
          listGet_map_range [] (min z1 MCAP + 1) _ (by omega)]
      dsimp only
      by_cases hmc : MCAP ≤ m1
      · rw [if_pos hmc]; unfold b16ExactTbl
        rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
      · rw [if_neg hmc, List.length_map, List.length_range])
  unfold evalS2FromShared stepV2Raw
  dsimp only
  have hsame : dotNat (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z1) m1) sh.1 =
      ∑ j1 ∈ Finset.range (z1 + 1), k1Entry is0 z1 m1 j1 * s2Ts1 q is0 st z1 z2 m2 j1 := by
    rw [dotNat_eq_sum _ _ (z1 + 1) hk1_len hshLen]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    rw [hk1_1 j1 hj1', hts1 j1 hj1']
  have hpair : ∀ (n : Nat), n ≤ z1 + 1 →
      (List.range n).foldl (fun (aI, aII) j1 =>
        let k1v := listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z1) m1) j1
        let rI := listGet [] sh.2.1 j1
        let rII := listGet [] sh.2.2 j1
        let m16j := listGet [] (listGet [] buildPairTables.m16 z1) j1
        let k1abj := listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z1) m1) j1
        (List.range (z1 - j1 + 1)).foldl (fun (bI, bII) k2 =>
          let pm := listGetN m16j k2
          let w1 := listGetN k1abj k2
          let m1v := min pm k1v
          (bI + w1 * listGetN rI k2, bII + m1v * listGetN rII k2)) (aI, aII)) (0, 0) =
      (∑ j1 ∈ Finset.range n, ∑ k2 ∈ Finset.range (z1 - j1 + 1),
          k1ABEntry is0 z1 m1 j1 k2 * s2TI q is0 st z1 z2 m2 j1 k2,
       ∑ j1 ∈ Finset.range n, ∑ k2 ∈ Finset.range (z1 - j1 + 1),
          min (m16Exact z1 j1 k2) (k1Entry is0 z1 m1 j1) * s2TII q is0 st z1 z2 m2 j1 k2) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      rw [Finset.sum_range_succ (n := n), Finset.sum_range_succ (n := n)]
      have hk : listGetN (listGet [] (listGet [] (if is0 then buildPairTables.k10 else buildPairTables.k1M) z1) m1) n =
          k1Entry is0 z1 m1 n := hk1_1 n (by omega)
      dsimp only
      rw [hk]
      have hinner : ∀ (m : Nat), m ≤ z1 - n + 1 → ∀ (s1 s2 : Nat),
          (List.range m).foldl (fun (bI, bII) k2 =>
            let pm := listGetN (listGet [] (listGet [] buildPairTables.m16 z1) n) k2
            let w1 := listGetN (listGet [] (listGet [] (listGet [] (if is0 then buildPairTables.k1AB0 else buildPairTables.k1ABM) z1) m1) n) k2
            let m1v := min pm (k1Entry is0 z1 m1 n)
            (bI + w1 * listGetN (listGet [] sh.2.1 n) k2, bII + m1v * listGetN (listGet [] sh.2.2 n) k2)) (s1, s2) =
          (s1 + ∑ k2 ∈ Finset.range m, k1ABEntry is0 z1 m1 n k2 * s2TI q is0 st z1 z2 m2 n k2,
           s2 + ∑ k2 ∈ Finset.range m, min (m16Exact z1 n k2) (k1Entry is0 z1 m1 n) * s2TII q is0 st z1 z2 m2 n k2) := by
        intro m; induction m with
        | zero => intro _ s1 s2; simp
        | succ m ihm =>
          intro hm s1 s2
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm (by omega)]
          rw [Finset.sum_range_succ (n := m), Finset.sum_range_succ (n := m)]
          dsimp only
          rw [bpt_m16, m16ExactTbl_get (by omega) (by omega), hk1ab_1 n m (by omega),
              htI n (by omega) m (by omega), htII n (by omega) m (by omega)]
          exact Prod.ext (by omega) (by omega)
      exact hinner (z1 - n + 1) le_rfl _ _
  rw [hsame, hpair (z1 + 1) le_rfl]

private theorem stepPairMidCached_rel {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF) :
    StateRel q (stepPairDef q false st) (stepPairMidCached q buildPairTables stF) := by
  refine ⟨by simp [stepPairMidCached], ?_, ?_, by simp [stepPairMidCached], ?_, ?_, ?_,
    by simp [stepPairMidCached], ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
  · intro z hz m hm
    simp only [stepPairMidCached, stepPairDef]
    rw [listGet_map_range [] (q + 1) _ (by omega), listGetN_map_range (min z MCAP + 1) _ (by omega)]
    exact stepVsCellFast_eq hq false hrel hz hm
  · intro z hz
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
  · intro z hz m1 hm1
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (q + 1) _ (by omega), listGet_map_range [] (min z MCAP + 1) _ (by omega),
        List.length_map, List.length_range]
  · intro z hz m1 hm1 m2 hm2
    simp only [stepPairMidCached, stepPairDef, Bool.false_eq_true, ↓reduceIte, stepV1Def]
    rw [listGet_map_range [] (q + 1) _ (by omega),
        listGet_map_range [] (min z MCAP + 1) _ (by omega),
        listGetN_map_range (min z MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)),
        Nat.min_eq_left (hm2.trans (min_le_right _ _))]
    split_ifs with h12
    · rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
          listGetN_map_range (min z MCAP + 1 - m1) _ (by omega),
          show m1 + (m2 - m1) = m2 by omega]
      exact stepV1CellFast_eq hq hrel hz hm1 hm2
    · rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
          listGetN_map_range (min z MCAP + 1 - m2) _ (by omega),
          show m2 + (m1 - m2) = m1 by omega]
      exact stepV1CellFast_eq hq hrel hz hm2 hm1
  · intro m1 hm1
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1
    simp only [stepPairMidCached]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1 dz2 hdz2
    simp only [stepPairMidCached, stepPairDef, stepV2Def]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega),
        listGetN_map_range (q - m1 - m2 - dz1 + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)),
        Nat.min_eq_left (hm2.trans (min_le_right _ _))]
    set z1 := m1 + dz1
    set z2 := m2 + dz2
    split_ifs with hord
    · have hz12 : z1 + z2 ≤ q := by omega
      have hz1le : z1 ≤ z2 := by omega
      rw [listGet_map_range [] (q / 2 + 1) _ (by omega),
          listGet_map_range [] (q - 2 * z1 + 1) _ (by omega),
          show z1 + (z2 - z1) = z2 by omega,
          listGet_map_range [] (min z2 MCAP + 1) _ (by omega),
          listGetN_map_range ((if z1 = z2 then m2 else min z1 MCAP) + 1) _ (by split_ifs <;> omega)]
      exact evalS2FromShared_eq hq false hrel hz12 (by omega) (by omega)
    · have hz12 : z2 + z1 ≤ q := by omega
      have hz2le : z2 ≤ z1 := by omega
      rw [listGet_map_range [] (q / 2 + 1) _ (by omega),
          listGet_map_range [] (q - 2 * z2 + 1) _ (by omega),
          show z2 + (z1 - z2) = z1 by omega,
          listGet_map_range [] (min z1 MCAP + 1) _ (by omega),
          listGetN_map_range ((if z2 = z1 then m1 else min z2 MCAP) + 1) _ (by split_ifs <;> omega)]
      exact evalS2FromShared_eq hq false hrel hz12 (by omega) (by omega)

private theorem iterMidCached_rel {q : Nat} (hq : q ≤ Q_PAIR) :
    ∀ k ≤ 10, StateRel q (pairStateRev q k) (iterMidCached q buildPairTables k (initPairStateFast q)) := by
  intro k
  induction k with
  | zero => intro _; exact initPairState_rel q
  | succ k ih =>
    intro hk
    have h10 : (k == 10) = false := by cases k <;> simp_all; omega
    have hstep : pairStateRev q (k + 1) = stepPairDef q false (pairStateRev q k) := by
      simp [pairStateRev, h10]
    rw [hstep]
    have hiter : ∀ m (stF : PairStateFast),
        iterMidCached q buildPairTables (m + 1) stF =
          stepPairMidCached q buildPairTables (iterMidCached q buildPairTables m stF) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro stF; exact ihm (stepPairMidCached q buildPairTables stF)
    rw [hiter]
    exact stepPairMidCached_rel hq (ih (by omega))

private theorem step0AndRootCached_eq {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF) :
    step0AndRootCached q buildPairTables stF = rootProjPairDef q (stepPairDef q true st) := by
  unfold step0AndRootCached rootProjPairDef
  dsimp only [stepPairDef]
  rw [foldl_add_range, Nat.zero_add]
  have hsame : ∑ z ∈ Finset.range (q + 1),
      listGetN (listGet [] buildPairTables.b16 q) z *
        stepVsCellFast z
          (listGet [] (listGet [] buildPairTables.k20 z) (min z MCAP))
          (listGet [] (listGet [] buildPairTables.sqS0 z) (min z MCAP))
          (listGet [] (buildEsLayers stF.vs q) (q - z))
          (listGet [] (buildE2Layers stF.v2 q) (q - z)) =
      ∑ z ∈ Finset.range (q + 1), b16Exact q z * stepVsDef q true st z (min z MCAP) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzq : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have hvs := stepVsCellFast_eq hq true hrel hzq le_rfl
    simp only [↓reduceIte] at hvs
    rw [bpt_b16, b16ExactTbl_get hq hzq, hvs]
  have hdiff_fold : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
      (List.range n).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (g a), f a b := by
    intro n f g
    have hs (a acc1) := foldl_add_range (g a) (f a) acc1
    simp_rw [hs]; simpa using foldl_add_range n (fun a => ∑ b ∈ Finset.range (g a), f a b) 0
  rw [hdiff_fold]
  have hdiff_eval :
      ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if z1 = z1 + dz then 1 else 2) * listGetN (listGet [] (listGet [] buildPairTables.m16 q) z1) (z1 + dz) *
          evalS2FromShared buildPairTables true z1 (min z1 MCAP)
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).1
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.1
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.2 =
      ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1),
        m16Exact q z1 z2 * stepV2Def q true st z1 (min z1 MCAP) z2 (min z2 MCAP) := by
    have hterm : ∀ z1 ∈ Finset.range (q / 2 + 1), ∀ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if z1 = z1 + dz then 1 else 2) * listGetN (listGet [] (listGet [] buildPairTables.m16 q) z1) (z1 + dz) *
          evalS2FromShared buildPairTables true z1 (min z1 MCAP)
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).1
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.1
            (computeS2Shared buildPairTables true z1 (z1 + dz) (min (z1 + dz) MCAP)
              (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.2 =
        (if dz = 0 then 1 else 2) *
          (m16Exact q z1 (z1 + dz) * stepV2Def q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP)) := by
      intro z1 hz1 dz hdz
      have hz1' : z1 ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz1)
      have hdz' : dz ≤ q - 2 * z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdz)
      rw [bpt_m16, m16ExactTbl_get hq (by omega), evalS2FromShared_eq hq true hrel (by omega) le_rfl le_rfl]
      have hdef : stepV2Def q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP) =
          stepV2Raw q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP) := by
        unfold stepV2Def
        rw [Nat.min_eq_left (min_le_right _ _), Nat.min_eq_left (min_le_right _ _)]
        have hcond : z1 < z1 + dz ∨ (z1 = z1 + dz ∧ min z1 MCAP ≤ min (z1 + dz) MCAP) := by
          by_cases hd0 : dz = 0
          · right; exact ⟨by omega, by omega⟩
          · left; omega
        rw [if_pos hcond]
      rw [hdef]
      simp only [show (z1 = z1 + dz) ↔ dz = 0 by omega, Nat.mul_assoc]
    rw [Finset.sum_congr rfl fun z1 hz1 => Finset.sum_congr rfl fun dz hdz => hterm z1 hz1 dz hdz]
    -- Symmetry of `m16Exact q z1 z2 * stepV2Def q true st z1 _ z2 _`
    let F (a b : Nat) : Nat := m16Exact q a b * stepV2Def q true st a (min a MCAP) b (min b MCAP)
    have hFsymm : ∀ a b, a + b ≤ q → F a b = F b a := by
      intro a b hab
      dsimp only [F]
      have hm16 : m16Exact q a b = m16Exact q b a := by
        unfold m16Exact
        have hch : q.choose a * (q - a).choose b = q.choose b * (q - b).choose a := by
          have h1 := Nat.choose_mul (n := q) (k := a + b) (s := a) (by omega)
          have h2 := Nat.choose_mul (n := q) (k := a + b) (s := b) (by omega)
          rw [show a + b - a = b by omega] at h1
          rw [show a + b - b = a by omega] at h2
          have hsym := Nat.choose_symm (n := a + b) (k := a) (by omega)
          rw [show a + b - a = b by omega] at hsym
          rw [hsym] at h2
          exact h1.symm.trans h2
        rw [hch, show q - a - b = q - b - a by omega]
      have hv2 : stepV2Def q true st a (min a MCAP) b (min b MCAP) =
          stepV2Def q true st b (min b MCAP) a (min a MCAP) :=
        stepPairDef_v2Symm q true st a (min a MCAP) b (min b MCAP)
      rw [hm16, hv2]
    change ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
      ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1), F z1 z2
    let S : Finset (Nat × Nat) := (Finset.range (q + 1)).sigma (fun z1 => Finset.range (q - z1 + 1)) |>.map
      ⟨fun x => (x.1, x.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
    have hRHS : ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1), F z1 z2 =
        ∑ p ∈ S, F p.1 p.2 := by
      simp only [S, Finset.sum_map, Finset.sum_sigma]; rfl
    have hmemS : ∀ a b, (a, b) ∈ S ↔ a + b ≤ q := by
      intro a b
      simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩; cases h; omega
      · intro h; exact ⟨⟨a, b⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
    let Slt := S.filter fun p => p.1 < p.2
    let Seq := S.filter fun p => p.1 = p.2
    let Sgt := S.filter fun p => p.2 < p.1
    have hpart : ∑ p ∈ S, F p.1 p.2 = (∑ p ∈ Seq, F p.1 p.2) + (∑ p ∈ Slt, F p.1 p.2) + (∑ p ∈ Sgt, F p.1 p.2) := by
      have h1 : S = Seq ∪ (Slt ∪ Sgt) := by
        ext ⟨a, b⟩
        simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy a b with h1 | h2 | h3
          · right; left; exact ⟨h, h1⟩
          · left; exact ⟨h, h2⟩
          · right; right; exact ⟨h, h3⟩
        · rintro (h | h | h) <;> exact h.1
      have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Nat.add_assoc]
    have hswap : ∑ p ∈ Sgt, F p.1 p.2 = ∑ p ∈ Slt, F p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Sgt, Slt, Finset.mem_filter, hmemS] at hp ⊢; omega
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ hp
        simp only [Slt, Finset.mem_filter, hmemS] at hp
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨(hmemS b a).mpr (by omega), hp.2⟩, rfl⟩
      · intro ⟨a, b⟩ hp
        simp only [Sgt, Finset.mem_filter, hmemS] at hp
        exact hFsymm a b hp.1
    have hLHS : ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
          (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
        (∑ p ∈ Seq, F p.1 p.2) + 2 * (∑ p ∈ Slt, F p.1 p.2) := by
      have hsplit (z1 : Nat) : ∑ dz ∈ Finset.range (q - 2 * z1 + 1), (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
          F z1 z1 + 2 * ∑ k ∈ Finset.range (q - 2 * z1), F z1 (z1 + (k + 1)) := by
        rw [Finset.sum_range_succ', if_pos rfl, one_mul, Nat.add_zero, Nat.add_comm, Finset.mul_sum]
        congr 1
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · refine Finset.sum_bij (fun z1 _ => (z1, z1)) ?_ ?_ ?_ ?_
        · intro z1 hz1; simp only [Finset.mem_range] at hz1
          exact Finset.mem_filter.mpr ⟨(hmemS z1 z1).mpr (by omega), rfl⟩
        · intro a _ b _ h; cases h; rfl
        · intro ⟨a, b⟩ hp; simp only [Seq, Finset.mem_filter, hmemS] at hp
          exact ⟨a, Finset.mem_range.mpr (by omega), by cases hp.2; rfl⟩
        · intro _ _; rfl
      · congr 1
        rw [← Finset.sum_sigma (s := Finset.range (q / 2 + 1))
              (t := fun i => Finset.range (q - 2 * i)) (f := fun p => F p.1 (p.1 + (p.2 + 1)))]
        refine Finset.sum_bij (fun p _ => (p.1, p.1 + (p.2 + 1))) ?_ ?_ ?_ ?_
        · intro ⟨z1, k⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          exact Finset.mem_filter.mpr ⟨(hmemS _ _).mpr (by dsimp; omega), by dsimp; omega⟩
        · intro ⟨a1, k1⟩ _ ⟨a2, k2⟩ _ h; simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq (by dsimp; omega))
        · intro ⟨a, b⟩ hp
          simp only [Slt, Finset.mem_filter, hmemS] at hp
          exact ⟨⟨a, b - a - 1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩,
            by dsimp; exact Prod.ext rfl (by omega)⟩
        · intro _ _; rfl
    rw [hRHS, hpart, hswap, hLHS]; omega
  rw [hsame, hdiff_eval]

/-- **Master Equivalence Theorem (`q ≤ Q_PAIR`):**
    The fast structural-list cached evaluator `runPairCached q buildPairTables` equals `pairDPVal q`. -/
theorem runPairCached_eq {q : Nat} (hq : q ≤ Q_PAIR) :
    runPairCached q buildPairTables = pairDPVal q := by
  unfold runPairCached pairDPVal
  have h11 : pairStateRev q 11 = stepPairDef q true (pairStateRev q 10) := rfl
  rw [h11]
  exact step0AndRootCached_eq hq (iterMidCached_rel hq 10 le_rfl)

end ShrincsGolfCandidate.M167_2832.PairDPKernel
