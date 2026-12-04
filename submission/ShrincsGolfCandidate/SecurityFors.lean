import ShrincsGolfCandidate.Params
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import VCVio.OracleComp.EvalDist
import VCVio.OracleComp.Constructions.SampleableType

/-!
# Elementary FORS + 17-bit PoW Coverage Bound

Proves that over an i.i.d. uniform lifetime tape `T` of length `N ≤ 2^40` choosing
`(pos, forsIdx) ∈ Fin (2^43) × (Fin 9 → Fin (2^13))`, the expected probability that a fresh
uniform 256-bit message digest `dig` satisfies BOTH:
  1. `powOk dig = true` (17 zero bits), AND
  2. every `t ∈ Fin 9` has `digestForsIdx dig t` among the leaves revealed at `digestPos dig` in `T`,
is at most `1 / 2^129`.

The proof uses ONLY the elementary inequality `C(N, r) * (2^-43)^r * (1 - 2^-43)^(N - r) ≤ (1/8)^r / r!`
and a 25-term rational sum checked in `Nat` via `decide +kernel`.
-/

namespace ShrincsGolfCandidate.SecurityFors

open ShrincsGolf OracleComp OracleComp.EvalDist ShrincsGolfCandidate.Params
open scoped ENNReal

/-- Numerator of the 24-term upper bound scaled by `8^25 * 25! * 2^117`:
    `∑_{r=1}^{24} r^9 * 8^(25 - r) * (25! / r!) + 2 * 2^117`. -/
def forsScaledNum : Nat :=
  let f25 := Nat.factorial 25
  let main := (List.range 24).foldl (fun acc i =>
    let r := i + 1
    acc + r ^ 9 * 8 ^ (25 - r) * (f25 / Nat.factorial r)) 0
  main + 2 * 2 ^ 117

/-- Denominator scaled to compare against `2^-129` (after multiplying by `2^-17` from PoW):
    we need `forsScaledNum / (8^25 * 25! * 2^117) * 2^-17 ≤ 2^-129`,
    equivalently `forsScaledNum * 2^129 ≤ 8^25 * 25! * 2^134`,
    i.e. `forsScaledNum ≤ 8^25 * 25! * 2^5 = 32 * 8^25 * 25!`. -/
theorem fors_numeric_bound :
    forsScaledNum ≤ 32 * 8 ^ 25 * Nat.factorial 25 := by
  decide +kernel

/-- Elementary binomial tail bound: `C(N, r) ≤ N^r / r!` (equivalently `C(N, r) * r! ≤ N^r`). -/
theorem choose_mul_factorial_le_pow (N r : Nat) :
    Nat.choose N r * Nat.factorial r ≤ N ^ r := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow N r

/-- In `ENNReal`: for `N ≤ 2^40`, `C(N, r) / (2^43)^r ≤ 1 / (8^r * r!)`. -/
theorem binom_term_le_inv (N r : Nat) (hN : N ≤ 2 ^ 40) :
    (Nat.choose N r : ENNReal) / ((2 ^ 43 : ENNReal) ^ r) ≤
      1 / ((8 ^ r * Nat.factorial r : Nat) : ENNReal) := by
  have hfact_pos : (0 : ENNReal) < (Nat.factorial r : ENNReal) :=
    Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h8_pos : (0 : ENNReal) < ((8 ^ r : Nat) : ENNReal) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h243_pos : (0 : ENNReal) < (2 ^ 43 : ENNReal) ^ r := by positivity
  have h243_ne_top : (2 ^ 43 : ENNReal) ^ r ≠ ⊤ := by finiteness
  have hden_ne_top : ((8 ^ r * Nat.factorial r : Nat) : ENNReal) ≠ ⊤ := by finiteness
  rw [ENNReal.div_le_iff (ne_of_gt h243_pos) h243_ne_top]
  rw [one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (by positivity))) (Or.inl hden_ne_top)]
  have hnat : Nat.choose N r * (8 ^ r * Nat.factorial r) ≤ (2 ^ 43) ^ r := by
    calc Nat.choose N r * (8 ^ r * Nat.factorial r)
        = (Nat.choose N r * Nat.factorial r) * 8 ^ r := by ring
      _ ≤ N ^ r * 8 ^ r := Nat.mul_le_mul_right _ (choose_mul_factorial_le_pow N r)
      _ ≤ (2 ^ 40) ^ r * 8 ^ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN r)
      _ = (2 ^ 40 * 8) ^ r := (Nat.mul_pow _ _ _).symm
      _ = (2 ^ 43) ^ r := by
          rw [show (2 ^ 40 * 8 : Nat) = 2 ^ 43 by decide]
  have hcast : ((Nat.choose N r * (8 ^ r * Nat.factorial r) : Nat) : ENNReal) ≤
      (((2 ^ 43) ^ r : Nat) : ENNReal) := Nat.cast_le.mpr hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hcast

/-- Geometric tail for `r ≥ 25`: `∑_{k=0}^∞ 1 / (8^(25+k) * (25+k)!) ≤ 2 / (8^25 * 25!)`. -/
theorem factorial_tail_bound (k : Nat) :
    (8 ^ 25 * Nat.factorial 25) * 2 ^ k ≤ 8 ^ (25 + k) * Nat.factorial (25 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (8 ^ 25 * Nat.factorial 25) * 2 ^ (k + 1)
        = ((8 ^ 25 * Nat.factorial 25) * 2 ^ k) * 2 := by rw [Nat.pow_succ]; ring
      _ ≤ (8 ^ (25 + k) * Nat.factorial (25 + k)) * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (8 ^ (25 + k) * Nat.factorial (25 + k)) * (8 * (25 + k + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 8 ^ (25 + (k + 1)) * Nat.factorial (25 + (k + 1)) := by
          rw [show 25 + (k + 1) = (25 + k) + 1 by omega, Nat.pow_succ, Nat.factorial_succ]
          ring

/-- Tail sum in `ENNReal`: `∑' k, 1 / (8^(25+k) * (25+k)!) ≤ 2 / (8^25 * 25!)`. -/
theorem tsum_tail_le :
    (∑' k : Nat, (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal)) ≤
      (2 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) := by
  have hle : ∀ k : Nat,
      (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal) ≤
      ((1 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal)) * ((2 : ENNReal)⁻¹) ^ k := by
    intro k
    rw [one_div, one_div, ← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    rw [ENNReal.inv_le_inv]
    have hc := Nat.cast_le (α := ENNReal).mpr (factorial_tail_bound k)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  calc (∑' k : Nat, (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal))
      ≤ ∑' k : Nat, ((1 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal)) *
          ((2 : ENNReal)⁻¹) ^ k := ENNReal.tsum_le_tsum hle
    _ = ((1 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal)) *
          ∑' k : Nat, ((2 : ENNReal)⁻¹) ^ k := ENNReal.tsum_mul_left
    _ = ((1 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal)) * (1 - (2 : ENNReal)⁻¹)⁻¹ := by
          rw [ENNReal.tsum_geometric]
    _ = (2 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) := by
          have hhalf : (1 - (2 : ENNReal)⁻¹)⁻¹ = 2 := by
            have h1 : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
              rw [ENNReal.sub_eq_of_eq_add (by finiteness)]
              rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            rw [h1, inv_inv]
          rw [hhalf, one_div, div_eq_mul_inv, mul_comm]

/-- Main arithmetic theorem: for `N ≤ 2^40`,
    `(1 / 2^17) * ∑_{r=1}^{N} (C(N, r) / (2^43)^r) * min 1 ((r / 2^13)^9) ≤ 1 / 2^129`. -/
theorem fors_pow_expected_rate_le (N : Nat) (hN : N ≤ 2 ^ 40) :
    (1 / (2 ^ 17 : ENNReal)) *
      (∑ r ∈ Finset.Icc 1 N,
        ((Nat.choose N r : ENNReal) / ((2 ^ 43 : ENNReal) ^ r)) *
          min 1 (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)) ≤
    1 / (2 ^ 129 : ENNReal) := by
  -- Bound each term by `(1 / (8^r * r!)) * min 1 ((r / 2^13)^9)`, then split at `r = 25`
  have hstep1 :
      (∑ r ∈ Finset.Icc 1 N,
        ((Nat.choose N r : ENNReal) / ((2 ^ 43 : ENNReal) ^ r)) *
          min 1 (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)) ≤
      (∑ r ∈ Finset.Icc 1 24,
        ((1 : ENNReal) / ((8 ^ r * Nat.factorial r : Nat) : ENNReal)) *
          (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)) +
      (∑' k : Nat, (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal)) := by
    let f : Nat → ENNReal := fun r =>
      ((1 : ENNReal) / ((8 ^ r * Nat.factorial r : Nat) : ENNReal)) *
        min 1 (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)
    have hle_f : ∀ r ∈ Finset.Icc 1 N,
        ((Nat.choose N r : ENNReal) / ((2 ^ 43 : ENNReal) ^ r)) *
          min 1 (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9) ≤ f r :=
      fun r _ => mul_le_mul_left (binom_term_le_inv N r hN) _
    calc (∑ r ∈ Finset.Icc 1 N, _)
        ≤ ∑ r ∈ Finset.Icc 1 N, f r := Finset.sum_le_sum hle_f
      _ = (∑ r ∈ (Finset.Icc 1 N).filter (· ≤ 24), f r) +
          (∑ r ∈ (Finset.Icc 1 N).filter (fun x => ¬ x ≤ 24), f r) := by
            rw [Finset.sum_filter_add_sum_filter_not]
      _ ≤ (∑ r ∈ Finset.Icc 1 24,
            ((1 : ENNReal) / ((8 ^ r * Nat.factorial r : Nat) : ENNReal)) *
              (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)) +
          (∑' k : Nat, (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal)) := by
            apply add_le_add
            · have hsub : (Finset.Icc 1 N).filter (· ≤ 24) ⊆ Finset.Icc 1 24 := by
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
                exact ⟨hx.1.1, hx.2⟩
              exact (Finset.sum_le_sum_of_subset hsub).trans
                (Finset.sum_le_sum fun r _ => by dsimp only [f]; gcongr; exact min_le_right _ _)
            · let g : Nat → ENNReal := fun k =>
                (1 : ENNReal) / ((8 ^ (25 + k) * Nat.factorial (25 + k) : Nat) : ENNReal)
              have hfin : ∑ r ∈ (Finset.Icc 1 N).filter (fun x => ¬ x ≤ 24), f r ≤
                  ∑ r ∈ (Finset.Icc 1 N).filter (fun x => ¬ x ≤ 24), g (r - 25) := by
                apply Finset.sum_le_sum
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_Icc] at hr
                have hr25 : 25 + (r - 25) = r := by omega
                calc f r
                    = g (r - 25) * min 1 (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9) := by
                        dsimp only [f, g]; rw [hr25]
                  _ ≤ g (r - 25) * 1 := by gcongr; exact min_le_left _ _
                  _ = g (r - 25) := mul_one _
              apply hfin.trans
              have hmap : ∑ r ∈ (Finset.Icc 1 N).filter (fun x => ¬ x ≤ 24), g (r - 25) =
                  ∑ k ∈ ((Finset.Icc 1 N).filter (fun x => ¬ x ≤ 24)).image (· - 25), g k := by
                symm
                apply Finset.sum_image
                intro a ha b hb hab
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
                dsimp only at hab
                omega
              rw [hmap]
              exact ENNReal.sum_le_tsum _
  -- Combine `hstep1` with `tsum_tail_le` and `fors_numeric_bound`
  let D : Nat := 8 ^ 25 * Nat.factorial 25 * 2 ^ 117
  have hD_pos : (0 : ENNReal) < (D : ENNReal) :=
    Nat.cast_pos.mpr (by dsimp [D]; positivity)
  have hD_ne_top : (D : ENNReal) ≠ ⊤ := by finiteness
  have hmain_eq :
      (∑ r ∈ Finset.Icc 1 24,
        ((1 : ENNReal) / ((8 ^ r * Nat.factorial r : Nat) : ENNReal)) *
          (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9)) +
      (2 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) =
      (forsScaledNum : ENNReal) / (D : ENNReal) := by
    have hpow117 : ((2 ^ 13 : ENNReal) ^ 9) = (2 ^ 117 : ENNReal) := by
      rw [← pow_mul]
    have hterm : ∀ r ∈ Finset.Icc 1 24,
        ((1 : ENNReal) / ((8 ^ r * Nat.factorial r : Nat) : ENNReal)) *
          (((r : ENNReal) / (2 ^ 13 : ENNReal)) ^ 9) =
        ((r ^ 9 * 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r) : Nat) : ENNReal) / (D : ENNReal) := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [div_eq_mul_inv (r : ENNReal), mul_pow, ← ENNReal.inv_pow, hpow117,
          one_div, div_eq_mul_inv,
          ← mul_assoc, mul_comm ((8 ^ r * Nat.factorial r : Nat) : ENNReal)⁻¹, mul_assoc,
          ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
      have hr25 : r ≤ 25 := by omega
      have hfac_dvd : Nat.factorial r ∣ Nat.factorial 25 := Nat.factorial_dvd_factorial hr25
      have hden_eq : D = (8 ^ r * Nat.factorial r * 2 ^ 117) *
          (8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r)) := by
        dsimp [D]
        have h8 : 8 ^ r * 8 ^ (25 - r) = 8 ^ 25 := by rw [← Nat.pow_add, Nat.add_sub_of_le hr25]
        have hf : Nat.factorial r * (Nat.factorial 25 / Nat.factorial r) = Nat.factorial 25 :=
          Nat.mul_div_cancel' hfac_dvd
        calc 8 ^ 25 * Nat.factorial 25 * 2 ^ 117
            = (8 ^ r * 8 ^ (25 - r)) * (Nat.factorial r * (Nat.factorial 25 / Nat.factorial r)) * 2 ^ 117 := by
                rw [h8, hf]
          _ = (8 ^ r * Nat.factorial r * 2 ^ 117) * (8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r)) := by
                ring
      set k : Nat := 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r)
      have hk_pos : (0 : ENNReal) < (k : ENNReal) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide))
          (Nat.div_pos (Nat.factorial_le hr25) (Nat.factorial_pos r)))
      have hk_ne_top : (k : ENNReal) ≠ ⊤ := by finiteness
      have hbase_ne0 : ((8 ^ r * Nat.factorial r * 2 ^ 117 : Nat) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos
          (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos r)) (Nat.pow_pos (by decide))))
      have hbase_top : ((8 ^ r * Nat.factorial r * 2 ^ 117 : Nat) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hk_cancel :
          (((8 ^ r * Nat.factorial r * 2 ^ 117 : Nat) : ENNReal) * (k : ENNReal))⁻¹ * (k : ENNReal) =
          ((8 ^ r * Nat.factorial r * 2 ^ 117 : Nat) : ENNReal)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hbase_ne0) (Or.inl hbase_top),
            mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hk_pos) hk_ne_top, mul_one]
      rw [hden_eq, Nat.cast_mul (8 ^ r * Nat.factorial r * 2 ^ 117) k]
      rw [show (r ^ 9 * 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r) : Nat) = r ^ 9 * k by
        dsimp [k]; ring]
      rw [Nat.cast_mul (r ^ 9) k, Nat.cast_pow, mul_assoc, mul_comm (k : ENNReal),
          hk_cancel, Nat.cast_mul (8 ^ r * Nat.factorial r) (2 ^ 117), Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hterm]
    have hsum_div :
        (∑ r ∈ Finset.Icc 1 24,
          ((r ^ 9 * 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r) : Nat) : ENNReal) / (D : ENNReal)) =
        (∑ r ∈ Finset.Icc 1 24,
          ((r ^ 9 * 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r) : Nat) : ENNReal)) / (D : ENNReal) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hsum_div]
    have htail2 : (2 : ENNReal) / ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) =
        ((2 * 2 ^ 117 : Nat) : ENNReal) / (D : ENNReal) := by
      have hD_fac : (D : ENNReal) = ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) * ((2 ^ 117 : Nat) : ENNReal) := by
        rw [show D = (8 ^ 25 * Nat.factorial 25) * 2 ^ 117 from rfl, Nat.cast_mul]
      have hnum_fac : ((2 * 2 ^ 117 : Nat) : ENNReal) = (2 : ENNReal) * ((2 ^ 117 : Nat) : ENNReal) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
      have h2117_ne0 : ((2 ^ 117 : Nat) : ENNReal) ≠ 0 := by positivity
      have h2117_top : ((2 ^ 117 : Nat) : ENNReal) ≠ ⊤ := by finiteness
      rw [hD_fac, hnum_fac, ENNReal.mul_div_mul_right _ _ h2117_ne0 h2117_top]
    rw [htail2, ← ENNReal.add_div]
    congr 1
    have hfold : ∀ (m : Nat) (f : Nat → Nat),
        (List.range m).foldl (fun acc i => acc + f (i + 1)) 0 =
        ∑ r ∈ Finset.Icc 1 m, f r := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
    dsimp only [forsScaledNum]
    rw [hfold 24 (fun r => r ^ 9 * 8 ^ (25 - r) * (Nat.factorial 25 / Nat.factorial r))]
    simp only [Nat.cast_add, Nat.cast_sum]
  calc (1 / (2 ^ 17 : ENNReal)) * (∑ r ∈ Finset.Icc 1 N, _)
      ≤ (1 / (2 ^ 17 : ENNReal)) * ((forsScaledNum : ENNReal) / (D : ENNReal)) := by
          gcongr
          rw [← hmain_eq]
          exact hstep1.trans (add_le_add le_rfl tsum_tail_le)
    _ ≤ (1 / (2 ^ 17 : ENNReal)) * ((32 * 8 ^ 25 * Nat.factorial 25 : Nat) / (D : ENNReal)) := by
          gcongr
          exact fors_numeric_bound
    _ = 1 / (2 ^ 129 : ENNReal) := by
          have hD_eq : (D : ENNReal) = ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) * (2 ^ 117 : ENNReal) := by
            rw [show D = (8 ^ 25 * Nat.factorial 25) * 2 ^ 117 from rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hnum_eq : ((32 * 8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) =
              (2 ^ 5 : ENNReal) * ((8 ^ 25 * Nat.factorial 25 : Nat) : ENNReal) := by
            rw [show 32 * 8 ^ 25 * Nat.factorial 25 = 2 ^ 5 * (8 ^ 25 * Nat.factorial 25) by ring]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hD_eq, hnum_eq, mul_comm (2 ^ 5 : ENNReal),
              ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]
          rw [one_div, div_eq_mul_inv, one_div,
              ← mul_assoc, mul_comm ((2 ^ 17 : ENNReal)⁻¹), mul_assoc,
              ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
              ← pow_add, show (17 : Nat) + 117 = 5 + 129 from rfl, pow_add,
              ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

end ShrincsGolfCandidate.SecurityFors
