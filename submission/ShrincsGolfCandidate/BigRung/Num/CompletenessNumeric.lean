/-
Stream NUM (in PROB). The completeness instance for the FROZEN rates and cutoffs (the field
`SearchFacts.numeric`): the union bound over every search of one key,

    Σ_s ρ_s ^ cutoff_s = 2^256 (1-g)^(2^25) + Σ_i 2^(39 - 10 i) (1-p_i)^(2^23) ≤ 2^-128.

Each term by Bernoulli, `(1-p)^(m t) ≤ (1 + m p)^(-t)` (`Num.Base.pow_one_sub_le`), with `m = 2^16, t = 2^9`
for the digest search and `m = 2^15, t = 2^8` for the layer searches: the five terms are below
`2^-252.5, 2^-192.7, 2^-202.7, 2^-212.7, 2^-150.5` (the reference computation with `exp` gives `2^-190.6` in
total; Bernoulli loses on the top layer, which still leaves `2^-150` against `2^-128`).
-/
import ShrincsGolfCandidate.BigRung.Num.Base

namespace ShrincsGolfCandidate.BigRung.Num

open ShrincsGolf ENNReal ShrincsGolfCandidate.BigRung.Skeleton

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ : BitVec n ≃ Fin (2 ^ n)),
    Fintype.card_fin]

/-- One term of the union bound, from its rational form. -/
theorem term_le {p b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (card m t : ℕ)
    (h : (card : ℝ) * (1 / (1 + m * p)) ^ t ≤ b) :
    (card : ℝ≥0∞) * ENNReal.ofReal (1 - p) ^ (m * t) ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (pow_one_sub_le hp0 hp1 m t) (by positivity)

/-- The rational inequality of one term, cleared to one comparison of naturals (GMP in the kernel). -/
theorem rat_bound {N K m t card e : ℕ} (h : card * 2 ^ (K * t) * 2 ^ e ≤ (2 ^ K + m * N) ^ t) :
    (card : ℝ) * (1 / (1 + m * ((N : ℝ) / 2 ^ K))) ^ t ≤ 1 / 2 ^ e := by
  have e1 : (1 : ℝ) / (1 + m * ((N : ℝ) / 2 ^ K)) = 2 ^ K / (2 ^ K + m * N) := by
    field_simp
  rw [e1, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
  exact_mod_cast h

theorem pD_eq : pD = (ADMISSIBLE_NUM : ℝ) / 2 ^ 180 := by
  unfold pD ADMISSIBLE_DEN
  push_cast
  rfl

theorem digest_term : (2 ^ 256 : ℕ) * digestRejectBound ^ DIGEST_CUTOFF ≤ ENNReal.ofReal (1 / 2 ^ 250) := by
  rw [digestRejectBound_eq, show DIGEST_CUTOFF = 2 ^ 16 * 2 ^ 9 by decide]
  refine term_le pD_nonneg pD_le_one _ _ _ ?_
  rw [pD_eq]
  push_cast
  exact rat_bound (by decide +kernel)

theorem layer_term (i : Fin LAYERS) :
    (2 ^ keyBits i : ℕ) * layerRejectBound i ^ LAYER_CUTOFF ≤
      ENNReal.ofReal (![1 / 2 ^ 190, 1 / 2 ^ 200, 1 / 2 ^ 210, 1 / 2 ^ 150] i) := by
  rw [layerRejectBound_eq, show LAYER_CUTOFF = 2 ^ 15 * 2 ^ 8 by decide]
  refine term_le (pL_nonneg i) (pL_le_one i) _ _ _ ?_
  unfold pL
  fin_cases i <;> exact rat_bound (by decide +kernel)

/-- **The union bound for the frozen parameters** (`SearchFacts.numeric`). -/
theorem completeness_numeric : ∑ s : SearchId, rejectBound s ^ cutoff s ≤ FAILURE := by
  rw [Fintype.sum_sum_type]
  have hD : ∑ msg : Message, rejectBound (.inl msg) ^ cutoff (.inl msg) =
      ((2 ^ 256 : ℕ) : ℝ≥0∞) * digestRejectBound ^ DIGEST_CUTOFF := by
    show ∑ _msg : Message, digestRejectBound ^ DIGEST_CUTOFF = _
    rw [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
  have hL : ∑ key : LayerKey, rejectBound (.inr key) ^ cutoff (.inr key) =
      ∑ i : Fin LAYERS, ((2 ^ keyBits i : ℕ) : ℝ≥0∞) * layerRejectBound i ^ LAYER_CUTOFF := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ∑ _y : Fin (2 ^ keyBits i), layerRejectBound i ^ LAYER_CUTOFF = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hD, hL, Fin.sum_univ_four]
  calc _ ≤ ENNReal.ofReal (1 / 2 ^ 250) +
        (ENNReal.ofReal (1 / 2 ^ 190) + ENNReal.ofReal (1 / 2 ^ 200) + ENNReal.ofReal (1 / 2 ^ 210) +
          ENNReal.ofReal (1 / 2 ^ 150)) :=
        add_le_add digest_term (add_le_add (add_le_add (add_le_add (layer_term 0) (layer_term 1))
          (layer_term 2)) (layer_term 3))
    _ = ENNReal.ofReal (1 / 2 ^ 250 + (1 / 2 ^ 190 + 1 / 2 ^ 200 + 1 / 2 ^ 210 + 1 / 2 ^ 150)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
          (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (1 / 2 ^ 128) := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = FAILURE := by
        rw [FAILURE, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

end ShrincsGolfCandidate.BigRung.Num

#print axioms ShrincsGolfCandidate.BigRung.Num.completeness_numeric
