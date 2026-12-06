import ShrincsGolfCandidate.Lib.BlindBoundMaxForm
import Mathlib.Tactic

/-!
# `Cubic3S` Module D: 1-Line Linear `MaxFormHyp` + `Q`-Dependent `θ(Q)` `O5` Closure

Eliminates `PairDP`, `NegAssoc`, and `VarDecomp` for `MaxFormHyp`, and removes `Bgs4`'s constant-`θ`
`2^31` penalty in `O5`:
1. `maxFormHyp_of_mean`: pointwise `max c y ≤ c + y` gives `MaxFormHyp P covered L N cc (cc + μ)`
   directly from the first moment `E[Ycov] ≤ μ` (**5 lines**).
2. `o5_of_qdep_theta`: choosing `θ(Q) = t₀ / (1 + Q · q)` inside `∀ Q ∈ [1, 2^127]` collapses
   `θ(Q) · (Q·q + (Q·q)²) + θ(Q)⁻¹ · m₂ ≤ Q · (t₀ · q + t₀⁻¹ · (1 + q) · m₂)`, cutting the
   AM-GM overhead from `2^31 ×` down to `2 · √(m₂ · 2^-96)`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.R97
open scoped ENNReal

variable {G D : Type}

/-- **1-Line Linear `MaxFormHyp`**: `E[max(c, Ycov)] ≤ c + E[Ycov]`. -/
theorem maxFormHyp_of_mean (P : Prm G D) (covered : List D → D → Prop) (L N : Nat)
    {cc μ : ℝ≥0∞}
    (hμ : expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t) ≤ μ) :
    MaxFormHyp P covered L N cc (cc + μ) := by
  unfold MaxFormHyp
  calc expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t))
      ≤ expectedValue (sampleList P.dist (L + N)) (fun t => cc + Ycov P covered t) :=
        expectedValue_mono _ fun _ => max_le le_self_add le_add_self
    _ = expectedValue (sampleList P.dist (L + N)) (fun _ => cc) +
          expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t) :=
        expectedValue_add _ _ _
    _ ≤ cc + μ := add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) hμ

/-- **`Q`-Dependent `θ(Q)` `O5` Closure**:
    For ANY `Q ≥ 1`, setting `θ(Q) = t₀ / (1 + Q·q)` reduces the `O5` inequality to a single
    `Q`-free inequality `B + exp(-255) + t₀·q + t₀⁻¹·(1 + q)·m₂ ≤ 2^-127`! -/
theorem o5_of_qdep_theta {B q m₂ t₀ : ℝ≥0∞}
    (hq_t : q ≠ ⊤) (ht0 : t₀ ≠ 0) (ht_t : t₀ ≠ ⊤)
    (hUni : B + ENNReal.ofReal (Real.exp (-255)) + (t₀ * q + t₀⁻¹ * (1 + q) * m₂) ≤
      ((2 : ℝ≥0∞) ^ 127)⁻¹)
    (Q : ℕ) (hQ1 : 1 ≤ Q) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  set d : ℝ≥0∞ := 1 + (Q : ℝ≥0∞) * q with hd_def
  have hd0 : d ≠ 0 := by rw [hd_def]; simp
  have hdt : d ≠ ⊤ := by
    rw [hd_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q) hq_t⟩
  refine ⟨t₀ / d, ?_, ?_, ?_⟩
  · exact ENNReal.div_ne_zero.mpr ⟨ht0, hdt⟩
  · exact ENNReal.div_ne_top ht_t hd0
  · have hQge : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) := by exact_mod_cast hQ1
    -- Term 1: (t₀ / d) * (Q*q + (Q*q)^2) = Q * (t₀ * q)
    have hT1 : (t₀ / d) * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) = (Q : ℝ≥0∞) * (t₀ * q) := by
      have hfac : (Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2 = ((Q : ℝ≥0∞) * q) * d := by
        rw [hd_def, sq]; ring
      rw [hfac, div_eq_mul_inv, mul_assoc, mul_left_comm d⁻¹, ENNReal.inv_mul_cancel hd0 hdt, mul_one]
      ring
    -- Term 2: (t₀ / d)⁻¹ * m₂ = t₀⁻¹ * d * m₂ ≤ Q * (t₀⁻¹ * (1 + q) * m₂)
    have hT2 : (t₀ / d)⁻¹ * m₂ ≤ (Q : ℝ≥0∞) * (t₀⁻¹ * (1 + q) * m₂) := by
      have hinv : (t₀ / d)⁻¹ = t₀⁻¹ * d := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ht0) (Or.inl ht_t), inv_inv]
      have hd_le : d ≤ (Q : ℝ≥0∞) * (1 + q) := by
        rw [hd_def, mul_add, mul_one]
        exact add_le_add hQge le_rfl
      rw [hinv]
      calc t₀⁻¹ * d * m₂ ≤ t₀⁻¹ * ((Q : ℝ≥0∞) * (1 + q)) * m₂ := by gcongr
        _ = (Q : ℝ≥0∞) * (t₀⁻¹ * (1 + q) * m₂) := by ring
    -- Term 3: exp(-255) ≤ Q * exp(-255)
    have hT3 : ENNReal.ofReal (Real.exp (-255)) ≤ (Q : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-255)) := by
      calc ENNReal.ofReal (Real.exp (-255)) = 1 * ENNReal.ofReal (Real.exp (-255)) := (one_mul _).symm
        _ ≤ (Q : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-255)) := by gcongr
    calc (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
            ((t₀ / d) * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + (t₀ / d)⁻¹ * m₂)
        ≤ (Q : ℝ≥0∞) * B + (Q : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-255)) +
            ((Q : ℝ≥0∞) * (t₀ * q) + (Q : ℝ≥0∞) * (t₀⁻¹ * (1 + q) * m₂)) := by
          rw [hT1]; exact add_le_add (add_le_add le_rfl hT3) (add_le_add le_rfl hT2)
      _ = (Q : ℝ≥0∞) * (B + ENNReal.ofReal (Real.exp (-255)) + (t₀ * q + t₀⁻¹ * (1 + q) * m₂)) := by ring
      _ ≤ (Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 127)⁻¹ := by gcongr
      _ = (Q : ℝ≥0∞) / 2 ^ 127 := by rw [div_eq_mul_inv]

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5
