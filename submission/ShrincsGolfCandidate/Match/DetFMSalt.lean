import ShrincsGolfCandidate.S2795.Cost
import ShrincsGolfCandidate.Match.SkelParams

/-!
# Early-hit tail of the digest game at `SALT_BITS` bits (`DetFMSalt.lean`)

`S2795/Cost.lean` (section 2 and `detFMHyp_r97`) with the salt group `ZMod (2 ^ SALT_BITS)`: rate `q = (2 - p) / 2^SALT_BITS`,
`Q·q ≤ 2^(128 - SALT_BITS)` for `Q ≤ 2^127`, cap `EARLY_CAPM = 2^(128 - SALT_BITS) + 2^(117 - SALT_BITS)`, tail `e^-255`
(`w = 1/2048`). At 97 these are the frozen 97-bit numbers.
-/

namespace ShrincsGolfCandidate.S2769.DetFMSalt

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost (exp_w_le_r97 r97Cost detGame_badH_le_avg)
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000

theorem salt_pos : 1 ≤ SALT_BITS := by decide
theorem salt_small : SALT_BITS ≤ 117 := by decide

/-- `2^(128 - S) = 2^(117 - S) · 2^11`. -/
theorem qq_split : (2 : ℝ) ^ (128 - SALT_BITS) = 2 ^ (117 - SALT_BITS) * 2048 := by
  rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, ← pow_add, show 117 - SALT_BITS + 11 = 128 - SALT_BITS by decide]

theorem cap_ratio_le_salt (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ (128 - SALT_BITS)) :
    (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (EARLY_CAPM + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2 ^ (128 - SALT_BITS) := by
    have h := ENNReal.toReal_mono (by simp) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simpa using h
  rw [qq_split] at hQqr
  set n : ℕ := EARLY_CAPM + 1 with hn
  have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q = ENNReal.ofReal ((1 + qr / 2048) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp (2 ^ (117 - SALT_BITS)) := by
    calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 2048)]
      _ = Real.exp (Q * (qr / 2048)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 ^ (117 - SALT_BITS)) := by
          apply Real.exp_le_exp.mpr
          have : (Q : ℝ) * (qr / 2048) = (Q * qr) / 2048 := by ring
          rw [this, div_le_iff₀ (by norm_num)]; exact hQqr
  have hden : (1 + ENNReal.ofReal (1 / 2048)) ^ n = ENNReal.ofReal ((1 + 1 / 2048) ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  have hden_ge : Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) ≤ (1 + 1 / 2048) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le_r97 n
  have hdpos : 0 < ((1 : ℝ) + 1 / 2048) ^ n := by positivity
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + qr / 2048) ^ Q / (1 + 1 / 2048) ^ n
      ≤ Real.exp (2 ^ (117 - SALT_BITS)) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (2 ^ (117 - SALT_BITS) - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; unfold EARLY_CAPM; push_cast; norm_num

theorem tail_cap_le_salt {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ (128 - SALT_BITS)) :
    Pr[fun x => EARLY_CAPM < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top EARLY_CAPM).trans
    (cap_ratio_le_salt Q q hq hQq)

theorem r97Cost_le_salt {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hMF : MaxFormHyp P covered L EARLY_CAPM cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ (128 - SALT_BITS))
    (hC2 : Cov2Hyp P covered L EARLY_CAPM m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) := by
  refine (detGame_badH_le_avg P covered hmono adv Q L EARLY_CAPM cc θ hθ0 hθt).trans ?_
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hMF) (tail_cap_le_salt hFM hq hQq))
    (add_le_add (mul_le_mul' le_rfl (ev_sq_le_of_FM hFM)) (mul_le_mul' le_rfl hC2))

/-- `DetFMHyp` at `G = ZMod (2^SALT_BITS)`, `Msg = Message`, `Q ≤ 2^127`:
    rate `q = (2 - p) / 2^SALT_BITS ≤ 2^-(SALT_BITS - 1)`, `Q · q ≤ 2^(128 - SALT_BITS)`. -/
theorem detFMHyp_salt {D : Type} (P : Prm (ZMod (2 ^ SALT_BITS)) D)
    (hline : ∀ r i, P.line r i = r + (i : ZMod (2 ^ SALT_BITS)))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ SALT_BITS)⁻¹)
    (adv : Adv (ZMod (2 ^ SALT_BITS)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ SALT_BITS) ∧
      (2 - P.accProb) / 2 ^ SALT_BITS ≠ ⊤ ∧
      (2 - P.accProb) / 2 ^ SALT_BITS ≤ ((2 : ℝ≥0∞) ^ (SALT_BITS - 1))⁻¹ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ SALT_BITS) ≤ 2 ^ (128 - SALT_BITS) := by
  have hcardN : Fintype.card (ZMod (2 ^ SALT_BITS)) = 2 ^ SALT_BITS := ZMod.card _
  have hcard : (Fintype.card (ZMod (2 ^ SALT_BITS)) : ℝ≥0∞) = 2 ^ SALT_BITS := by
    rw [hcardN, Nat.cast_pow, Nat.cast_ofNat]
  have hq_le : (2 - P.accProb) / (2 : ℝ≥0∞) ^ SALT_BITS ≤ ((2 : ℝ≥0∞) ^ (SALT_BITS - 1))⁻¹ := by
    calc (2 - P.accProb) / (2 : ℝ≥0∞) ^ SALT_BITS
        ≤ 2 / (2 : ℝ≥0∞) ^ SALT_BITS := ENNReal.div_le_div_right tsub_le_self _
      _ = ((2 : ℝ≥0∞) ^ (SALT_BITS - 1))⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ SALT_BITS = 2 * 2 ^ (SALT_BITS - 1) by rw [← pow_succ', Nat.sub_add_cancel salt_pos],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hq_top : (2 - P.accProb) / (2 : ℝ≥0∞) ^ SALT_BITS ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hq_le
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ SALT_BITS) ≤ 2 ^ (128 - SALT_BITS) := by
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ SALT_BITS)
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ (SALT_BITS - 1))⁻¹ := mul_le_mul' (by exact_mod_cast hQ) hq_le
      _ = 2 ^ (128 - SALT_BITS) := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ (128 - SALT_BITS) * 2 ^ (SALT_BITS - 1) by
              rw [← pow_add, show 128 - SALT_BITS + (SALT_BITS - 1) = 127 by decide],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  refine ⟨?_, hq_top, hq_le, hQq⟩
  have hFM := detFMHyp_of_adaptiveEarlyHit P (1 : ZMod (2 ^ SALT_BITS))
    (fun r i => by simpa using hline r i)
    (fun r => by rw [hr0 r, hcard]) adv Q L
  rwa [hcard] at hFM

end ShrincsGolfCandidate.S2769.DetFMSalt
