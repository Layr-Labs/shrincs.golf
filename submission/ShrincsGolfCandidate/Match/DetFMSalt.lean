-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Cost
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S54.Bridge

/-! Early-hit tail for the 91-bit secret-step game at full budget. -/

namespace ShrincsGolfCandidate.S2769.DetFMSalt

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost (exp_w_le_r97)
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000

theorem cap_ratio_le_salt (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2^36 + 2^17) :
    (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (EARLY_CAPM + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2^36 + 2^17 := by
    have h := ENNReal.toReal_mono (by simp) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add (by simp) (by simp)] at h
    simpa using h
  set n : ℕ := EARLY_CAPM + 1 with hn
  have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q = ENNReal.ofReal ((1 + qr / 2048) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp ((2^36 + 2^17) / 2048) := by
    calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 2048)]
      _ = Real.exp (Q * (qr / 2048)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((2^36 + 2^17) / 2048) := by
          apply Real.exp_le_exp.mpr
          have : (Q : ℝ) * (qr / 2048) = (Q * qr) / 2048 := by ring
          rw [this]; exact div_le_div_of_nonneg_right hQqr (by norm_num)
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
      ≤ Real.exp ((2^36 + 2^17) / 2048) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp ((2^36 + 2^17) / 2048 - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; unfold EARLY_CAPM; push_cast; norm_num

theorem tail_cap_le_salt {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2^36 + 2^17) :
    Pr[fun x => EARLY_CAPM < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top EARLY_CAPM).trans
    (cap_ratio_le_salt Q q hq hQq)

/-- At the full budget the actual stride law supplies the sharper mean. -/
theorem stride_tail {D Msg : Type} [DecidableEq Msg] [Fintype Msg] (P : S54.Params D)
    (hline : P.line = S54.lineG) (hr : P.r0Dist = S54.r0Dist)
    (hT : P.T ≤ 2^26) (ha : P.accProb.toReal ≤ 1/2^16)
    (adv : Adv S54.Salt Msg D) (Q L : ℕ) (hQ : Q ≤ 2^127) :
    Pr[fun c => EARLY_CAPM < c.early.length | S54.detGame P adv Q L] ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  obtain ⟨hFM,hq,_,hQq⟩ := S54.detFMHyp_stride P hline hr hT ha adv Q L hQ
  exact tail_cap_le_salt hFM hq hQq

end ShrincsGolfCandidate.S2769.DetFMSalt
