import ShrincsGolfCandidate.Match.J8Bill
import ShrincsGolfCandidate.Match.J7Sec

/-!
# Task J8: Window hypothesis `WinBillJ8` and `ideal_secure_j8` (`J8Sec.lean`)

Glues together:
- `security_below_keygen` for `Q < Q_KEYGEN`,
- `J6.security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`,
- `Red.real_le_det` + `J8.real_survival_bill_j8_cap` + `WinBillJ8 capOf` for `Q_MIN ≤ Q ≤ 2 ^ 127`,
- the trivial `Pr ≤ 1 ≤ Q / 2 ^ 127` bound for `Q > 2 ^ 127`,

into `ideal_secure_j8 (capOf) (hW : WinBillJ8 capOf) : IdealSecure (sizes := Sizes69) idealProgram`.
Also provides the adversary-free bridge `winBillJ8_of_tape` and monotonicity `winBillJ8_of_winBillJ`.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769 S2769.Scheme S2769.Red
open PkJ (dK decPrm)
open S2769.Security (cE covL Q_KEYGEN Q_MIN ofQ)
open S2795.Red (BIAS)
open S2795.Transfer
open J3 (mean)
open J6 (security_below_two_keygen)
open J7 (earlyStrongCap WinBillJ)
open scoped ENNReal

/-- Numeric window hypothesis in the J8 survival shape (linear floor `PkE.nS = 1 / 2^128`,
survival hazard `hazardJ8 = max cE Ycov - PkE.nS`, NO `Q * mRep` term), parameterized by
a per-budget early-hit cap `capOf : ℕ → ℕ`. The adversary `adv` enters only through the
tape mean `J3.mean adv (capOf Q) ...`. -/
def WinBillJ8 (capOf : ℕ → ℕ) : Prop :=
  ∀ (adv : Adversary Sizes69) (Q : ℕ), Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
    BIAS *
      (((mean adv (capOf Q) fun w raw z =>
          PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - hazardJ8 w raw z.base z.early) ^ Q)) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366))) +
        ofQ (33 / 10 / 2 ^ 130)) +
      ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- Adversary-free bridge for window tables: discharging the direct tape expectation bound
proves `WinBillJ8 capOf`. -/
theorem winBillJ8_of_tape (capOf : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
      BIAS *
        (((expectedValue ($ᵗ Plant) fun w =>
            expectedValue ($ᵗ CtrTab) fun raw =>
              expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + capOf Q)) fun t =>
                PkE.nS * (Q : ℝ≥0∞) +
                  (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - PkE.nS)) ^ Q)) +
          ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
          ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
            ofQ (1 / 2 ^ 366))) +
          ofQ (33 / 10 / 2 ^ 130)) +
        ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    WinBillJ8 capOf := by
  intro adv Q hlo hhi
  rw [mean_survival_j8_eq_tape adv Q (capOf Q)]
  exact h Q hlo hhi

/-- J8's window obligation is strictly easier than J7's (`WinBillJ capOf → WinBillJ8 capOf`). -/
theorem winBillJ8_of_winBillJ (capOf : ℕ → ℕ) (h : WinBillJ capOf) : WinBillJ8 capOf := by
  intro adv Q hlo hhi
  exact (add_le_add
    (mul_le_mul' le_rfl (add_le_add (j8_rhs_le_j7_rhs adv Q (capOf Q)) le_rfl))
    le_rfl).trans (h adv Q hlo hhi)

/-- **Headline J8 security theorem (`ideal_secure_j8`)**: security of `idealProgram` under
`WinBillJ8 capOf`, using the J6/J7 four-way budget split:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `J6.security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `Red.real_le_det` + `real_survival_bill_j8_cap` + `WinBillJ8 capOf`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2 ^ 127`). -/
theorem ideal_secure_j8 (capOf : ℕ → ℕ) (hW : WinBillJ8 capOf) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · exact (real_le_det adv Q).trans
      ((add_le_add
        (mul_le_mul' le_rfl (add_le_add (real_survival_bill_j8_cap adv Q (capOf Q) h3) le_rfl))
        le_rfl).trans
        (hW adv Q (Nat.le_of_not_lt h2) h3))
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

end ShrincsGolfCandidate.J8
