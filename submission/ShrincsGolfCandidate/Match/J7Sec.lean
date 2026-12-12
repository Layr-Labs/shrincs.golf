import ShrincsGolfCandidate.Match.J8Bill
import ShrincsGolfCandidate.Match.J6Sec

/-!
# Task J7, Deliverables 2 & 3: Window hypothesis `WinBillJ` and `ideal_secure_j7` (`J7Sec.lean`)

Glues together:
- `security_below_keygen` for `Q < Q_KEYGEN`,
- `J6.security_below_two_keygen` for `Q_KEYGEN ≤ Q < Q_MIN`,
- `Red.real_le_det` + `J8.j8_rhs_le_j7_rhs` + `WinBillJ capOf` for `Q_MIN ≤ Q ≤ 2 ^ 127`,
- the trivial `Pr ≤ 1 ≤ Q / 2 ^ 127` bound for `Q > 2 ^ 127`,
into `ideal_secure_j7 : IdealSecure (sizes := Sizes69) idealProgram`.
-/

namespace ShrincsGolfCandidate.J7

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (dK decPrm)
open S2769.Security (cE covL Q_KEYGEN Q_MIN ofQ)
open S2795.Red (BIAS)
open S2795.Transfer
open J3 (mean)
open J4 (repFloor survivalHazard)
open J6 (security_below_two_keygen)
open scoped ENNReal

/-- **Deliverable 2 (`WinBillJ`)**: numeric window hypothesis in the J4/J7 survival shape,
parameterized by a per-budget early-hit cap `capOf : ℕ → ℕ`. The adversary `adv` enters only
through the tape mean `J3.mean adv (capOf Q) ...`. -/
def WinBillJ (capOf : ℕ → ℕ) : Prop :=
  ∀ (adv : Adversary Sizes69) (Q : ℕ), Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
    BIAS *
      (((mean adv (capOf Q) fun w raw z =>
          fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
        (Q : ℝ≥0∞) * mRep +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366))) +
        ofQ (33 / 10 / 2 ^ 130)) +
      ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- Convenience bridge for window tables: because the tape mean in `WinBillJ` does not depend on
the adversary (`mean_survival_eq_tape`), proving the adversary-free tape expectation inequality
discharges `WinBillJ capOf`. -/
theorem winBillJ_of_tape (capOf : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 →
      BIAS *
        (((expectedValue ($ᵗ Plant) fun w =>
            expectedValue ($ᵗ CtrTab) fun raw =>
              expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + capOf Q)) fun t =>
                fr 1 (2 ^ 256) * (Q : ℝ≥0∞) +
                  (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - repFloor)) ^ Q)) +
          (Q : ℝ≥0∞) * mRep +
          ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap (capOf Q) Q + ofQ (1 / 2 ^ 160)) +
          ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
            ofQ (1 / 2 ^ 366))) +
          ofQ (33 / 10 / 2 ^ 130)) +
        ofQ (1 / 2 ^ 128) ≤ (Q : ℝ≥0∞) / 2 ^ 127) :
    WinBillJ capOf := by
  intro adv Q hlo hhi
  rw [mean_survival_eq_tape adv Q (capOf Q)]
  exact h Q hlo hhi

/-- **Deliverable 3 (`ideal_secure_j7`)**: security of `idealProgram` under `WinBillJ capOf`,
splitting into:
* `Q < Q_KEYGEN`: `security_below_keygen` (probability `0`),
* `Q_KEYGEN ≤ Q < Q_MIN`: `J6.security_below_two_keygen` (no signing query possible),
* `Q_MIN ≤ Q ≤ 2 ^ 127`: `Red.real_le_det` + `J8.j8_rhs_le_j7_rhs` + `WinBillJ capOf`,
* `Q > 2 ^ 127`: trivial (`Pr ≤ 1 ≤ Q / 2 ^ 127`). -/
theorem ideal_secure_j7 (capOf : ℕ → ℕ) (hW : WinBillJ capOf) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_KEYGEN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q < Q_MIN
  · exact security_below_two_keygen adv Q (Nat.le_of_not_lt h1) h2
  by_cases h3 : Q ≤ 2 ^ 127
  · exact (real_le_det adv Q).trans
      ((add_le_add
        (mul_le_mul' le_rfl (add_le_add ((J8.real_survival_bill_j8_cap adv Q (capOf Q) h3).trans
          (J8.j8_rhs_le_j7_rhs adv Q (capOf Q))) le_rfl))
        le_rfl).trans
        (hW adv Q (Nat.le_of_not_lt h2) h3))
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h3).le

end ShrincsGolfCandidate.J7
