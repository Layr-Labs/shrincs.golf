import ShrincsGolf.Security

/-! # Statements

The certificate and its statements, including compression moment bounds and the verification
cycle and compression ceilings. `expectedValue c g` is the expectation of `g result` over `c`;
probabilities and expectations live in `ENNReal`, the nonnegative reals with infinity. -/

namespace ShrincsGolf
open OracleComp OracleComp.EvalDist

/-- **Admission.** Sizes within bounds; each image within the size limit, with aligned,
nonoverlapping buffers below its data. -/
def Submission.Admission (submission : Submission) : Prop :=
  submission.sizes.Valid ∧
    ∀ program, (submission.image program).Valid submission.sizes submission.layout

instance (submission : Submission) : Decidable submission.Admission := by
  unfold Submission.Admission; infer_instance

/-- **Completeness.** -/
def Submission.Completeness (submission : Submission) : Prop :=
  ∀ secretKey,
    1 - FAILURE ≤ Pr[= true | withRandomOracle (submission.everyMessageSucceeds secretKey)]

/-- **Compression budgets:** `E[2^(λ_P * N_P / BUDGET_P)] ≤ 2^λ_P`.
Keygen and signing use tail parameter 16. The distribution is
an honest run with a uniform message and random oracle, separately for every secret key. -/
def Submission.CompressionBudgets (submission : Submission) : Prop :=
  ∀ secretKey program (budget : Nat), program.budget = some budget →
    expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                      withRandomOracle (submission.honest secretKey message))
      (fun result => (2 : ENNReal) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (result.compressions program : ℝ) / budget))
      ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER

/-- **Verification cycles.** Every direct verification input is bounded, including arbitrary
public keys, messages and signatures, accepted or rejected. Counts HASH and ordinary instructions;
failed runs retain their cost. No honest-run or success premise is required. -/
def Submission.VerificationCycles (submission : Submission) (C : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    (evalWithAnswerFn hash (submission.run .verify input)).cycles ≤ C

/-- **Verification compressions.** Every direct verification input obeys the exact compression
allowance per signature byte, for every oracle, including rejected and failed runs.
This is a universal bound, independent of the cycle ceiling and honest-run moment budgets. -/
def Submission.VerificationCompressionLimit (submission : Submission) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR *
        (evalWithAnswerFn hash (submission.run .verify input)).compressions ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature

/-- **Security.** No bound on the adversary's computation or private randomness; only hash calls
count. -/
def Submission.Security (submission : Submission) : Prop :=
  ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
      ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS

/-- **Termination.** Inputs include arbitrary messages, keys, and signatures. A run cut off at
`CYCLE_LIMIT` instructions has spent at least that many cycles, so it never satisfies this. -/
def Submission.Termination (submission : Submission) : Prop :=
  ∀ (hash : Hash) (program : Program) (input : Input submission.sizes program),
    (evalWithAnswerFn hash (submission.run program input)).cycles < CYCLE_LIMIT

/-- Ranking uses signature size then total program bytes; `C` bounds total verification cycles.
Verification also has a universal compression ceiling. Keygen and signing have probabilistic
compression budgets; termination bounds all inputs. -/
structure Certificate (submission : Submission) (C : Nat) : Prop where
  admission : submission.Admission
  completeness : submission.Completeness
  compressionBudgets : submission.CompressionBudgets
  verificationCycles : submission.VerificationCycles C
  verificationCycleLimit :
    C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE
  verificationCompressionLimit : submission.VerificationCompressionLimit
  security : submission.Security
  termination : submission.Termination

end ShrincsGolf
