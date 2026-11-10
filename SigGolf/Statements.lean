import SigGolf.Security

/-! # Statements

The statements a certificate proves, including per-algorithm compression ceilings, and the certificate
itself. `expectedValue c g` is the expectation of `g result` over the computation `c`;
probabilities and expectations live in `ENNReal`, the nonnegative reals with infinity. -/

namespace SigGolf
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

/-- **Compression budgets:** `E_{H,M}[2^(N_P / BUDGET_P)] ≤ 2`. -/
def Submission.CompressionBudgets (submission : Submission) : Prop :=
  ∀ secretKey program (budget : Nat), program.budget = some budget →
    expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                      withRandomOracle (submission.honest secretKey message))
      (fun result => (2 : ENNReal) ^ ((result.compressions program : ℝ) / budget)) ≤ 2

/-- **Verification compressions.** Only successful honest runs are bounded here; arbitrary
witnesses fall under `Termination`. Neither ordinary instructions nor witness bytes add
compressions. -/
def Submission.VerificationCompressions (submission : Submission) (C : Nat) : Prop :=
  ∀ (hash : Hash) secretKey message,
    let result := evalWithAnswerFn hash (submission.honest secretKey message)
    result.success = true → result.compressions .verify ≤ C

/-- **Security.** No bound on the adversary's computation or private randomness; only hash calls
count. -/
def Submission.Security (submission : Submission) : Prop :=
  ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | submission.securityExperiment adversary]
      ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS

/-- **Termination.** Inputs include arbitrary caches, signatures, and witnesses. A run cut off at
`CYCLE_LIMIT` instructions has spent at least that many cycles, so it never satisfies this. -/
def Submission.Termination (submission : Submission) : Prop :=
  ∀ (hash : Hash) (program : Program) (input : Input submission.sizes program),
    (evalWithAnswerFn hash (submission.run program input)).cycles < CYCLE_LIMIT

/-- Correctness and admissibility only; promotion ranking is defined separately.
`C` bounds verification compressions.
Keygen and signing ceilings include failed runs and arbitrary signing caches. -/
structure Certificate (submission : Submission) (C : Nat) : Prop where
  admission : submission.Admission
  completeness : submission.Completeness
  compressionBudgets : submission.CompressionBudgets
  verificationCompressions : submission.VerificationCompressions C
  verificationCompressionLimit :
    C ≤ submission.sizes.signature * VERIFICATION_COMPRESSIONS_PER_BYTE
  keygenCompressions : ∀ (hash : Hash) (secretKey : SecretKey),
    (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions ≤ BUDGET_KEYGEN
  signingCompressions : ∀ (hash : Hash) (input : Input submission.sizes .sign),
    (evalWithAnswerFn hash (submission.run .sign input)).compressions ≤ BUDGET_SIGN
  security : submission.Security
  termination : submission.Termination

end SigGolf
