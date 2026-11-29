import ShrincsGolf

/-!
# Private historical cost model

This module shares the trusted contract's data types, decoding, memory, oracle,
and budgets. Its interpreter charges the historical 300 cycles per HASH block,
and its internal certificate retains the historical 2,000-cycle density.
These definitions are proof intermediates, not the submitted contract. The final
solution must transfer their semantics to the trusted interpreter and prove the
current certificate's resource limits.
-/

namespace LegacyGolf
open OracleComp OracleSpec

export ShrincsGolf (Byte Bytes SecretKey Message PublicKey Program Sizes Layout
  BUDGET_KEYGEN BUDGET_SIGN COMPRESSION_TAIL_PARAMETER
  VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR
  VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR
  SECURITY_BITS LIFETIME FAILURE CYCLE_LIMIT MEMORY_BYTES MAX_PROGRAM_BYTES MAX_SIGNATURE_BYTES
  Query HashSpec Hash World withRandomOracle hashCost countedOracle
  Input Output bytes inputBuffers initialState readOutput RunResult HonestResult
  SigningSpec SigningLog Forgery Adversary)

/-- A genuine type abbreviation retains the private namespace for field notation. -/
abbrev Submission := ShrincsGolf.Submission

/-- Historical HASH price used only by the private proof model. -/
def ORACLE_QUERY_RISCV_CYCLES : Nat := 300
/-- Historical certificate density used only for internal proof assembly. -/
def VERIFICATION_CYCLES_PER_BYTE : Nat := 2000

namespace Program
export ShrincsGolf.Program (keygen sign verify budget tailParameter)
end Program
namespace Sizes
export ShrincsGolf.Sizes (mk signature Valid)
end Sizes
namespace Layout
export ShrincsGolf.Layout (mk message secretKey publicKey signature)
end Layout
namespace Query
export ShrincsGolf.Query (blocks)
end Query
namespace Submission
export ShrincsGolf.Submission (mk)
abbrev sizes (submission : Submission) := ShrincsGolf.Submission.sizes submission
abbrev layout (submission : Submission) := ShrincsGolf.Submission.layout submission
abbrev image (submission : Submission) := ShrincsGolf.Submission.image submission
abbrev Admission (submission : Submission) := ShrincsGolf.Submission.Admission submission
end Submission
namespace RunResult
export ShrincsGolf.RunResult (mk output cycles compressions)
end RunResult
namespace HonestResult
export ShrincsGolf.HonestResult (mk success compressions)
end HonestResult
namespace Forgery
export ShrincsGolf.Forgery (signature)
end Forgery
namespace SigningLog
export ShrincsGolf.SigningLog (WithinLifetime Contains)
end SigningLog

namespace Riscv
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter OracleComp OracleSpec
export ShrincsGolf.Riscv (Image dataBase layoutBuffers DisjointBuffers LayoutValid
  initialMachine rangeValid accessValid readBuffer WordOp Instruction decodeInstruction
  wordResult memoryArgumentsValid ordinaryStep instructionCycles fetch hashArgumentsValid
  hashInput writeHash Exit Execution)
namespace Image
export ShrincsGolf.Riscv.Image (mk code data byteSize Valid)
end Image
namespace WordOp
export ShrincsGolf.Riscv.WordOp (add sub sll srl sra mul div divu rem remu)
end WordOp
namespace Instruction
export ShrincsGolf.Riscv.Instruction (base word sraiw)
end Instruction
namespace Exit
export ShrincsGolf.Riscv.Exit (success failure unfinished)
end Exit
namespace Execution
export ShrincsGolf.Riscv.Execution (mk exit state cycles compressions charge)
end Execution

def execute (image : Image) : Nat → MachineState → OracleComp HashSpec Execution
  | 0, state => pure { exit := .unfinished, state := state, cycles := 0, compressions := 0 }
  | steps + 1, state =>
    match fetch image state with
    | none => pure { exit := .failure, state := state, cycles := 0, compressions := 0 }
    | some (.base .ECALL) =>
      if state.getReg .x5 = 0 && hashArgumentsValid state then do
        let input := hashInput state
        let answer ← HashSpec.query input
        let result ← execute image steps (writeHash state answer)
        return result.charge (ORACLE_QUERY_RISCV_CYCLES * input.blocks) input.blocks
      else if state.getReg .x5 = 1 then
        pure { exit := if state.getReg .x10 = 0 then .success else .failure, state := state,
               cycles := 1, compressions := 0 }
      else pure { exit := .failure, state := state, cycles := 1, compressions := 0 }
    | some instruction =>
      match ordinaryStep state instruction with
      | none => pure { exit := .failure, state := state, cycles := 1, compressions := 0 }
      | some next => do
          let result ← execute image steps next
          return result.charge (instructionCycles instruction) 0


end Riscv

def Submission.run (submission : Submission) (program : Program)
    (input : Input submission.sizes program) :
    OracleComp HashSpec (RunResult (Output submission.sizes program)) := do
  let execution ←
    Riscv.execute (submission.image program) CYCLE_LIMIT (initialState submission program input)
  let output := readOutput submission.sizes submission.layout program execution.state
  return ⟨if execution.exit = .success then some output else none,
    execution.cycles, execution.compressions⟩


def Submission.honest (submission : Submission) (secretKey : SecretKey) (message : Message) :
    OracleComp HashSpec HonestResult := do
  let mut charges : Program → Nat := fun _ => 0
  -- 1. keygen
  let keygen ← Submission.run submission .keygen secretKey
  charges := Function.update charges .keygen keygen.compressions
  let some pk := keygen.output
    | return { success := false, compressions := charges }
  -- 2. sign
  let sign ← Submission.run submission .sign (secretKey, message)
  charges := Function.update charges .sign sign.compressions
  let some signature := sign.output
    | return { success := false, compressions := charges }
  -- 3. verify the signature directly
  let verify ← Submission.run submission .verify (message, pk, signature)
  charges := Function.update charges .verify verify.compressions
  return { success := verify.output.isSome, compressions := charges }

/-- All 2^256 messages against the same `H`: a mathematical definition, not something one can
execute. -/
noncomputable def Submission.everyMessageSucceeds (submission : Submission)
    (secretKey : SecretKey) : OracleComp HashSpec Bool := do
  let mut allSucceeded := true
  for message in (Finset.univ : Finset Message).toList do
    let result ← Submission.honest submission secretKey message
    allSucceeded := allSucceeded && result.success
  return allSucceeded


def Submission.signingOracle (submission : Submission) (secretKey : SecretKey) :
    QueryImpl (SigningSpec submission.sizes)
      (WriterT (SigningLog submission.sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun request => do
    let run ← liftM (Submission.run submission .sign (secretKey, request))
    return run.output

def Submission.interact (submission : Submission) (secretKey : SecretKey)
    (adversary : Adversary submission.sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery submission.sizes) × SigningLog submission.sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog submission.sizes) (OracleComp World)) +
    Submission.signingOracle submission secretKey) (adversary pk)).run


def Submission.checkForgery (submission : Submission) (pk : PublicKey)
    (log : SigningLog submission.sizes) : Forgery submission.sizes → OracleComp HashSpec Bool
  | .signature message signature => do
      let verify ← Submission.run submission .verify (message, pk, signature)
      return verify.output.isSome && decide (¬ log.Contains message signature)

/-- The README's security experiment, steps 1 to 4. A win needs at most `LIFETIME` requests and a
fresh, verified forgery, so making more requests loses instead of being cut off; the best win
probability over all adversaries is the same either way. Hash calls are counted in
`securityExperiment`. -/
def Submission.game (submission : Submission) (adversary : Adversary submission.sizes) :
    OracleComp World Bool := do
  -- 1. the secret key
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  -- 2. keygen; a failure is not a win
  let keygen ← liftM (Submission.run submission .keygen secretKey)
  let some pk := keygen.output | return false
  -- 3. the adversary's queries
  let (final, log) ← Submission.interact submission secretKey adversary pk
  -- 4. the final submission
  let some forgery := final | return false
  let forged ← liftM (Submission.checkForgery submission pk log forgery)
  return decide log.WithinLifetime && forged

/-- Whether the adversary won, and the hash calls of the whole experiment: key generation,
signing, the adversary's own queries, and the final check. `H`'s table starts empty. -/
def Submission.securityExperiment (submission : Submission)
    (adversary : Adversary submission.sizes) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (Submission.game submission adversary)).run.run' ∅


open OracleComp.EvalDist

/-- **Completeness.** -/
def Submission.Completeness (submission : Submission) : Prop :=
  ∀ secretKey,
    1 - FAILURE ≤ Pr[= true | withRandomOracle (Submission.everyMessageSucceeds submission secretKey)]

/-- **Compression budgets:** `E[2^(λ_P * N_P / BUDGET_P)] ≤ 2^λ_P`.
Keygen and signing use tail parameter 16. The distribution is
an honest run with a uniform message and random oracle, separately for every secret key. -/
def Submission.CompressionBudgets (submission : Submission) : Prop :=
  ∀ secretKey program (budget : Nat), program.budget = some budget →
    expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                      withRandomOracle (Submission.honest submission secretKey message))
      (fun result => (2 : ENNReal) ^
        ((program.tailParameter : ℝ) * (result.compressions program : ℝ) / budget))
      ≤ (2 : ENNReal) ^ program.tailParameter

/-- **Verification cycles.** Every direct verification input is bounded, including arbitrary
public keys, messages and signatures, accepted or rejected. Counts HASH and ordinary instructions;
failed runs retain their cost. No honest-run or success premise is required. -/
def Submission.VerificationCycles (submission : Submission) (C : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    (evalWithAnswerFn hash (Submission.run submission .verify input)).cycles ≤ C

/-- **Verification compressions.** Every direct verification input obeys the exact compression
allowance per signature byte, for every oracle, including rejected and failed runs.
This is a universal bound, independent of the cycle ceiling and honest-run moment budgets. -/
def Submission.VerificationCompressionLimit (submission : Submission) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR *
        (evalWithAnswerFn hash (Submission.run submission .verify input)).compressions ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature

/-- **Security.** No bound on the adversary's computation or private randomness; only hash calls
count. -/
def Submission.Security (submission : Submission) : Prop :=
  ∀ (adversary : Adversary submission.sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | Submission.securityExperiment submission adversary]
      ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS

/-- **Termination.** Inputs include arbitrary messages, keys, and signatures. A run cut off at
`CYCLE_LIMIT` instructions has spent at least that many cycles, so it never satisfies this. -/
def Submission.Termination (submission : Submission) : Prop :=
  ∀ (hash : Hash) (program : Program) (input : Input submission.sizes program),
    (evalWithAnswerFn hash (Submission.run submission program input)).cycles < CYCLE_LIMIT

/-- Ranking uses signature size then total program bytes; `C` bounds total verification cycles.
Verification also has a universal compression ceiling. Keygen and signing have probabilistic
compression budgets; termination bounds all inputs. -/
structure Certificate (submission : Submission) (C : Nat) : Prop where
  admission : Submission.Admission submission
  completeness : Submission.Completeness submission
  compressionBudgets : Submission.CompressionBudgets submission
  verificationCycles : Submission.VerificationCycles submission C
  verificationCycleLimit :
    C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE
  security : Submission.Security submission
  termination : Submission.Termination submission


end LegacyGolf
