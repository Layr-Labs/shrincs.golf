import ShrincsGolf

namespace ShrincsGolf.Tests
open OracleComp OracleComp.EvalDist OracleSpec Riscv RiscvZkvm.Rv64

private def zeroHash : Hash := fun _ => 0
private def addi (rd rs : Nat) (immediate : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((immediate % 4096) * 2 ^ 20 + rs * 2 ^ 15 + rd * 2 ^ 7 + 0x13)
private def acceptImage : Image := ⟨[addi 5 0 1, 0x73], []⟩
private def hashImage (bytes : Nat) : Image :=
  ⟨[addi 10 0 0, addi 11 0 bytes, addi 12 0 0, 0x73, addi 5 0 1, addi 10 0 0, 0x73], []⟩

/-- Four disjoint buffers; sign writes the signature that verify reads. -/
private def standardLayout (_sizes : Sizes) : Layout :=
  { message := 0, secretKey := 0x20, publicKey := 0x40, signature := 0x60 }

private def toySizes : Sizes := ⟨1⟩
private def toy : Submission := ⟨toySizes, standardLayout toySizes, fun _ => hashImage 128⟩
private def movedLayout : Layout :=
  { message := 0x40000, secretKey := 0x40020, publicKey := 0x40040, signature := 0x80000 }
private def movedToy : Submission := { toy with layout := movedLayout }
private def runSmall (image : Image) (state : MachineState := initialMachine) : Execution :=
  evalWithAnswerFn zeroHash (execute image 20 state)

-- Kernel-checked boundary cases, independent of the compiled evaluator.
example : Query.blocks ⟨0, 0⟩ = 1 ∧ Query.blocks ⟨1, 0⟩ = 2 := by decide
-- SLH-DSA reference (h, d, k, a, w) = (40, 5, 9, 16, 64),
-- from the SPHINCS-Parameters cost model at fbab964.
example : BUDGET_KEYGEN = 395263 ∧ BUDGET_SIGN = 3744996 := by decide
-- Check the public obligation, including the exponent and its normalization, rather
-- than just the parameter values.
example (submission : Submission) (h : submission.CompressionBudgets)
    (secretKey : SecretKey) (program : Program)
    (hp : program = .keygen ∨ program = .sign) (budget : Nat)
    (hb : program.budget = some budget) :
    expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                      withRandomOracle (submission.honest secretKey message))
      (fun result => (2 : ENNReal) ^
        (16 * (result.compressions program : ℝ) / budget)) ≤ (2 : ENNReal) ^ 16 := by
  have bound := h secretKey program budget hb
  rcases hp with rfl | rfl
  · simpa [Program.tailParameter, COMPRESSION_TAIL_PARAMETER] using bound
  · simpa [Program.tailParameter, COMPRESSION_TAIL_PARAMETER] using bound

-- The absolute limit still constrains every program and input, including failures.
example (submission : Submission) (h : submission.Termination)
    (hash : Hash) (program : Program) (input : Input submission.sizes program) :
    (evalWithAnswerFn hash (submission.run program input)).cycles < 2 ^ 36 :=
  h hash program input

-- The certificate bounds direct verification for arbitrary keys/messages/signatures,
-- without needing a successful keygen, sign, or verify run.
example (submission : Submission) (C : Nat) (certificate : Certificate submission C)
    (hash : Hash) (message : Message) (publicKey : PublicKey)
    (signature : Bytes submission.sizes.signature) :
    (evalWithAnswerFn hash (submission.run .verify (message, publicKey, signature))).cycles
      ≤ submission.sizes.signature * 200 :=
  Nat.le_trans (certificate.verificationCycles hash (message, publicKey, signature))
    certificate.verificationCycleLimit

-- The compression bound has the same universal scope as the cycle bound, with
-- no assumption that the inputs are honest or that verification succeeds.
example (submission : Submission) (C : Nat) (certificate : Certificate submission C)
    (hash : Hash) (message : Message) (publicKey : PublicKey)
    (signature : Bytes submission.sizes.signature) :
    5024 * (evalWithAnswerFn hash
      (submission.run .verify (message, publicKey, signature))).compressions
        ≤ 4121 * submission.sizes.signature := by
  simpa [VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR,
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR] using
      certificate.verificationCompressionLimit hash (message, publicKey, signature)

-- The exact ratio permits 4,121 compressions at 5,024 bytes, and no rounding
-- can admit the next compression.
example (compressions : Nat) :
    (VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * compressions
      ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * 5024) ↔ compressions ≤ 4121 := by
  simp only [VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR,
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR]
  omega
example (submission : Submission) (C : Nat) (size : submission.sizes.signature = 5024)
    (hash : Hash) (input : Input submission.sizes .verify)
    (over : (evalWithAnswerFn hash (submission.run .verify input)).compressions = 4122) :
    ¬ Certificate submission C := by
  intro certificate
  have bound := certificate.verificationCompressionLimit hash input
  norm_num [size, over, VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR,
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR] at bound

-- Zero and one byte both allow zero whole compressions.
example (submission : Submission) (C : Nat) (certificate : Certificate submission C)
    (size : submission.sizes.signature ≤ 1)
    (hash : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (submission.run .verify input)).compressions = 0 := by
  have bound := certificate.verificationCompressionLimit hash input
  simp only [VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR,
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR] at bound
  omega

-- Density is in total cycles per signature byte, with no 64-byte scaling.
example (submission : Submission) (C : Nat) (certificate : Certificate submission C)
    (size : submission.sizes.signature = 1) : C ≤ 200 := by
  have bound := certificate.verificationCycleLimit
  simpa [size, VERIFICATION_CYCLES_PER_BYTE] using bound
example (submission : Submission) (C : Nat) (certificate : Certificate submission C)
    (size : submission.sizes.signature = 0) : C = 0 := by
  have bound := certificate.verificationCycleLimit
  simp [size] at bound
  exact bound
-- Over-budget claims cannot have a certificate, even if preliminary policy accepts them.
example (submission : Submission) (size : submission.sizes.signature = 1) :
    ¬ Certificate submission 201 := by
  intro certificate
  have bound := certificate.verificationCycleLimit
  norm_num [size, VERIFICATION_CYCLES_PER_BYTE] at bound
example (submission : Submission) (size : submission.sizes.signature = 0) :
    ¬ Certificate submission 1 := by
  intro certificate
  have bound := certificate.verificationCycleLimit
  simp [size] at bound
example (submission : Submission) (size : submission.sizes.signature = MAX_SIGNATURE_BYTES) :
    ¬ Certificate submission 3276801 := by
  intro certificate
  have bound := certificate.verificationCycleLimit
  norm_num [size, MAX_SIGNATURE_BYTES, VERIFICATION_CYCLES_PER_BYTE] at bound

-- Even the maximum signature's verification ceiling is below global termination.
example : MAX_SIGNATURE_BYTES * VERIFICATION_CYCLES_PER_BYTE = 3276800 ∧
    MAX_SIGNATURE_BYTES * VERIFICATION_CYCLES_PER_BYTE < CYCLE_LIMIT := by decide
example : accessValid 0 8 = true ∧ accessValid 1 8 = false := by decide
example : rangeValid 0xfffff8 8 = true ∧ rangeValid 0xfffff8 9 = false := by decide
example : rangeValid 0xffffffffffffffff 2 = false := by decide
example : accessValid 0x100000 8 = true ∧ accessValid 0x1000000 8 = false := by decide
example : MEMORY_BYTES = 16777216 ∧ MAX_PROGRAM_BYTES = 1048576 := by decide
example : Sizes.Valid ⟨2 ^ 14⟩ ∧ ¬ Sizes.Valid ⟨2 ^ 14 + 1⟩ ∧ Sizes.Valid ⟨0⟩ := by decide
example : (Finset.univ : Finset Program).card = 3 := by decide
example (image : Image) (sizes : Sizes) (h : image.byteSize = MAX_PROGRAM_BYTES) :
    ¬ image.Valid sizes (standardLayout sizes) := fun valid => by have := valid.1; omega
example : wordResult .div 0x80000000 0xffffffff = 0x80000000 := by decide
example : wordResult .div 7 0 = 0xffffffff ∧ wordResult .rem 7 0 = 7 := by decide
example : wordResult .sll 1 32 = 1 ∧ wordResult .sra 0x80000000 31 = 0xffffffff := by decide
example : (hashImage 128).Valid toySizes movedLayout := by decide
example : ¬ (hashImage 128).Valid toySizes { movedLayout with publicKey := movedLayout.message } := by
  decide
example : ¬ ({ hashImage 128 with data := List.replicate 32 0 } : Image).Valid toySizes
    { standardLayout toySizes with signature := MEMORY_BYTES - 16 } := by decide
example : toy.Admission := by decide

/-- A run cut off after `steps` instructions has spent at least `steps` cycles, so `Termination`
needs only the cycle bound. -/
theorem unfinished_cycles (hash : Hash) (image : Image) :
    ∀ (steps : Nat) (state : MachineState),
      (evalWithAnswerFn hash (execute image steps state)).exit = .unfinished →
        steps ≤ (evalWithAnswerFn hash (execute image steps state)).cycles := by
  intro steps
  induction steps with
  | zero => intro state _; exact Nat.zero_le _
  | succ steps ih =>
    intro state
    simp only [execute]
    split
    · simp
    · split
      · simp only [bind_pure_comp, evalWithAnswerFn_bind, evalWithAnswerFn_map, Execution.charge]
        intro h
        have := ih _ h
        have hb : 1 ≤ (hashInput state).blocks := Nat.le_add_left 1 _
        simp only [ORACLE_QUERY_RISCV_CYCLES] at *
        omega
      · split
        · intro h; split at h <;> simp at h
        · simp
    · split
      · simp
      · simp only [bind_pure_comp, evalWithAnswerFn_map, Execution.charge]
        intro h
        have := ih _ h
        have hc : 1 ≤ instructionCycles ‹Instruction› := by unfold instructionCycles; split <;> omega
        omega

/-- Coins answer zero and every hash answers zero. -/
private def fixedWorld : QueryImpl World Id
  | .inl n => (0 : Fin (n + 1))
  | .inr _ => (0 : BitVec 256)

/-- The fixed world with the experiment's own hash-call charging. -/
private def fixedCounted := fixedWorld.withAddCost hashCost

private def hashQuery (input : Query) : OracleComp (World + SigningSpec toy.sizes) (BitVec 256) :=
  liftM (OracleSpec.query (spec := World + SigningSpec toy.sizes) (.inl (.inr input)))
private def signQuery (request : Message) :
    OracleComp (World + SigningSpec toy.sizes) (Option (Bytes toy.sizes.signature)) :=
  liftM (OracleSpec.query (spec := World + SigningSpec toy.sizes) (.inr request))

/-- Two hash queries, then a signature for message 8. -/
private def repeatHasher : Adversary toy.sizes := fun _ => do
  let _ ← hashQuery ⟨0, 0⟩
  let _ ← hashQuery ⟨0, 0⟩
  return some (.signature 8 0)

/-- One signing request, then the given forgery. -/
private def signer (request : Message) (final : Option (Forgery toy.sizes)) :
    Adversary toy.sizes := fun _ => do
  let _ ← signQuery request
  return final

/-- Gives up without submitting. -/
private def quitter : Adversary toy.sizes := fun _ => return none

-- A message-dependent signer and verifier: signature[0] must equal message[0].
-- These tiny programs exercise the actual output-to-input path, without a proof of security.
private def messageEcho : Submission where
  sizes := toySizes
  layout := standardLayout toySizes
  image
    | .sign => ⟨[0x00004383, 0x06700023, addi 5 0 1, addi 10 0 0, 0x73], []⟩
    | .verify => ⟨[0x00004383, 0x06004403, 0x0083c533, addi 5 0 1, 0x73], []⟩
    | .keygen => acceptImage

private def failedSign : Submission where
  sizes := toySizes
  layout := standardLayout toySizes
  image
    | .sign => ⟨(hashImage 128).code.take 4 ++ [addi 5 0 1, addi 10 0 1, 0x73], []⟩
    | program => messageEcho.image program

/-- Honest signing returns zero, which verifies quickly. A nonzero signature triggers
200 ordinary instructions before either accepting or rejecting, with no HASH calls.
This exercises the gap in a compression-only, honest-run verification bound. -/
private def expensiveVerify (exitCode : Nat) : Submission where
  sizes := toySizes
  layout := standardLayout toySizes
  image
    | .verify => ⟨[0x06004503, 0x00051663, addi 5 0 1, 0x73] ++
        List.replicate 200 (addi 0 0 0) ++
        [addi 10 0 exitCode, addi 5 0 1, 0x73], []⟩
    | _ => acceptImage

/-- Honest signatures do no hashing. A nonzero signature triggers one compression
before acceptance or rejection; both paths remain within the cycle allowance. -/
private def hashingVerify (exitCode : Nat) : Submission where
  sizes := toySizes
  layout := standardLayout toySizes
  image
    | .verify => ⟨[0x06004503, 0x00051663, addi 5 0 1, 0x73] ++
        (hashImage 64).code.take 4 ++
        [addi 10 0 exitCode, addi 5 0 1, 0x73], []⟩
    | _ => acceptImage

/-- Run an adversary against a submission's signing oracle in the fixed world, counting hash calls. -/
private def interact (submission : Submission) (adversary : Adversary submission.sizes) :
    (Option (Forgery submission.sizes) × SigningLog submission.sizes) × Nat :=
  Id.run (simulateQ fixedCounted (submission.interact 0 adversary 0)).run

/-- Judge a forgery in the fixed world, counting hash calls. -/
private def judge (submission : Submission) (log : SigningLog submission.sizes)
    (forgery : Forgery submission.sizes) : Bool × Nat :=
  Id.run (simulateQ fixedCounted
    (liftM (submission.checkForgery 0 log forgery) : OracleComp World Bool)).run

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

-- Interpreter and game regressions, not a certificate for the deliberately insecure toy programs.
#eval do
  let halted := runSmall acceptImage
  check "HALT is charged" (halted.exit == Exit.success && halted.cycles == 2)
  let one := runSmall (hashImage 64)
  let two := runSmall (hashImage 128)
  check "HASH has no extra ECALL charge" (one.cycles == 6 + ORACLE_QUERY_RISCV_CYCLES &&
      two.cycles == 6 + 2 * ORACLE_QUERY_RISCV_CYCLES)
  check "HASH is charged per block" (one.compressions == 1 && two.compressions == 2)
  let honest := evalWithAnswerFn zeroHash (toy.honest 0 0)
  check "three-stage honest pipeline records each program's compressions"
    (honest.success && honest.compressions .keygen == 2 &&
      honest.compressions .sign == 2 && honest.compressions .verify == 2)
  let honest := evalWithAnswerFn zeroHash (messageEcho.honest 0 0xa5)
  check "sign output is passed directly to verify" honest.success
  let invalid := evalWithAnswerFn zeroHash (messageEcho.run .verify (0xa5, 0, 0xa4))
  check "direct verification rejects an altered signature" invalid.output.isNone
  for exitCode in [0, 1] do
    let submission := expensiveVerify exitCode
    let honest := evalWithAnswerFn zeroHash (submission.honest 0 0)
    let fast := evalWithAnswerFn zeroHash (submission.run .verify (0, 0, 0))
    let slow := evalWithAnswerFn zeroHash (submission.run .verify (7, 9, 1))
    check "honest signatures take the fast path"
      (honest.success && honest.compressions .verify == 0 &&
        fast.output.isSome && fast.cycles == 4)
    check "non-hash work on attacker inputs exceeds the one-byte ceiling"
      (slow.compressions == 0 && slow.cycles == 205 &&
        slow.cycles > VERIFICATION_CYCLES_PER_BYTE &&
        slow.output.isSome == (exitCode == 0))
  -- The cycle and compression ceilings are independent: one HASH fits the
  -- one-byte cycle allowance but exceeds its compression allowance.
  let oneBlock : Submission := { toy with image := fun _ => hashImage 64 }
  let twoBlock : Submission := { toy with image := fun _ => hashImage 128 }
  let within := evalWithAnswerFn zeroHash (oneBlock.run .verify (0, 0, 0))
  let beyond := evalWithAnswerFn zeroHash (twoBlock.run .verify (0, 0, 0))
  check "HASH plus instructions fit within the total cycle allowance"
    (within.compressions == 1 && within.cycles == 136 &&
      within.cycles ≤ VERIFICATION_CYCLES_PER_BYTE)
  check "fitting the cycle allowance does not imply fitting the compression allowance"
    (VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * within.compressions >
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * oneBlock.sizes.signature)
  check "HASH work can exceed the total cycle allowance"
    (beyond.compressions == 2 && beyond.cycles == 266 &&
      beyond.cycles > VERIFICATION_CYCLES_PER_BYTE)
  for exitCode in [0, 1] do
    let submission := hashingVerify exitCode
    let honest := evalWithAnswerFn zeroHash (submission.honest 0 0)
    let hostile := evalWithAnswerFn zeroHash (submission.run .verify (7, 9, 1))
    check "honest verification can be cheap while hostile verification exceeds the compression limit"
      (honest.success && honest.compressions .verify == 0 &&
        hostile.compressions == 1 && hostile.cycles == 138 &&
        hostile.cycles ≤ VERIFICATION_CYCLES_PER_BYTE &&
        hostile.output.isSome == (exitCode == 0) &&
        VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * hostile.compressions >
          VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature)
  let faulting : Submission :=
    { toy with image := fun _ => ⟨(hashImage 64).code.take 4 ++ [0x00100073], []⟩ }
  let faulted := evalWithAnswerFn zeroHash (faulting.run .verify (0, 0, 0))
  check "verification faults retain work for the compression limit"
    (faulted.output.isNone && faulted.compressions == 1 &&
      VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * faulted.compressions >
        VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * faulting.sizes.signature)
  let failedHonest := evalWithAnswerFn zeroHash (failedSign.honest 0 7)
  check "failed signing retains cost and prevents verification"
    (!failedHonest.success && failedHonest.compressions .sign == 2 &&
      failedHonest.compressions .verify == 0)
  let failed := runSmall ⟨(hashImage 128).code.take 4 ++
    [addi 5 0 1, addi 10 0 1, 0x73], []⟩
  check "failed runs retain their compression cost"
    (failed.exit == Exit.failure && failed.compressions == 2)
  let partialBlock := runSmall (hashImage 72)
  check "HASH rejects partial blocks" (partialBlock.exit == Exit.failure && partialBlock.compressions == 0)
  check "multiplication and division cost four cycles"
    ((runSmall ⟨[0x020000b3, 0x020040b3, 0x020070bb, 0x000000b3, addi 5 0 1, 0x73], []⟩).cycles == 15)
  let emptyHash := runSmall (hashImage 0)
  check "HASH rejects empty input" (emptyHash.exit == Exit.failure && emptyHash.compressions == 0)
  let looping := runSmall ⟨[0x0000006f], []⟩
  check "cut-off runs report unfinished" (looping.exit == Exit.unfinished && looping.cycles == 20)
  check "malformed ECALL encoding fails" (decodeInstruction 0x000000f3 |>.isNone)
  check "CSR instructions are not exposed" (decodeInstruction 0x00002073 |>.isNone)
  check "EBREAK fails" ((runSmall ⟨[0x00100073], []⟩).exit == Exit.failure)
  check "nonzero exit code fails" ((runSmall ⟨[addi 5 0 1, addi 10 0 2, 0x73], []⟩).exit == Exit.failure)
  check "unknown services fail" ((runSmall ⟨[addi 5 0 7, 0x73], []⟩).exit == Exit.failure)
  check "misaligned PC fails" ((runSmall acceptImage { initialMachine with pc := 0x1002 }).exit == Exit.failure)
  check "x0 stays zero" ((initialMachine.setReg .x0 123).getReg .x0 == 0)
  check "all RV64 word operations decode"
    ([0x007302bb, 0x407302bb, 0x007312bb, 0x007352bb, 0x407352bb,
      0x027302bb, 0x027342bb, 0x027352bb, 0x027362bb, 0x027372bb,
      0x0013129b, 0x0013529b, 0x4013529b].all (fun w => (decodeInstruction w).isSome))
  let state := ((initialMachine.setReg .x10 0).setReg .x11 64).setReg .x12 0
  let state := (state.setByte 0 0xa5).setByte 1 0xff
  check "HASH accepts one aligned block" (hashArgumentsValid state)
  check "HASH reads little-endian bytes" ((hashInput state).blocks == 1 && (hashInput state).2.toNat == 0xffa5)
  let written := writeHash state 0x1234
  check "HASH writes little-endian and preserves registers"
    (written.getByte 0 == 0x34 && written.getByte 1 == 0x12 && written.getReg .x11 == 64 && written.pc == 0x1004)
  check "HASH rejects unaligned input" (!hashArgumentsValid (state.setReg .x10 1))
  check "HASH rejects unaligned output" (!hashArgumentsValid (state.setReg .x12 4))
  check "HASH rejects output crossing memory end" (!hashArgumentsValid (state.setReg .x12 0xfffff8))
  check "HASH rejects lengths that are not whole blocks" (!hashArgumentsValid (state.setReg .x11 72))
  check "HASH accepts a final in-bounds block" (hashArgumentsValid (state.setReg .x10 0xffffc0))
  check "HASH rejects input crossing memory end" (!hashArgumentsValid (state.setReg .x10 0xffffc8))
  let faulty := runSmall ⟨[0x73], []⟩ (state.setReg .x12 0xfffff8)
  check "invalid HASH makes no oracle call" (faulty.exit == Exit.failure && faulty.compressions == 0)
  check "load at address zero is valid" (memoryArgumentsValid initialMachine (.LD .x1 .x0 0))
  check "load alignment is enforced" (!memoryArgumentsValid initialMachine (.LD .x1 .x0 1))
  -- Strong unforgeability excludes exact returned pairs, including on signed messages.
  let log : SigningLog toy.sizes := [⟨7, some 9⟩, ⟨5, none⟩]
  check "a log within the lifetime is valid" (decide log.WithinLifetime)
  check "failed signing adds no returned pair" (!decide (log.Contains 5 0))
  check "signature replays excluded by exact pair"
    (decide (log.Contains 7 9) && !decide (log.Contains 7 10))
  check "direct final verification charged" (judge toy log (.signature 8 0) == (true, 1))
  check "new signature on a signed message can win" (judge toy log (.signature 7 10) == (true, 1))
  check "signature replay loses despite acceptance" (judge toy log (.signature 7 9) == (false, 1))
  check "failed signing does not disqualify a later forgery" (judge toy log (.signature 5 0) == (true, 1))
  check "invalid direct signature loses" (judge messageEcho [] (.signature 7 8) == (false, 0))
  -- The adversary's oracles, counting hash calls and logging message-only requests.
  let ((outcome, played), calls) := interact toy repeatHasher
  check "attacker hash queries are charged and nothing is logged"
    ((outcome matches some (.signature 8 _)) && calls == 2 && played.isEmpty)
  let ((quit, _), quitCalls) := interact toy quitter
  check "giving up submits nothing and costs nothing" (quit.isNone && quitCalls == 0)
  let ((_, signed), signCalls) := interact toy (signer 7 (some (.signature 8 0)))
  let loggedSeven := match signed with | [entry] => entry.1 == 7 && entry.2 == some 0 | _ => false
  check "signing is logged and its work is charged" (signCalls == 1 && loggedSeven)
  let ((_, echoed), _) := interact messageEcho (signer 0xa5 none)
  let echoedByte := match echoed with | [entry] => entry.2 == some (0xa5 : BitVec 8) | _ => false
  check "message-only query reaches sign" echoedByte
  let ((_, denied), deniedCalls) := interact failedSign (signer 7 none)
  let loggedFailure := match denied with | [entry] => entry.2.isNone | _ => false
  check "failed signing is logged as a failure and retains its cost" (deniedCalls == 1 && loggedFailure)
  let (won, gameCalls) : Bool × Nat := Id.run (simulateQ fixedCounted
    (toy.game (signer 7 (some (.signature 8 0))))).run
  check "game counts keygen, signing, and direct verification" (won && gameCalls == 3)
  -- Loading and outputs.
  let state := initialState toy .verify (0x34, 0x56, 0x78)
  check "fixed input buffers" (state.getByte 0 == 0x34 && state.getByte 0x40 == 0x56 &&
    state.getByte 0x60 == 0x78)
  check "undeclared secretKey is zero" (state.getByte 0x20 == 0)
  check "initial registers" (state.pc == 0x1000 && state.getReg .x2 == 0x1000000 && state.getReg .x10 == 0)
  let state := initialState toy .sign (0x12, 0x34)
  check "sign inputs exclude the public key" (state.getByte 0x20 == 0x12 &&
    state.getByte 0x60 == 0 && state.getByte 0 == 0x34 && state.getByte 0x40 == 0)
  let state := initialState movedToy .verify (0x34, 0x56, 0x78)
  check "custom input offsets" (state.getByte movedLayout.message == 0x34 &&
    state.getByte movedLayout.publicKey == 0x56 && state.getByte movedLayout.signature == 0x78)
  check "former input offsets stay zero" (state.getByte 0x40 == 0 &&
    state.getByte 0x60 == 0)
  let outputState := initialMachine.writeBytesAsWords (BitVec.ofNat 64 movedLayout.signature) [0x5a]
  let output : BitVec 8 := readOutput movedToy.sizes movedToy.layout .sign outputState
  check "custom output offset" (output == 0x5a)
  IO.println "RISC-V and security regressions passed."

/-- info: 'ShrincsGolf.Certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ShrincsGolf.Certificate

end ShrincsGolf.Tests
