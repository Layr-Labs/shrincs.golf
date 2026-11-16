import ShrincsGolfCandidate.ShrincsRawProgramBounds
import ShrincsGolfCandidate.ShrincsRawOracleCorrectness
import ShrincsGolfCandidate.ShrincsPublicQueries

/-!
# Functional programs at the current contract boundary

The program selector and input/output types come from `ShrincsGolf`. Verification
consumes the signature and returns `some ()` on acceptance or `none` on rejection.
The public seed is a fixed protocol parameter, not per-run input or a cache.

This adapter has no machine images or cycle counter. It is the functional target
for RISC-V refinement, not a `ShrincsGolf.Submission` or competition certificate.
-/

namespace ShrincsGolfCandidate.ShrincsContract

open OracleComp ShrincsRawOracle

def sizes : ShrincsGolf.Sizes := ⟨5776⟩

def program (publicSeed : ShrincsSha2.Node) :
    (p : ShrincsGolf.Program) → ShrincsGolf.Input sizes p →
      RawProgram (Option (ShrincsGolf.Output sizes p))
  | .keygen, secret => do
      return some (← keygen publicSeed secret)
  | .sign, (secret, message) => do
      return some (← sign publicSeed secret message)
  | .verify, (message, root, signature) => do
      let accepted ← verify publicSeed message root signature
      return if accepted then some () else none

/-- Uniform functional block ceilings, not total machine-cycle budgets. -/
def blockLimit : ShrincsGolf.Program → Nat
  | .keygen => 292351
  | .sign => 2086954
  | .verify => 3041

theorem program_blocks (publicSeed : ShrincsSha2.Node) (p : ShrincsGolf.Program)
    (input : ShrincsGolf.Input sizes p) :
    BlockBound (program publicSeed p input) (blockLimit p) := by
  cases p with
  | keygen =>
      exact Weighted.bind (m := 0) (keygen_blocks publicSeed input)
        (fun _ => show BlockBound (pure _) 0 from trivial)
  | sign =>
      rcases input with ⟨secret, message⟩
      exact Weighted.bind (m := 0) (sign_blocks publicSeed secret message)
        (fun _ => show BlockBound (pure _) 0 from trivial)
  | verify =>
      rcases input with ⟨message, root, signature⟩
      exact Weighted.bind (m := 0) (verify_blocks publicSeed message root signature)
        (fun _ => show BlockBound (pure _) 0 from trivial)

theorem keygen_output (hash : ShrincsGolf.Hash) (publicSeed : ShrincsSha2.Node)
    (secret : ShrincsGolf.SecretKey) :
    (simulateQ hash (program publicSeed .keygen secret)).run =
      some (simulateQ hash (keygen publicSeed secret)).run := by
  change (simulateQ hash (keygen publicSeed secret >>= fun root => pure (some root))).run = _
  rw [simulateQ_bind, Id.run_bind, simulateQ_pure, Id.run_pure]

theorem sign_output (hash : ShrincsGolf.Hash) (publicSeed : ShrincsSha2.Node)
    (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    (simulateQ hash (program publicSeed .sign (secret, message))).run =
      some (simulateQ hash (sign publicSeed secret message)).run := by
  change (simulateQ hash (sign publicSeed secret message >>= fun sig => pure (some sig))).run = _
  rw [simulateQ_bind, Id.run_bind, simulateQ_pure, Id.run_pure]

theorem verify_output (hash : ShrincsGolf.Hash) (publicSeed : ShrincsSha2.Node)
    (message : ShrincsGolf.Message) (root : ShrincsGolf.PublicKey) (signature : ShrincsCompact.Signature) :
    (simulateQ hash (program publicSeed .verify (message, root, signature))).run =
      if (simulateQ hash (verify publicSeed message root signature)).run then some () else none := by
  change (simulateQ hash (verify publicSeed message root signature >>= fun accepted =>
    pure (if accepted then some () else none))).run = _
  rw [simulateQ_bind, Id.run_bind, simulateQ_pure, Id.run_pure]

/-- Direct verification accepts the root and signature generated with the same
hash, key, message and shared seed. `keygen_output` and `sign_output` identify
these values with the successful outputs of the contract-indexed programs. -/
theorem honest_correct (hash : ShrincsGolf.Hash) (publicSeed : ShrincsSha2.Node)
    (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    (simulateQ hash (program publicSeed .verify (message,
      (simulateQ hash (keygen publicSeed secret)).run,
      (simulateQ hash (sign publicSeed secret message)).run))).run = some () := by
  rw [verify_output]
  have correct := ShrincsRawOracle.honest_correct hash publicSeed secret message
  change (simulateQ hash (do
    let root ← keygen publicSeed secret
    let signature ← sign publicSeed secret message
    verify publicSeed message root signature)).run = true at correct
  simp only [simulateQ_bind, Id.run_bind] at correct
  rw [correct]
  rfl

end ShrincsGolfCandidate.ShrincsContract

#print axioms ShrincsGolfCandidate.ShrincsContract.program_blocks
#print axioms ShrincsGolfCandidate.ShrincsContract.honest_correct
