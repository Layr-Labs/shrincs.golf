import ShrincsGolfCandidate.RiscvKeygenProof
import ShrincsGolfCandidate.RiscvVerifyProof
import ShrincsGolfCandidate.RiscvSignProof
import ShrincsGolfCandidate.Budgets
import ShrincsGolfCandidate.SecurityProof

/-!
# End-to-End Refinement and `ShrincsGolf.Certificate` Assembly

Combines the three RV64IM refinement theorems (`keygen_refines`, `sign_refines`, `verify_refines`)
with the specification-level proofs (`Completeness`, `Budgets`, `SecurityProof`) and admission
checks (`RiscvPrograms.admission`) to produce `ShrincsGolf.Certificate submission VERIFY_CYCLE_BOUND`.
-/

namespace ShrincsGolfCandidate.RiscvRefinement

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Spec ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.Completeness ShrincsGolfCandidate.Budgets ShrincsGolfCandidate.SecurityPreplant
  ShrincsGolfCandidate.SecurityProof ShrincsGolfCandidate.RiscvPrograms
  ShrincsGolfCandidate.RiscvKeygenProof ShrincsGolfCandidate.RiscvVerifyProof
  ShrincsGolfCandidate.RiscvSignProof

private theorem evalBlocks_map {α β : Type} (hash : Hash) (f : α → β) (oa : OracleComp HashSpec α) :
    evalBlocks hash (f <$> oa) = evalBlocks hash oa := by
  rw [map_eq_bind_pure_comp, evalBlocks_bind]
  simp only [Function.comp_def, evalBlocks_pure, Nat.add_zero]

theorem specRefines : SpecRefines candidateLayout submission.image := by
  intro p input
  cases p with
  | keygen => exact (keygen_refines input).1
  | sign => rcases input with ⟨sk, msg⟩; exact (sign_refines sk msg).1
  | verify => rcases input with ⟨msg, pk, sigBytes⟩; exact (verify_refines msg pk sigBytes).1

theorem compressionRefines : CompressionRefines candidateLayout submission.image := by
  intro hash p input
  cases p with
  | keygen =>
    change (evalWithAnswerFn hash (submission.run .keygen input)).compressions ≤
      evalBlocks hash (some <$> keygenSpec input)
    rw [evalBlocks_map, (keygen_refines input).2.1 hash]
  | sign =>
    rcases input with ⟨sk, msg⟩
    change (evalWithAnswerFn hash (submission.run .sign (sk, msg))).compressions ≤
      evalBlocks hash (Option.map encodeSig <$> signSpec sk msg)
    rw [evalBlocks_map, (sign_refines sk msg).2.1 hash]
  | verify =>
    rcases input with ⟨msg, pk, sigBytes⟩
    change (evalWithAnswerFn hash (submission.run .verify (msg, pk, sigBytes))).compressions ≤
      evalBlocks hash ((fun ok => if ok then some () else none) <$> verifySpec msg pk (decodeSig sigBytes))
    rw [evalBlocks_map, (verify_refines msg pk sigBytes).2.1 hash]

theorem verificationCycles : submission.VerificationCycles VERIFY_CYCLE_BOUND := by
  intro hash input
  rcases input with ⟨msg, pk, sigBytes⟩
  exact (verify_refines msg pk sigBytes).2.2 hash

theorem termination : submission.Termination := by
  intro hash p input
  cases p with
  | keygen => exact (keygen_refines input).2.2 hash
  | sign => rcases input with ⟨sk, msg⟩; exact (sign_refines sk msg).2.2 hash
  | verify =>
    rcases input with ⟨msg, pk, sigBytes⟩
    have hlt : VERIFY_CYCLE_BOUND < CYCLE_LIMIT := by
      have h1 := verify_cycle_bound_le
      dsimp [SIG_BYTES, VERIFICATION_CYCLES_PER_BYTE, CYCLE_LIMIT] at h1 ⊢
      omega
    exact lt_of_le_of_lt ((verify_refines msg pk sigBytes).2.2 hash) hlt

theorem certificate : ShrincsGolf.Certificate submission VERIFY_CYCLE_BOUND where
  admission := RiscvPrograms.admission
  completeness := Completeness.completeness (specRefines_outputRefines specRefines)
  compressionBudgets := Budgets.compressionBudgets compressionRefines
  verificationCycles := verificationCycles
  verificationCycleLimit := verify_cycle_bound_le
  verificationCompressionLimit := Budgets.verificationCompressionLimit compressionRefines
  security := SecurityProof.security candidateLayout submission.image specRefines
  termination := termination

end ShrincsGolfCandidate.RiscvRefinement
