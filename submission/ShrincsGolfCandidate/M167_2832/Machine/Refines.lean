import ShrincsGolfCandidate.M167_2832.SecFinish
import ShrincsGolfCandidate.M167_2832.PairDPSummary
import ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
import ShrincsGolfCandidate.M167_2832.Machine.SignProof
import ShrincsGolfCandidate.M167_2832.Machine.VerifyProof

/-!
# `M167_2832` Machine-to-Ideal Refinement Bridge & Full Certificate (`Machine/Refines.lean`)

Connects `KeygenProof`, `SignProof`, and `VerifyProof` to `SecFinish.m167_certificate_of_machine`
to produce the unconditional `ShrincsGolf.Certificate Images.submission 564800`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Refines

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines compBlocks_map)
open ShrincsGolfCandidate.M167_2832.SecTransfer (calls calls_map CallsDom)
open ShrincsGolfCandidate.M167_2832.SecFinish (m167_certificate_of_machine)
open ShrincsGolfCandidate.M167_2832.Machine.Base (hashCalls hashCalls_bind hashCalls_pure)
open ShrincsGolfCandidate.M167_2832.Machine.Images
  (m167Layout m167Images keygenImage signImage verifyImage submission admission)
open ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
  (keygen_execSim keygen_output keygen_compressions keygen_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.SignProof
  (sign_execSim sign_output sign_compBlocks sign_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
  (verify_output verify_compressions_eq verify_cycles verify_hashCalls)

private theorem hashCalls_eq_calls {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    hashCalls h oa = calls h oa := rfl

private theorem hashCalls_run_eq (prog : Program) (inp : Input submission.sizes prog) (h : Hash) :
    hashCalls h (submission.run prog inp) =
      hashCalls h (Riscv.execute (submission.image prog) CYCLE_LIMIT (initialState submission prog inp)) := by
  unfold Submission.run
  rw [hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

theorem output_refines : OutputRefines m167Layout m167Images := by
  intro h p input
  cases p with
  | keygen =>
    change (evalWithAnswerFn h (submission.run .keygen input)).output =
      evalWithAnswerFn h (some <$> keygenIdeal input)
    rw [keygen_output h input, evalWithAnswerFn_map]
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_output h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact verify_output h msg pk raw

theorem comp_refines : CompRefines m167Layout m167Images := by
  intro h p input
  cases p with
  | keygen =>
    let sk : SecretKey := input
    change (evalWithAnswerFn h (submission.run .keygen sk)).compressions =
      compBlocks h (some <$> keygenIdeal sk)
    rw [keygen_compressions h sk, compBlocks_map, compBlocks_keygenIdeal]
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_compBlocks h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions =
      compBlocks h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw)
    rw [verify_compressions_eq h msg pk raw, compBlocks_map]

theorem calls_dom : CallsDom m167Layout m167Images := by
  intro h p input
  cases p with
  | keygen =>
    let sk : SecretKey := input
    change calls h (some <$> keygenIdeal sk) ≤ calls h (submission.run .keygen sk)
    rw [calls_map, ← hashCalls_eq_calls, ← hashCalls_eq_calls, hashCalls_run_eq .keygen sk h]
    exact le_of_eq ((keygen_execSim sk).hashCalls_eq h).symm
  | sign =>
    rcases input with ⟨sk, msg⟩
    change calls h (signIdeal sk msg) ≤ calls h (submission.run .sign (sk, msg))
    rw [← hashCalls_eq_calls, ← hashCalls_eq_calls, hashCalls_run_eq .sign (sk, msg) h]
    exact le_of_eq ((sign_execSim sk msg).hashCalls_eq h).symm
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change calls h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw) ≤
      calls h (submission.run .verify (msg, pk, raw))
    rw [calls_map, ← hashCalls_eq_calls, ← hashCalls_eq_calls, verify_hashCalls h msg pk raw]

theorem verification_cycles : submission.VerificationCycles 564800 := by
  intro h input
  rcases input with ⟨msg, pk, raw⟩
  exact verify_cycles h msg pk raw

theorem termination : submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_cycles h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact sign_cycles h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact Nat.lt_of_le_of_lt (verify_cycles h msg pk raw) (by unfold CYCLE_LIMIT; decide)

/-- Full competition certificate for `M167_2832` (`S = 2,824 B`, `A = 22,224 B`, `C = 564,800`). -/
theorem certificate : ShrincsGolf.Certificate submission 564800 :=
  m167_certificate_of_machine
    (layout := m167Layout) (image := m167Images) (C := 564800)
    PairDPSummary.pairLoHyp_m167
    admission output_refines comp_refines calls_dom verification_cycles le_rfl termination

end ShrincsGolfCandidate.M167_2832.Machine.Refines
