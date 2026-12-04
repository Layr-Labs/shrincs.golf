import ShrincsGolfCandidate.Bgs4.Machine.CompactSignRun
namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls calls_bind calls_pure)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem sign_execSim_of_pack (packCtr : CompactContracts.Pack) (input : Input shortSubmission.sizes .sign) :
    ExecSim
      (fun e idealOut blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        (if e.exit = .success then some (readOutput shortSubmission.sizes bgs4Layout .sign e.state) else none) =
          idealOut)
      (Riscv.execute signImage CYCLE_LIMIT (initialState shortSubmission .sign input))
      (Option.map CompactWire.pack <$> signIdeal input) := by
  rcases input with ⟨sk, msg⟩
  refine SimRun.halt (SimRun.map (Option.map CompactWire.pack) (sign_simRun_of_specs packCtr realSignOwnerSpec.toSignSubSpecs sk msg))
    (by unfold SIGN_MAX_STEPS CYCLE_LIMIT; decide) ?_
  rintro t _ c ⟨a, ⟨hfe, hx5, _, hcy, hmatch⟩, rfl⟩ _
  refine ⟨hfe, hx5, ?_, rfl, ?_⟩
  · dsimp only
    have hlim : SIGN_MAX_CYCLES + 1 < CYCLE_LIMIT := by unfold SIGN_MAX_CYCLES CYCLE_LIMIT; decide
    omega
  · cases a with
    | none =>
      dsimp only at hmatch ⊢
      rw [hmatch];rfl
    | some sig =>
      rcases hmatch with ⟨hx10, hrb⟩
      dsimp only
      rw [hx10];exact congrArg some hrb

theorem sign_output_of_pack (packCtr : CompactContracts.Pack) (h : Hash) (input : Input shortSubmission.sizes .sign) :
    (evalWithAnswerFn h (shortSubmission.run .sign input)).output =
      evalWithAnswerFn h (Option.map CompactWire.pack <$> signIdeal input) := by
  have hev := (sign_execSim_of_pack packCtr input).eval h
  obtain ⟨_, _, hout⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hout

theorem sign_compressions_of_pack (packCtr : CompactContracts.Pack) (h : Hash) (input : Input shortSubmission.sizes .sign) :
    (evalWithAnswerFn h (shortSubmission.run .sign input)).compressions =
      compBlocks h (Option.map CompactWire.pack <$> signIdeal input) := by
  have hev := (sign_execSim_of_pack packCtr input).eval h
  obtain ⟨_, hcomp, _⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hcomp

private theorem calls_eq_hashCalls_sign {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = 1 + hashCalls h (k (h q))
    rw [ih (h q)]

theorem sign_calls_of_pack (packCtr : CompactContracts.Pack) (h : Hash) (input : Input shortSubmission.sizes .sign) :
    calls h (Option.map CompactWire.pack <$> signIdeal input) ≤ calls h (shortSubmission.run .sign input) := by
  have heq := (sign_execSim_of_pack packCtr input).hashCalls_eq h
  have hcalls_run : calls h (shortSubmission.run .sign input) =
      hashCalls h (Riscv.execute signImage CYCLE_LIMIT (initialState shortSubmission .sign input)) := by
    unfold Submission.run
    rw [calls_bind, calls_pure, Nat.add_zero]
    exact calls_eq_hashCalls_sign h (Riscv.execute signImage CYCLE_LIMIT (initialState shortSubmission .sign input))
  rw [hcalls_run, heq]
  exact le_of_eq (calls_eq_hashCalls_sign h (Option.map CompactWire.pack <$> signIdeal input))

theorem sign_termination_of_pack (packCtr : CompactContracts.Pack) (h : Hash) (input : Input shortSubmission.sizes .sign) :
    (evalWithAnswerFn h (shortSubmission.run .sign input)).cycles < CYCLE_LIMIT := by
  have hev := (sign_execSim_of_pack packCtr input).eval h
  obtain ⟨hcyc, _, _⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hcyc

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
