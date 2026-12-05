import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicInit
import ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyProof
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignProof
import ShrincsGolfCandidate.CompactKeygenBgs4.Refinement

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open Machine.Base Machine.Rv
open _root_.ShrincsGolfCandidate.Bgs4.CarryMachine.PublicImages
open CarryPublicScheme CarryPublicWire Security.FiniteTable
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

private theorem fields (h : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p input))
    (evalWithAnswerFn h (sub.run p input)).output = (if e.exit = .success then some (readOutput sub.sizes sub.layout p e.state) else none) ∧
    (evalWithAnswerFn h (sub.run p input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run p input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact ⟨rfl,rfl,rfl⟩

private theorem run_calls (h : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    calls h (sub.run p input) = hashCalls h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p input)) := by
  unfold Submission.run
  rw [calls_bind]
  simp only [calls_pure,Nat.add_zero]
  rfl

theorem keygen_sim (sk : SecretKey) :
    ExecSim (fun e out blks _ => e.exit = .success ∧ e.cycles < CYCLE_LIMIT ∧ e.compressions = blks ∧
      out = some (readOutput submission.sizes submission.layout .keygen e.state))
      (Riscv.execute (submission.image .keygen) CYCLE_LIMIT (initialState submission .keygen sk))
      (publicProgram .keygen sk) := CompactKeygenBgs4.Refinement.keygen_execSim sk

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output = evalWithAnswerFn h (publicProgram .keygen sk) := by
  obtain ⟨he,_,_,ho⟩ := (keygen_sim sk).eval h
  rw [(fields h submission .keygen sk).1,he,if_pos rfl]
  exact ho.symm

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions = compBlocks h (publicProgram .keygen sk) := by
  rw [(fields h submission .keygen sk).2.1]
  exact ((keygen_sim sk).eval h).2.2.1

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    calls h (publicProgram .keygen sk) ≤ calls h (submission.run .keygen sk) := by
  rw [run_calls h submission .keygen sk]
  exact le_of_eq ((keygen_sim sk).hashCalls_eq h).symm

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  rw [(fields h submission .keygen sk).2.2]
  exact ((keygen_sim sk).eval h).2.1

theorem verify_sim (msg : Message) (pk : PublicKey) (sig : Bytes 2891) :
    ExecSim (fun e out blks _ => (if e.exit = .success then some () else none) = out ∧
      e.compressions = blks ∧ e.cycles ≤ VerifyProof.VERIFY_CYCLES_MAX)
      (Riscv.execute (submission.image .verify) CYCLE_LIMIT (initialState submission .verify (msg,pk,sig)))
      (publicProgram .verify (msg,pk,sig)) := by
  have hs := VerifyProof.verify_simRun_aux msg pk (widen sig) (CarryWire.carry_widen _ _)
    (initialState submission .verify (msg,pk,sig))
    (PublicInit.initialState_verify_pc msg pk sig) (PublicInit.initialState_verify_sp msg pk sig)
    (PublicInit.initialState_verify_sel msg pk sig) (PublicInit.initialState_verify_sigBytes msg pk sig)
    (fun k hk => PublicInit.initialState_verify_pk msg pk sig k hk)
    (fun k hk => PublicInit.initialState_verify_msg msg pk sig k hk)
  apply hs.halt (by decide : 207600+1 ≤ CYCLE_LIMIT)
  intro t out c ⟨⟨hf,h5,ho⟩,hcy⟩ _
  refine ⟨hf,h5,?_,rfl,hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64 <;> simpa [h0] using ho

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output = evalWithAnswerFn h (publicProgram .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [(fields h submission .verify (msg,pk,sig)).1]
  exact ((verify_sim msg pk sig).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions = compBlocks h (publicProgram .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [(fields h submission .verify (msg,pk,sig)).2.1]
  exact ((verify_sim msg pk sig).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (publicProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  rw [run_calls h submission .verify (msg,pk,sig)]
  exact le_of_eq ((verify_sim msg pk sig).hashCalls_eq h).symm

theorem verify_cycles : submission.VerificationCycles 578200 := by
  intro h input
  rcases input with ⟨msg,pk,sig⟩
  rw [(fields h submission .verify (msg,pk,sig)).2.2]
  exact (((verify_sim msg pk sig).eval h).2.2).trans (by decide)

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by decide)

theorem public_sign_eval (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (publicProgram .sign (sk,msg)) =
      (evalWithAnswerFn h (SignProof.signIdeal (sk,msg))).map compact := by
  rw [eval_public_sign]
  change (evalWithAnswerFn h (CarryScheme.signIdeal (sk,msg))).map compact = _
  rw [← Ideal.eval_sign]
  simp only [Option.map_map,Function.comp_def,CarryWire.compact_skeleton]
  rfl

theorem public_sign_comps (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (publicProgram .sign (sk,msg)) = compBlocks h (SignProof.signIdeal (sk,msg)) := by
  rw [compBlocks_public_sign]
  exact (Ideal.compBlocks_sign h sk msg).symm

theorem public_sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    calls h (publicProgram .sign (sk,msg)) = calls h (SignProof.signIdeal (sk,msg)) := by
  change calls h ((Option.map compact) <$> CarryScheme.signIdeal (sk,msg)) = calls h (SignProof.signIdeal (sk,msg))
  rw [calls_map]
  exact (Ideal.hashCalls_sign h sk msg).symm

theorem buffer_compact (s : MachineState) : readBuffer s 80 2891 = compact (readBuffer s 80 S_BYTES) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [CarryWire.compact_bit,if_pos hi,readBuffer_getLsbD s 80 2891 i hi,
    readBuffer_getLsbD s 80 S_BYTES i (by unfold S_BYTES; omega)]

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output = evalWithAnswerFn h (publicProgram .sign input) := by
  rcases input with ⟨sk,msg⟩
  obtain ⟨_,_,_,hn,hs⟩ := SignProof.sign_eval_fuel sk msg _ _ SignProof.finalGen CYCLE_LIMIT SignProof.sign_steps_lt h
  rw [(fields h submission .sign (sk,msg)).1,public_sign_eval]
  change (if (evalWithAnswerFn h (Riscv.execute Images.signImage CYCLE_LIMIT
    (initialState Images.submission .sign (sk,msg)))).exit = .success then some (readBuffer
      (evalWithAnswerFn h (Riscv.execute Images.signImage CYCLE_LIMIT (initialState Images.submission .sign (sk,msg)))).state 80 2891) else none) = _
  cases hout : evalWithAnswerFn h (SignProof.signIdeal (sk,msg)) with
  | none => rw [hn hout,if_neg (by decide)]; rfl
  | some full =>
    obtain ⟨he,hbuf⟩ := hs full hout
    rw [he,if_pos rfl,buffer_compact,hbuf]
    rfl

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions = compBlocks h (publicProgram .sign input) := by
  rcases input with ⟨sk,msg⟩
  rw [(fields h submission .sign (sk,msg)).2.1,public_sign_comps]
  have hh := (SignProof.sign_eval_fuel sk msg _ _ SignProof.finalGen CYCLE_LIMIT SignProof.sign_steps_lt h).1
  exact hh

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    calls h (publicProgram .sign input) ≤ calls h (submission.run .sign input) := by
  rcases input with ⟨sk,msg⟩
  rw [public_sign_calls,run_calls h submission .sign (sk,msg)]
  exact le_of_eq (SignProof.sign_eval_fuel sk msg _ _ SignProof.finalGen CYCLE_LIMIT SignProof.sign_steps_lt h).2.1.symm

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk,msg⟩
  rw [(fields h submission .sign (sk,msg)).2.2]
  exact lt_of_le_of_lt (SignProof.sign_eval_fuel sk msg _ _ SignProof.finalGen CYCLE_LIMIT SignProof.sign_steps_lt h).2.2.1 SignProof.sign_cycles_lt

end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicRefinement
