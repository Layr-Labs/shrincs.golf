import ShrincsGolfCandidate.V3.VerifyRefinement

namespace ShrincsGolfCandidate.V3.Compact2941.LongCost
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Spec VerifyRun

open private verifyOn_bound from ShrincsGolfCandidate.V3.VerifyRun

theorem call_blocks {im : Image} {answer : Tape} {i s k c b q u}
    (path : Trace im answer i s k c b q u) : q≤b := by
  induction path with
  | empty => rfl
  | ordinary _ _ ih => exact ih
  | @hash i s t k c b q hf hs hv hb tail ih =>
    change q+1 ≤ (hashInput s).1+1+b
    omega

theorem verify_calls_upper (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2944) :
    hashCalls h (LongImages.submission.run .verify (msg,pk,sig)) ≤ 2343 := by
  let out := verifyOn (fun _ => h) msg pk (decodeSig sig)
  obtain ⟨k,c,t,hk,_,path,done⟩ := verify_trace (fun _ => h) msg pk sig
  have cap := (call_blocks path).trans (verifyOn_bound _ _ _ _)
  let fuel := CYCLE_LIMIT-k-1
  have steps : fuel+1+k=CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT;omega
  have finish := execute_halt fuel done.ecall done.service
  have ev := (path.evaluate (fuel+1)).2
  rw [steps,finish,hashCalls_pure,Nat.add_zero] at ev
  change hashCalls h (execute (LongImages.submission.image .verify) CYCLE_LIMIT
    (initialState LongImages.submission .verify (msg,pk,sig))) = out.calls at ev
  unfold Submission.run
  rw [hashCalls_bind,hashCalls_pure,Nat.add_zero,ev]
  exact cap
end ShrincsGolfCandidate.V3.Compact2941.LongCost
