import ShrincsGolfCandidate.ShrincsKeygenLeafExecution

/-! Memory above the leaf's working buffers is preserved by its symbolic blocks. -/
namespace ShrincsGolfCandidate.ShrincsKeygenMemoryFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def writesBelow (bound : Nat) (r : Result) : Bool :=
  r.st.mem.all fun p => match p.1.base with
    | none => decide (p.1.off.toNat < bound)
    | some _ => false

theorem preserves (bound : Nat) (r : Result) (h : writesBelow bound r = true)
    (s : MachineState) (addr : Word) (ha : bound ≤ addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hb := (List.all_eq_true.mp h) p hp
  cases hbase : p.1.base with
  | none =>
    simp only [hbase, decide_eq_true_eq] at hb
    have he := congrArg BitVec.toNat heq
    simp only [Addr.eval, hbase] at he
    omega
  | some b => simp only [hbase, Bool.false_eq_true] at hb

private theorem secret_frame_bound : writesBelow 16770648 ShrincsKeygenLeafHash.frame.res = true := by shrincs_eval
private theorem secret_return_bound : writesBelow 16770648 ShrincsKeygenLeafHash.returnNode.res = true := by shrincs_eval
private theorem secret_call_bound : writesBelow 16770648 ShrincsKeygenChainExecution.callSecret.res = true := by shrincs_eval
private theorem chain_setup_bound : writesBelow 16770648 ShrincsKeygenFirstChain.setup.res = true := by shrincs_eval
private theorem chain_frame_bound : writesBelow 16770648 ShrincsKeygenChainHelper.frame.res = true := by shrincs_eval
private theorem chain_return_bound : writesBelow 16770648 ShrincsKeygenChainHelper.returnNode.res = true := by shrincs_eval
private theorem chain_call_bound : writesBelow 16770648 ShrincsKeygenChainStep.callHash.res = true := by shrincs_eval
private theorem compress_frame_bound : writesBelow 16770648 ShrincsKeygenCompressHelper.frame.res = true := by shrincs_eval
private theorem compress_return_bound : writesBelow 16770648 ShrincsKeygenCompressHelper.returnNode.res = true := by shrincs_eval
private theorem compress_call_bound : writesBelow 16770648 ShrincsKeygenLeafExecution.callCompress.res = true := by shrincs_eval

theorem secret_frame (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafHash.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_frame_bound s addr h
theorem secret_return (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafHash.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_return_bound s addr h
theorem secret_call (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_call_bound s addr h
theorem chain_setup (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenFirstChain.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_setup_bound s addr h
theorem chain_frame (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainHelper.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_frame_bound s addr h
theorem chain_return (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainHelper.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_return_bound s addr h
theorem chain_call (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_call_bound s addr h
theorem compress_frame (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenCompressHelper.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_frame_bound s addr h
theorem compress_return (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenCompressHelper.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_return_bound s addr h
theorem compress_call (s : MachineState) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_call_bound s addr h

theorem chain_advance (s : MachineState) (i : Fin 15) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    ((ShrincsKeygenChainStep.advance i).toState s).getMem addr = s.getMem addr := by
  apply preserves 16770648 _ _ s addr h
  fin_cases i <;> shrincs_eval

theorem endpoint (s : MachineState) (i : Fin 35) (addr : Word) (h : 16770648 ≤ addr.toNat) :
    ((ShrincsKeygenEndpoint.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves 16770648 _ _ s addr h
  fin_cases i <;> shrincs_eval

theorem setup (s : MachineState) (addr : Word) (h : 16770720 ≤ addr.toNat) :
    (ShrincsKeygenLeafExecution.setup.res.toState s).getMem addr = s.getMem addr := by
  apply preserves 16770720 _ _ s addr h
  shrincs_eval

end ShrincsGolfCandidate.ShrincsKeygenMemoryFrames
#print axioms ShrincsGolfCandidate.ShrincsKeygenMemoryFrames.endpoint
