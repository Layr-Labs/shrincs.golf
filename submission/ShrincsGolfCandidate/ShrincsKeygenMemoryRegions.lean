import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames

/-! Key-generation helpers preserve the seed and previously stored WOTS endpoints. -/
namespace ShrincsGolfCandidate.ShrincsKeygenMemoryRegions
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def writesOutside (region : Nat → Prop) [DecidablePred region] (r : Result) : Bool :=
  r.st.mem.all fun p => match p.1.base with
    | none => decide (¬ region p.1.off.toNat)
    | some _ => false

theorem preserves (region : Nat → Prop) [DecidablePred region] (r : Result)
    (h : writesOutside region r = true) (s : MachineState) (addr : Word) (ha : region addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hb := (List.all_eq_true.mp h) p hp
  cases hbase : p.1.base with
  | none =>
    simp only [hbase, decide_eq_true_eq] at hb
    have he := congrArg BitVec.toNat heq
    simp only [Addr.eval, hbase] at he
    exact hb (he.symm ▸ ha)
  | some b => simp only [hbase, Bool.false_eq_true] at hb

def Protected (addr : Nat) : Prop :=
  addr < 1024 ∨ (16770040 ≤ addr ∧ addr < 16770600)
instance : DecidablePred Protected := fun a => inferInstanceAs (Decidable (a < 1024 ∨ (16770040 ≤ a ∧ a < 16770600)))

private theorem secret_frame_safe : writesOutside Protected ShrincsKeygenLeafHash.frame.res = true := by shrincs_eval
private theorem secret_return_safe : writesOutside Protected ShrincsKeygenLeafHash.returnNode.res = true := by shrincs_eval
private theorem secret_call_safe : writesOutside Protected ShrincsKeygenChainExecution.callSecret.res = true := by shrincs_eval
private theorem chain_setup_safe : writesOutside Protected ShrincsKeygenFirstChain.setup.res = true := by shrincs_eval
private theorem chain_frame_safe : writesOutside Protected ShrincsKeygenChainHelper.frame.res = true := by shrincs_eval
private theorem chain_return_safe : writesOutside Protected ShrincsKeygenChainHelper.returnNode.res = true := by shrincs_eval
private theorem chain_call_safe : writesOutside Protected ShrincsKeygenChainStep.callHash.res = true := by shrincs_eval
private theorem compress_frame_safe : writesOutside Protected ShrincsKeygenCompressHelper.frame.res = true := by shrincs_eval
private theorem compress_return_safe : writesOutside Protected ShrincsKeygenCompressHelper.returnNode.res = true := by shrincs_eval
private theorem compress_call_safe : writesOutside Protected ShrincsKeygenLeafExecution.callCompress.res = true := by shrincs_eval
private theorem setup_safe : writesOutside Protected ShrincsKeygenLeafExecution.setup.res = true := by shrincs_eval

theorem secret_frame (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafHash.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_frame_safe s addr h
theorem secret_return (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafHash.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_return_safe s addr h
theorem secret_call (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainExecution.callSecret.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ secret_call_safe s addr h
theorem chain_setup (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenFirstChain.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_setup_safe s addr h
theorem chain_frame (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainHelper.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_frame_safe s addr h
theorem chain_return (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainHelper.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_return_safe s addr h
theorem chain_call (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ chain_call_safe s addr h
theorem compress_frame (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenCompressHelper.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_frame_safe s addr h
theorem compress_return (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenCompressHelper.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_return_safe s addr h
theorem compress_call (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ compress_call_safe s addr h
theorem setup (s : MachineState) (addr : Word) (h : Protected addr.toNat) :
    (ShrincsKeygenLeafExecution.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves _ _ setup_safe s addr h

theorem chain_advance (s : MachineState) (i : Fin 15) (addr : Word) (h : Protected addr.toNat) :
    ((ShrincsKeygenChainStep.advance i).toState s).getMem addr = s.getMem addr := by
  apply preserves Protected _ _ s addr h
  fin_cases i <;> shrincs_eval

theorem endpoint_input (s : MachineState) (i : Fin 35) (addr : Word) (h : addr.toNat < 1024) :
    ((ShrincsKeygenEndpoint.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr h
  fin_cases i <;> shrincs_eval

theorem endpoint_prefix (s : MachineState) (i : Fin 35) (addr : Word)
    (h : addr.toNat < 16770040+16*i.val) :
    ((ShrincsKeygenEndpoint.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 16770040+16*i.val) _ _ s addr h
  fin_cases i <;> shrincs_eval

end ShrincsGolfCandidate.ShrincsKeygenMemoryRegions
#print axioms ShrincsGolfCandidate.ShrincsKeygenMemoryRegions.chain_advance
#print axioms ShrincsGolfCandidate.ShrincsKeygenMemoryRegions.endpoint_prefix
