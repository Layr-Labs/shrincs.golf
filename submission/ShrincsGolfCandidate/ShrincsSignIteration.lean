import ShrincsGolfCandidate.ShrincsSignEndpoint

/-! One complete outer chain iteration of a signing XMSS leaf. -/
namespace ShrincsGolfCandidate.ShrincsSignIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

structure Invariant (depth : Fin 10) (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignChainHelper.stack depth)
  counter : s.getReg .x19 = BitVec.ofNat 64 i
  chainLimit : s.getReg .x21 = 15
  endpoints : s.getReg .x22 = BitVec.ofNat 64 (ShrincsSignChainHelper.stack depth+32)
  total : s.getReg .x23 = 35

def result (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignEndpoint.result (ShrincsSignChainExecution.result hash depth s)

theorem chain_counter (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignChainExecution.result hash depth s).getReg .x19 = s.getReg .x19 := by
  simpa only [ShrincsSignChainPreserved.reg] using
    ShrincsSignChainExecution.result_preserved hash depth s ⟨3,by decide⟩

theorem chain_endpoints (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignChainExecution.result hash depth s).getReg .x22 = s.getReg .x22 := by
  simpa only [ShrincsSignChainPreserved.reg] using
    ShrincsSignChainExecution.result_preserved hash depth s ⟨6,by decide⟩

theorem chain_total (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (ShrincsSignChainExecution.result hash depth s).getReg .x23 = s.getReg .x23 := by
  simpa only [ShrincsSignChainPreserved.reg] using
    ShrincsSignChainExecution.result_preserved hash depth s ⟨7,by decide⟩

theorem execute_iteration (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hs : Invariant depth i.val s) (hp : s.pc = 8940) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12945) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge 17729 16 := by
  have he := (ShrincsSignEndpoint.endpoint_steps (ShrincsSignChainExecution.result hash depth s) depth i
    (ShrincsSignChainExecution.exit_pc hash depth s hs.chainLimit)
    ((chain_counter hash depth s).trans hs.counter)
    ((chain_endpoints hash depth s).trans hs.endpoints)).execute fuel
  rw [show fuel+12945 = (fuel+34)+12911 by omega,
    ShrincsSignChainExecution.execute_chain hash depth s hp hs.stack hs.chainLimit, he,
    evalWithAnswerFn_map, charge_charge]
  rfl

theorem preserved (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 8) (hr : r.val ≠ 3) :
    (result hash depth s).getReg (ShrincsSignChainPreserved.reg r) =
      s.getReg (ShrincsSignChainPreserved.reg r) :=
  (ShrincsSignEndpoint.preserved _ r hr).trans (ShrincsSignChainExecution.result_preserved hash depth s r)

theorem next_invariant (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hs : Invariant depth i.val s) : Invariant depth (i.val+1) (result hash depth s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (ShrincsSignEndpoint.next_stack _).trans (ShrincsSignChainExecution.result_stack hash depth s hs.chainLimit)
  · exact ShrincsSignEndpoint.next_counter _ i ((chain_counter hash depth s).trans hs.counter)
  · have h : (result hash depth s).getReg .x21 = s.getReg .x21 := by
      simpa only [ShrincsSignChainPreserved.reg] using preserved hash depth s ⟨5,by decide⟩ (by decide)
    exact h.trans hs.chainLimit
  · have h : (result hash depth s).getReg .x22 = s.getReg .x22 := by
      simpa only [ShrincsSignChainPreserved.reg] using preserved hash depth s ⟨6,by decide⟩ (by decide)
    exact h.trans hs.endpoints
  · have h : (result hash depth s).getReg .x23 = s.getReg .x23 := by
      simpa only [ShrincsSignChainPreserved.reg] using preserved hash depth s ⟨7,by decide⟩ (by decide)
    exact h.trans hs.total

theorem next_pc (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hs : Invariant depth i.val s) : (result hash depth s).pc = ShrincsSignEndpoint.nextPc i :=
  ShrincsSignEndpoint.next_pc _ i ((chain_counter hash depth s).trans hs.counter)
    ((chain_total hash depth s).trans hs.total)

end ShrincsGolfCandidate.ShrincsSignIteration
#print axioms ShrincsGolfCandidate.ShrincsSignIteration.execute_iteration
#print axioms ShrincsGolfCandidate.ShrincsSignIteration.next_invariant
