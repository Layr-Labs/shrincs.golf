import ShrincsGolfCandidate.ShrincsKeygenChainExecution

/-! One complete outer WOTS iteration in key generation. -/
namespace ShrincsGolfCandidate.ShrincsKeygenIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenChainExecution
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Invariant (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16770000
  counter : s.getReg .x9 = BitVec.ofNat 64 i
  layer : s.getReg .x18 = 4
  kind : s.getReg .x19 = 5
  chainLimit : s.getReg .x20 = 15
  endpoints : s.getReg .x21 = 16770040
  total : s.getReg .x22 = 35

private theorem endpoint_entry (s : MachineState) (i : Fin 35) (hp : s.pc = 4804)
    (hc : s.getReg .x9 = BitVec.ofNat 64 i.val) (he : s.getReg .x21 = 16770040)
    (ht : s.getReg .x22 = 35) : (ShrincsKeygenEndpoint.entry i).toState s 4804 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact he.symm | exact ht.symm | rfl
  · exact hp.symm

theorem chain_invariant (hash : Hash) (s : MachineState) (i : Nat) (hs : Invariant i s) :
    Invariant i (result hash s) := by
  have h (r : Fin 5) := result_preserved hash s r
  refine ⟨result_stack hash s hs.chainLimit, ?_, ?_, ?_, result_limit hash s hs.chainLimit, ?_, ?_⟩
  · exact (show (result hash s).getReg .x9 = s.getReg .x9 from h 0).trans hs.counter
  · exact (show (result hash s).getReg .x18 = s.getReg .x18 from h 1).trans hs.layer
  · exact (show (result hash s).getReg .x19 = s.getReg .x19 from h 2).trans hs.kind
  · exact (show (result hash s).getReg .x21 = s.getReg .x21 from h 3).trans hs.endpoints
  · exact (show (result hash s).getReg .x22 = s.getReg .x22 from h 4).trans hs.total

def next (hash : Hash) (s : MachineState) (i : Fin 35) : MachineState :=
  (ShrincsKeygenEndpoint.result i).toState (result hash s)

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hs : Invariant i.val s) (hp : s.pc = 4680) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12945) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (next hash s i))).charge 17729 16 := by
  rw [show fuel+12945 = (fuel+34)+12911 by omega,
    execute_chain hash s hp hs.stack hs.chainLimit (fuel+34)]
  have hi := chain_invariant hash s i.val hs
  have h := (ShrincsKeygenEndpoint.store_steps (result hash s) i).execute fuel
  rw [endpoint_entry _ i (exit_pc hash s) hi.counter hi.endpoints hi.total] at h
  rw [h, evalWithAnswerFn_map, charge_charge]
  rfl

private theorem endpoint_preserved (s : MachineState) (i : Fin 35) :
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x2 = s.getReg .x2 ∧
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x18 = s.getReg .x18 ∧
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x19 = s.getReg .x19 ∧
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x20 = s.getReg .x20 ∧
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x21 = 16770040 ∧
    ((ShrincsKeygenEndpoint.result i).toState s).getReg .x22 = 35 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 35) (hs : Invariant i.val s) :
    Invariant (i.val+1) (next hash s i) := by
  have hc := chain_invariant hash s i.val hs
  have h := endpoint_preserved (result hash s) i
  exact ⟨h.1.trans hc.stack, ShrincsKeygenEndpoint.next_counter _ i,
    h.2.1.trans hc.layer, h.2.2.1.trans hc.kind, h.2.2.2.1.trans hc.chainLimit,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem next_pc (hash : Hash) (s : MachineState) (i : Fin 35) :
    (next hash s i).pc = if i.val = 34 then 4940 else 4680 :=
  ShrincsKeygenEndpoint.next_pc _ i

end ShrincsGolfCandidate.ShrincsKeygenIteration
#print axioms ShrincsGolfCandidate.ShrincsKeygenIteration.execute_iteration
#print axioms ShrincsGolfCandidate.ShrincsKeygenIteration.next_invariant
