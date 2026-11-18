import ShrincsGolfCandidate.ShrincsWotsChainPreserved

/-! One outer WOTS iteration: load, finish the chain, and store its endpoint. -/
namespace ShrincsGolfCandidate.ShrincsWotsIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsLoadedChain
open ShrincsForsAuthCost (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def trace (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Trace :=
  ShrincsWotsChainExecution.body hash (loaded s i) (digit s i hd)
def next (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : MachineState :=
  (ShrincsWotsEndpoint.result i).toState (trace hash s i hd).state

private theorem branch_register (s : MachineState) (d : Fin 16) (r : Reg)
    (hr : r ∈ [.x19, .x21, .x25, .x26]) :
    (ShrincsWotsChainExecution.branchState s d).getReg r = s.getReg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr <;> subst r <;> fin_cases d <;> rfl

theorem completed_register (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (r : Reg) (hr : r ∈ [.x19, .x21, .x25, .x26]) :
    (trace hash s i hd).state.getReg r = (loaded s i).getReg r := by
  have hr' : r ∈ ShrincsWotsChainPreserved.outerRegs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr | hr <;> subst r <;> decide
  exact (ShrincsWotsChainPreserved.body_preserved hash (loaded s i) (digit s i hd) r hr').trans
    (branch_register (loaded s i) (digit s i hd) r hr)

private theorem endpoint_entry_eq (s : MachineState) (i : Fin 35)
    (hp : s.pc = 5456) (h19 : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (16*i.val))
    (h25 : s.getReg .x25 = 16776424) (h26 : s.getReg .x26 = 35) :
    (ShrincsWotsEndpoint.entry i).toState s 5456 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact h19.symm | exact h21.symm | exact h25.symm | exact h26.symm | rfl
  · exact hp.symm

theorem endpoint_entry (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (h25 : s.getReg .x25 = 16776424) (h26 : s.getReg .x26 = 35) :
    (ShrincsWotsEndpoint.entry i).toState (trace hash s i hd).state 5456 =
      (trace hash s i hd).state := by
  apply endpoint_entry_eq
  · exact ShrincsWotsChainExecution.body_exit hash (loaded s i) (digit s i hd)
  · rw [completed_register hash s i hd .x19 (by decide)]
    exact (ShrincsWotsChainLoad.parameters s i).2.1
  · rw [completed_register hash s i hd .x21 (by decide)]
    exact (ShrincsWotsChainLoad.parameters s i).2.2.1
  · rw [completed_register hash s i hd .x25 (by decide)]
    fin_cases i <;> exact h25
  · rw [completed_register hash s i hd .x26 (by decide)]
    fin_cases i <;> exact h26

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (h14 : s.getReg .x23 = 14) (h15 : s.getReg .x24 = 15)
    (h25 : s.getReg .x25 = 16776424) (h26 : s.getReg .x26 = 35) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12147)
      ((ShrincsWotsChainLoad.entry i).toState s 5588)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+12105-(trace hash s i hd).steps) (next hash s i hd))).charge
        ((trace hash s i hd).cycles+42) (15-(digit s i hd).val) := by
  rw [show fuel+12147 = (fuel+33)+12114 by omega,
    execute_loaded hash s i hb ha hd h14 h15 (fuel+33)]
  have ht := (ShrincsWotsChainExecution.body_bounds hash (loaded s i) (digit s i hd)).1
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+33+12105-(trace hash s i hd).steps) (trace hash s i hd).state)).charge
      (9+(trace hash s i hd).cycles) (15-(digit s i hd).val) = _
  have hs := (ShrincsWotsEndpoint.store_steps (trace hash s i hd).state i).execute
    (fuel+12105-(trace hash s i hd).steps)
  rw [endpoint_entry hash s i hd h25 h26] at hs
  have ht' : (trace hash s i hd).steps ≤ 12105 := ht
  rw [show fuel+33+12105-(trace hash s i hd).steps =
    (fuel+12105-(trace hash s i hd).steps)+33 by omega, hs]
  simp only [evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  rw [show 9+(trace hash s i hd).cycles+33 = (trace hash s i hd).cycles+42 by omega]
  rfl

theorem next_pc (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (next hash s i hd).pc = ShrincsWotsEndpoint.nextPc i :=
  ShrincsWotsEndpoint.next_pc _ i

theorem next_counter (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (next hash s i hd).getReg .x19 = BitVec.ofNat 64 (i.val+1) :=
  ShrincsWotsEndpoint.next_counter _ i

end ShrincsGolfCandidate.ShrincsWotsIteration
#print axioms ShrincsGolfCandidate.ShrincsWotsIteration.execute_iteration
