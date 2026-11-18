import ShrincsGolfCandidate.ShrincsLayerRegisters

/-! Entry and continuation invariants for the five-layer hypertree loop. -/
namespace ShrincsGolfCandidate.ShrincsLayerInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

structure Invariant (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776288
  digitsEnd : s.getReg .x15 = 16776377
  offset : s.getReg .x16 = BitVec.ofNat 64 (2256+704*i)
  layer : s.getReg .x18 = BitVec.ofNat 64 i
  digitsBase : s.getReg .x22 = 16776344
  lastHash : s.getReg .x23 = 14
  chainLimit : s.getReg .x24 = 15
  endpoints : s.getReg .x25 = 16776424
  count : s.getReg .x26 = 35

theorem entry_eq (s : MachineState) (i : Fin 5) (hs : Invariant i.val s)
    (hp : s.pc = 5348) : (ShrincsLayerPrepare.entry i).toState s 5348 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact hs.stack.symm | exact hs.digitsEnd.symm | exact hs.offset.symm
      | exact hs.layer.symm | exact hs.digitsBase.symm | exact hs.lastHash.symm
      | exact hs.chainLimit.symm | exact hs.endpoints.symm | exact hs.count.symm | rfl
  · exact hp.symm

theorem returned_stack (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerExecution.returned hash s i).getReg .x2 = 16776288 := by
  have hi := ShrincsXmssAuthCaller.completed_invariant hash
    (ShrincsXmssAuthExecution.called (ShrincsLayerExecution.compressed hash s i))
    (2480+704*i.val+560)
    (ShrincsXmssAuthExecution.auth_pointer _ (2480+704*i.val)
      (ShrincsLayerExecution.compressed_pointer hash s i))
  exact ShrincsForsAuthExit.restored_stack _ hi.stack

private theorem advance_entry_eq (s : MachineState) (i : Fin 5)
    (hp : s.pc = 5316) (hsp : s.getReg .x2 = 16776288)
    (hl : s.getReg .x18 = BitVec.ofNat 64 i.val) :
    (ShrincsLayerAdvance.entry i).toState s 5316 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | exact hl.symm | rfl
  · exact hp.symm

def next (hash : Hash) (s : MachineState) (i : Fin 5) : MachineState :=
  (ShrincsLayerAdvance.result i).toState (ShrincsLayerExecution.returned hash s i)

theorem execute_advance (hash : Hash) (s : MachineState) (i : Fin 5) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+8) (ShrincsLayerExecution.returned hash s i) =
      (fun r : Execution => r.charge 8 0) <$>
        execute ShrincsMachine.verifyImage fuel (next hash s i) := by
  have he := (ShrincsLayerAdvance.advance_steps (ShrincsLayerExecution.returned hash s i) i).execute fuel
  rw [advance_entry_eq _ i (ShrincsLayerExecution.returned_pc hash s i) (returned_stack hash s i)
    (ShrincsLayerRegisters.layer_parameters hash s i).1] at he
  exact he

private theorem advance_register (s : MachineState) (i : Fin 5) (r : Reg)
    (hr : r ∈ [.x22, .x23, .x24, .x25, .x26]) :
    ((ShrincsLayerAdvance.result i).toState s).getReg r = s.getReg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr <;> subst r <;> fin_cases i <;> rfl

private theorem advance_stack (s : MachineState) (i : Fin 5) :
    ((ShrincsLayerAdvance.result i).toState s).getReg .x2 = 16776288 := by
  fin_cases i <;> rfl

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 5) :
    Invariant (i.val+1) (next hash s i) := by
  have ha := ShrincsLayerAdvance.next_address (ShrincsLayerExecution.returned hash s i) i
  have hr := ShrincsLayerRegisters.layer_parameters hash s i
  constructor
  · exact advance_stack _ i
  · exact ha.2.2.2
  · change ((ShrincsLayerAdvance.result i).toState (ShrincsLayerExecution.returned hash s i)).getReg .x16 = _
    rw [ha.2.2.1, ShrincsXmssOffset.layer_offset]
    fin_cases i <;> rfl
  · exact ShrincsLayerAdvance.next_layer _ i
  · rw [next, advance_register _ i .x22 (by decide)]; exact hr.2.1
  · rw [next, advance_register _ i .x23 (by decide)]; exact hr.2.2.1
  · rw [next, advance_register _ i .x24 (by decide)]; exact hr.2.2.2.1
  · rw [next, advance_register _ i .x25 (by decide)]; exact hr.2.2.2.2.1
  · rw [next, advance_register _ i .x26 (by decide)]; exact hr.2.2.2.2.2

theorem next_pc (hash : Hash) (s : MachineState) (i : Fin 5) :
    (next hash s i).pc = ShrincsLayerAdvance.nextPc i := ShrincsLayerAdvance.next_pc _ i

end ShrincsGolfCandidate.ShrincsLayerInvariant
#print axioms ShrincsGolfCandidate.ShrincsLayerInvariant.next_invariant
