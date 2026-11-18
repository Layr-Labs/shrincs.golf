import ShrincsGolfCandidate.ShrincsForsRootStore

/-! Store an authentication root and advance the outer FORS loop from the actual caller state. -/
namespace ShrincsGolfCandidate.ShrincsForsStoreAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsRootStore
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def prepared (s : MachineState) : MachineState := s.setReg .x22 (s.getReg .x22 - 7)
def stored (s : MachineState) : MachineState := storeRoot.res.toState (prepared s)
def advanced (s : MachineState) : MachineState := ShrincsForsControl.advance.res.toState (stored s)

theorem prepared_entry (s : MachineState) (hp : s.pc = 5012) :
    entry.toState (prepared s) 5012 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp [entry, prepared, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, BinOp.eval,
      MachineState.getReg, MachineState.setReg, BitVec.sub_add_cancel]
  · exact hp.symm

theorem prepared_pointer (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) :
    (prepared s).getReg .x22 = BitVec.ofNat 64 (16776424+16*i.val) := by
  change s.getReg .x22 - 7 = _
  rw [hi]
  fin_cases i <;> decide

theorem store_counters (s : MachineState) :
    (stored s).getReg .x21 = s.getReg .x21 ∧
    (stored s).getReg .x20 = s.getReg .x20 ∧
    (stored s).getReg .x18 = s.getReg .x18 ∧
    (stored s).getReg .x22 = s.getReg .x22 ∧
    (stored s).getReg .x25 = s.getReg .x25 ∧
    (stored s).getReg .x26 = s.getReg .x26 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  change s.getReg .x22 - 7#64 + 7#64 = s.getReg .x22
  exact BitVec.sub_add_cancel _ _

theorem execute_store_advance (s : MachineState) (hp : s.pc = 5012) (i : Fin 10)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+35) s =
      (fun r : Execution => r.charge 35 0) <$>
        execute ShrincsMachine.verifyImage fuel (advanced s) := by
  have hs := execute_store (prepared s) i (prepared_pointer s i hi) (fuel+5)
  rw [prepared_entry s hp] at hs
  rw [show fuel+35 = (fuel+5)+30 by omega, hs,
    ShrincsForsControl.execute_advance _ (by rfl)]
  simp only [Functor.map_map, charge_charge]
  rfl

private theorem write_addresses : storeRoot.res.st.mem.map Prod.fst =
    [⟨some (.reg .x22), 8⟩, ⟨some (.reg .x22), 0⟩] := by shrincs_eval

theorem stored_other (s : MachineState) (addr : Word)
    (h0 : addr ≠ s.getReg .x22 - 7) (h1 : addr ≠ s.getReg .x22 - 7 + 8) :
    (stored s).getMem addr = s.getMem addr := by
  have hm := Result.toState_getMem_frame storeRoot.res (prepared s) addr
  apply hm
  intro p hp
  have ha : p.1 ∈ storeRoot.res.st.mem.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [write_addresses] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ha | ha
  · rw [ha]
    exact h1
  · rw [ha]
    change addr ≠ (s.getReg .x22 - 7#64) + 0#64
    rw [BitVec.add_zero]
    exact h0

theorem stored_node (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) :
    (stored s).getMem (BitVec.ofNat 64 (16776424+16*i.val+8)) ++
      (stored s).getMem (BitVec.ofNat 64 (16776424+16*i.val)) =
        ShrincsForsAuthStep.currentNode s := by
  have h0 := stored_low (prepared s)
  have h1 := stored_high (prepared s)
  rw [prepared_pointer s i hi] at h0 h1
  change (storeRoot.res.toState (prepared s)).getMem
    (BitVec.ofNat 64 (16776424+16*i.val) + 8#64) = s.getReg .x11 at h1
  rw [← BitVec.ofNat_add] at h1
  unfold stored
  rw [h1, h0]
  rfl

theorem next_pc (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x21 = BitVec.ofNat 64 (4*i.val)) (hend : s.getReg .x26 = 40) :
    (advanced s).pc = if i.val = 9 then 5152 else 4920 :=
  ShrincsForsControl.next_pc_tree (stored s) i
    ((store_counters s).1.trans hi) ((store_counters s).2.2.2.2.2.trans hend)

end ShrincsGolfCandidate.ShrincsForsStoreAdvance
#print axioms ShrincsGolfCandidate.ShrincsForsStoreAdvance.execute_store_advance

#print axioms ShrincsGolfCandidate.ShrincsForsStoreAdvance.stored_other
#print axioms ShrincsGolfCandidate.ShrincsForsStoreAdvance.stored_node
