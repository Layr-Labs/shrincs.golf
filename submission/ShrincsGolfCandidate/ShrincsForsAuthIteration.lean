import ShrincsGolfCandidate.ShrincsForsAuthControl

/-! One compiled authentication-path iteration, including its oracle query. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthIteration
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem frame_entry (s : MachineState) (hp : s.pc = 5144)
    (hsp : s.getReg .x2 = 16776000) : ShrincsForsAuthHashFrame.entry.toState s 5144 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [ShrincsForsAuthHashFrame.entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

private theorem selected_entry (s : MachineState) :
    ShrincsForsAuthHashFrame.entry.toState (selected s) 5144 = selected s := by
  apply frame_entry
  · unfold selected
    split <;> rfl
  · unfold selected
    split <;> rfl

def afterIteration (s : MachineState) (answer : BitVec 256) : MachineState :=
  ShrincsForsAuthControl.advance.res.toState
    (ShrincsForsAuthHashReturn.returned (selected s) answer)

private theorem execute_selected_hash (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 248) (selected s) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsForsAuthHashFrame.pairQuery (selected s))
      (fun r : Execution => r.charge 547 1) <$>
        execute ShrincsMachine.verifyImage fuel
          (ShrincsForsAuthHashReturn.returned (selected s) answer)) := by
  have h := ShrincsForsAuthHashReturn.execute_hash_and_return (selected s) fuel
  rw [selected_entry] at h
  exact h

private theorem execute_return_control (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 5)
      (ShrincsForsAuthHashReturn.returned (selected s) a) =
      (fun r : Execution => r.charge 5 0) <$>
        execute ShrincsMachine.verifyImage fuel (afterIteration s a) :=
  ShrincsForsAuthControl.execute_advance _ (by rfl) fuel

/-- The branch changes the ordinary cost by one cycle; either path issues one
compression and retains an arbitrary continuation after updating the counters. -/
theorem execute_iteration (s : MachineState)
    (hbound : (siblingAddress s).toNat ≤ 5984)
    (halign : (siblingAddress s).toNat % 8 = 0) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 253 + cost s)
      (ShrincsForsAuthLoad.entry.toState s 5192) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsForsAuthHashFrame.pairQuery (selected s))
      (fun r : Execution => r.charge (cost s + 552) 1) <$>
        execute ShrincsMachine.verifyImage fuel (afterIteration s answer)) := by
  rw [execute_selected s hbound halign (fuel + 253)]
  rw [show fuel + 253 = (fuel + 5) + 248 by omega, execute_selected_hash]
  simp only [execute_return_control, map_bind, Functor.map_map, charge_charge]

theorem returned_counters (s : MachineState) (a : BitVec 256) :
    (ShrincsForsAuthHashReturn.returned (selected s) a).getReg .x22 = s.getReg .x22 ∧
    (ShrincsForsAuthHashReturn.returned (selected s) a).getReg .x23 = s.getReg .x23 ∧
    (ShrincsForsAuthHashReturn.returned (selected s) a).getReg .x24 = s.getReg .x24 := by
  have h22 (t : MachineState) : (ShrincsForsAuthHashReturn.returned t a).getReg .x22 = t.getReg .x22 := rfl
  have h23 (t : MachineState) : (ShrincsForsAuthHashReturn.returned t a).getReg .x23 = t.getReg .x23 := rfl
  have h24 (t : MachineState) : (ShrincsForsAuthHashReturn.returned t a).getReg .x24 = t.getReg .x24 := rfl
  rw [h22, h23, h24]
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact ⟨rfl, rfl, rfl⟩
  · rw [selected, if_neg hb]
    exact ⟨rfl, rfl, rfl⟩

theorem iteration_node (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getReg .x11 ++ (afterIteration s a).getReg .x10 =
      a.extractLsb' 0 128 := by
  have hc := ShrincsForsAuthControl.counters (ShrincsForsAuthHashReturn.returned (selected s) a)
  unfold afterIteration
  rw [hc.2.2.2.2.2, hc.2.2.2.2.1]
  exact ShrincsForsAuthHashReturn.returned_node (selected s) a

private theorem selected_parent (s : MachineState) :
    (selected s).getMem 16776112#64 = (((s.getReg .x14).setWidth 32 >>> 1).signExtend 64) := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.evenPayload.res s
      (show readMem {} ⟨none, 16776112⟩ ShrincsForsAuthPayload.evenPayload.res.st.mem =
        some (ShrincsForsAuthLoad.parentExpr.res, []) from rfl) (by simp [Oblig.all])
  · rw [selected, if_neg hb]
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.oddPayload.res s
      (show readMem {} ⟨none, 16776112⟩ ShrincsForsAuthPayload.oddPayload.res.st.mem =
        some (ShrincsForsAuthLoad.parentExpr.res, []) from rfl) (by simp [Oblig.all])

theorem iteration_index (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getReg .x14 = (((s.getReg .x14).setWidth 32 >>> 1).signExtend 64) := by
  unfold afterIteration
  rw [(ShrincsForsAuthControl.counters (ShrincsForsAuthHashReturn.returned (selected s) a)).1,
    ShrincsForsAuthHashReturn.returned_parent, selected_parent]

theorem iteration_counters (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getReg .x22 = s.getReg .x22 - 1 ∧
    (afterIteration s a).getReg .x23 = s.getReg .x23 + 1 ∧
    (afterIteration s a).getReg .x24 = s.getReg .x24 + 16 := by
  have hc := ShrincsForsAuthControl.counters (ShrincsForsAuthHashReturn.returned (selected s) a)
  have hr := returned_counters s a
  exact ⟨hc.2.2.1.trans (congrArg (fun x => x - 1) hr.1),
    hc.2.2.2.1.trans (congrArg (fun x => x + 1) hr.2.1),
    hc.2.1.trans (congrArg (fun x => x + 16) hr.2.2)⟩

/-- Callee-saved registers the authentication loop never writes. -/
def untouchedReg (r : Reg) : Prop :=
  r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

theorem iteration_untouched (s : MachineState) (a : BitVec 256) (r : Reg) (hr : untouchedReg r) :
    (afterIteration s a).getReg r = s.getReg r := by
  have h1 (t : MachineState) : (ShrincsForsAuthControl.advance.res.toState t).getReg r = t.getReg r := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have h2 (t : MachineState) : (ShrincsForsAuthHashReturn.returned t a).getReg r = t.getReg r := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold afterIteration
  rw [h1, h2]
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [selected, if_neg hb]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end ShrincsGolfCandidate.ShrincsForsAuthIteration
#print axioms ShrincsGolfCandidate.ShrincsForsAuthIteration.execute_iteration

#print axioms ShrincsGolfCandidate.ShrincsForsAuthIteration.iteration_index
#print axioms ShrincsGolfCandidate.ShrincsForsAuthIteration.iteration_counters
