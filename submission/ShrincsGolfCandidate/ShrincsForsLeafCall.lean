import ShrincsGolfCandidate.ShrincsForsStoreAdvance

/-! The repeated FORS leaf-hash call, including all ten decoded-index positions. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafCall
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 10) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x18 (.c (BitVec.ofNat 64 (240+224*i.val)))
  let regs := regs.set .x20 (.c (BitVec.ofNat 64 (8192*i.val)))
  let regs := regs.set .x21 (.c (BitVec.ofNat 64 (4*i.val)))
  let regs := regs.set .x23 (.c 16776304)
  let regs := regs.set .x24 (.c 3)
  { SymState.init with regs := regs }

shrincs_block firstCall := pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨0, by decide⟩)

-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry ⟨9, by decide⟩)

def result_results : List Result := [
  result_run_0.res,
  result_run_1.res,
  result_run_2.res,
  result_run_3.res,
  result_run_4.res,
  result_run_5.res,
  result_run_6.res,
  result_run_7.res,
  result_run_8.res,
  result_run_9.res]

def result (i : Fin 10) : Result :=
  result_results.getD (i.val) firstCall.res

theorem computed (i : Fin 10) :
    pathRun {} ShrincsMachine.verifyImage 6908 20 4920 (entry i) = some (result i) := by
  fin_cases i
  · exact result_run_0
  · exact result_run_1
  · exact result_run_2
  · exact result_run_3
  · exact result_run_4
  · exact result_run_5
  · exact result_run_6
  · exact result_run_7
  · exact result_run_8
  · exact result_run_9

theorem obligations (s : MachineState) (i : Fin 10) : (result i).obligs s := by
  fin_cases i <;> exact True.intro

theorem call_steps (s : MachineState) (i : Fin 10) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 4920) 14 14 ((result i).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 6908 s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp (obligations s i))).1
  have hn : (result i).steps = 14 ∧ (result i).cycles = 14 := by fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem arguments (s : MachineState) (i : Fin 10) :
    ((result i).toState s).pc = 6908 ∧
    ((result i).toState s).getReg .x1 = 4976 ∧
    ((result i).toState s).getReg .x10 = 16776344 ∧
    ((result i).toState s).getReg .x11 = BitVec.ofNat 64 (240+224*i.val) ∧
    ((result i).toState s).getReg .x12 = 16 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def globalIndex (s : MachineState) (i : Fin 10) : Word :=
  ((BitVec.ofNat 64 (8192*i.val) +
    (s.getWord32 (BitVec.ofNat 64 (16776304+4*i.val))).signExtend 64).setWidth 32).signExtend 64

shrincs_expr idx0 := (result ⟨0, by decide⟩).st.regs.get .x19
shrincs_expr idx1 := (result ⟨1, by decide⟩).st.regs.get .x19
shrincs_expr idx2 := (result ⟨2, by decide⟩).st.regs.get .x19
shrincs_expr idx3 := (result ⟨3, by decide⟩).st.regs.get .x19
shrincs_expr idx4 := (result ⟨4, by decide⟩).st.regs.get .x19
shrincs_expr idx5 := (result ⟨5, by decide⟩).st.regs.get .x19
shrincs_expr idx6 := (result ⟨6, by decide⟩).st.regs.get .x19
shrincs_expr idx7 := (result ⟨7, by decide⟩).st.regs.get .x19
shrincs_expr idx8 := (result ⟨8, by decide⟩).st.regs.get .x19
shrincs_expr idx9 := (result ⟨9, by decide⟩).st.regs.get .x19

theorem loaded_index (s : MachineState) (i : Fin 10) :
    ((result i).toState s).getReg .x19 = globalIndex s i := by
  change ((result i).st.regs.get .x19).eval s = _
  fin_cases i
  · rw [idx0]
    norm_num [idx0.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx1]
    norm_num [idx1.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx2]
    norm_num [idx2.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx3]
    norm_num [idx3.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx4]
    norm_num [idx4.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx5]
    norm_num [idx5.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx6]
    norm_num [idx6.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx7]
    norm_num [idx7.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx8]
    norm_num [idx8.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]
  · rw [idx9]
    norm_num [idx9.res, globalIndex, E.eval, BinOp.eval, UnOp.eval, wordResult,
      LoadKind.fromWord, MachineState.getWord32, extractWord32, alignToDword, byteOffset]
    simp [BitVec.setWidth_add]

end ShrincsGolfCandidate.ShrincsForsLeafCall
#print axioms ShrincsGolfCandidate.ShrincsForsLeafCall.call_steps

#print axioms ShrincsGolfCandidate.ShrincsForsLeafCall.loaded_index
