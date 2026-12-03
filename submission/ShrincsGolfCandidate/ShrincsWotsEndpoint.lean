import ShrincsGolfCandidate.ShrincsWotsLoadedChain

/-! Store a WOTS endpoint and advance the outer chain counter. -/
namespace ShrincsGolfCandidate.ShrincsWotsEndpoint
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x25 (.c 16776424)).set .x26 (.c 35)
  let regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val))
  { SymState.init with regs := regs.set .x21 (.c (BitVec.ofNat 64 (16*i.val))) }
def nextPc (i : Fin 35) : Word := if i.val = 34 then 5236 else 5588
shrincs_block firstStore := pathRun {} ShrincsMachine.verifyImage 5588 100 5456 (entry 0)
-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨0, by decide⟩) 100 5456 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨1, by decide⟩) 100 5456 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨2, by decide⟩) 100 5456 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨3, by decide⟩) 100 5456 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨4, by decide⟩) 100 5456 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨5, by decide⟩) 100 5456 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨6, by decide⟩) 100 5456 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨7, by decide⟩) 100 5456 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨8, by decide⟩) 100 5456 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨9, by decide⟩) 100 5456 (entry ⟨9, by decide⟩)
shrincs_block result_run_10 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨10, by decide⟩) 100 5456 (entry ⟨10, by decide⟩)
shrincs_block result_run_11 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨11, by decide⟩) 100 5456 (entry ⟨11, by decide⟩)
shrincs_block result_run_12 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨12, by decide⟩) 100 5456 (entry ⟨12, by decide⟩)
shrincs_block result_run_13 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨13, by decide⟩) 100 5456 (entry ⟨13, by decide⟩)
shrincs_block result_run_14 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨14, by decide⟩) 100 5456 (entry ⟨14, by decide⟩)
shrincs_block result_run_15 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨15, by decide⟩) 100 5456 (entry ⟨15, by decide⟩)
shrincs_block result_run_16 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨16, by decide⟩) 100 5456 (entry ⟨16, by decide⟩)
shrincs_block result_run_17 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨17, by decide⟩) 100 5456 (entry ⟨17, by decide⟩)
shrincs_block result_run_18 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨18, by decide⟩) 100 5456 (entry ⟨18, by decide⟩)
shrincs_block result_run_19 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨19, by decide⟩) 100 5456 (entry ⟨19, by decide⟩)
shrincs_block result_run_20 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨20, by decide⟩) 100 5456 (entry ⟨20, by decide⟩)
shrincs_block result_run_21 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨21, by decide⟩) 100 5456 (entry ⟨21, by decide⟩)
shrincs_block result_run_22 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨22, by decide⟩) 100 5456 (entry ⟨22, by decide⟩)
shrincs_block result_run_23 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨23, by decide⟩) 100 5456 (entry ⟨23, by decide⟩)
shrincs_block result_run_24 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨24, by decide⟩) 100 5456 (entry ⟨24, by decide⟩)
shrincs_block result_run_25 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨25, by decide⟩) 100 5456 (entry ⟨25, by decide⟩)
shrincs_block result_run_26 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨26, by decide⟩) 100 5456 (entry ⟨26, by decide⟩)
shrincs_block result_run_27 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨27, by decide⟩) 100 5456 (entry ⟨27, by decide⟩)
shrincs_block result_run_28 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨28, by decide⟩) 100 5456 (entry ⟨28, by decide⟩)
shrincs_block result_run_29 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨29, by decide⟩) 100 5456 (entry ⟨29, by decide⟩)
shrincs_block result_run_30 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨30, by decide⟩) 100 5456 (entry ⟨30, by decide⟩)
shrincs_block result_run_31 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨31, by decide⟩) 100 5456 (entry ⟨31, by decide⟩)
shrincs_block result_run_32 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨32, by decide⟩) 100 5456 (entry ⟨32, by decide⟩)
shrincs_block result_run_33 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨33, by decide⟩) 100 5456 (entry ⟨33, by decide⟩)
shrincs_block result_run_34 :=
  pathRun {} ShrincsMachine.verifyImage (nextPc ⟨34, by decide⟩) 100 5456 (entry ⟨34, by decide⟩)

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
  result_run_9.res,
  result_run_10.res,
  result_run_11.res,
  result_run_12.res,
  result_run_13.res,
  result_run_14.res,
  result_run_15.res,
  result_run_16.res,
  result_run_17.res,
  result_run_18.res,
  result_run_19.res,
  result_run_20.res,
  result_run_21.res,
  result_run_22.res,
  result_run_23.res,
  result_run_24.res,
  result_run_25.res,
  result_run_26.res,
  result_run_27.res,
  result_run_28.res,
  result_run_29.res,
  result_run_30.res,
  result_run_31.res,
  result_run_32.res,
  result_run_33.res,
  result_run_34.res]

def result (i : Fin 35) : Result :=
  result_results.getD (i.val) firstStore.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.verifyImage (nextPc i) 100 5456 (entry i) = some (result i) := by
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
  · exact result_run_10
  · exact result_run_11
  · exact result_run_12
  · exact result_run_13
  · exact result_run_14
  · exact result_run_15
  · exact result_run_16
  · exact result_run_17
  · exact result_run_18
  · exact result_run_19
  · exact result_run_20
  · exact result_run_21
  · exact result_run_22
  · exact result_run_23
  · exact result_run_24
  · exact result_run_25
  · exact result_run_26
  · exact result_run_27
  · exact result_run_28
  · exact result_run_29
  · exact result_run_30
  · exact result_run_31
  · exact result_run_32
  · exact result_run_33
  · exact result_run_34

theorem store_steps (s : MachineState) (i : Fin 35) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5456) 33 33 ((result i).toState s) := by
  have ho : (result i).obligs s := by fin_cases i <;> exact True.intro
  have h := (pathRun_sound {} ShrincsMachine.verifyImage (nextPc i) s _ _ _ _
    (computed i) ((Oblig.all_iff s _).mp ho)).1
  have hn : (result i).steps = 33 ∧ (result i).cycles = 33 := by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem next_counter (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getReg .x19 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem next_pc (s : MachineState) (i : Fin 35) :
    ((result i).toState s).pc = nextPc i := by fin_cases i <;> rfl

def storedExpr (addr : Word) (r : Reg) : E :=
  E.bin (.st .b 7) (E.bin (.st .b 6) (E.bin (.st .b 5) (E.bin (.st .b 4) (E.bin (.st .b 3) (E.bin (.st .b 2) (E.bin (.st .b 1) (E.bin (.st .b 0) (.ld (.c addr)) (.reg r)) (.bin .srl (.reg r) (.c 8))) (.bin .srl (.reg r) (.c 16))) (.bin .srl (.reg r) (.c 24))) (.bin .srl (.reg r) (.c 32))) (.bin .srl (.reg r) (.c 40))) (.bin .srl (.reg r) (.c 48))) (.bin .srl (.reg r) (.c 56))

theorem read_low (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776424+16*i.val)⟩ (result i).st.mem =
      some (storedExpr (BitVec.ofNat 64 (16776424+16*i.val)) .x10, []) := by fin_cases i <;> rfl

theorem read_high (i : Fin 35) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776432+16*i.val)⟩ (result i).st.mem =
      some (storedExpr (BitVec.ofNat 64 (16776432+16*i.val)) .x11, []) := by fin_cases i <;> rfl

theorem storedExpr_eval (s : MachineState) (addr : Word) (r : Reg) :
    (storedExpr addr r).eval s = s.getReg r := by
  norm_num [storedExpr, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem stored_low (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16776424+16*i.val)) = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read (result i) s (read_low i) (by simp [Oblig.all])
  change ((result i).toState s).getMem (BitVec.ofNat 64 (16776424+16*i.val)) =
    (storedExpr (BitVec.ofNat 64 (16776424+16*i.val)) .x10).eval s at h
  rw [h, storedExpr_eval]

theorem stored_high (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getMem (BitVec.ofNat 64 (16776432+16*i.val)) = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read (result i) s (read_high i) (by simp [Oblig.all])
  change ((result i).toState s).getMem (BitVec.ofNat 64 (16776432+16*i.val)) =
    (storedExpr (BitVec.ofNat 64 (16776432+16*i.val)) .x11).eval s at h
  rw [h, storedExpr_eval]

end ShrincsGolfCandidate.ShrincsWotsEndpoint
#print axioms ShrincsGolfCandidate.ShrincsWotsEndpoint.store_steps
#print axioms ShrincsGolfCandidate.ShrincsWotsEndpoint.stored_low
#print axioms ShrincsGolfCandidate.ShrincsWotsEndpoint.stored_high
