import ShrincsGolfCandidate.ShrincsSignWotsSelect

/-! Store a WOTS signature element and advance its outer counter. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def entry (i : Fin 35) : SymState :=
  let regs := RegFile.init.set .x26 (.c 35)
  { SymState.init with regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val)) }
def stop (i : Fin 35) : Word := if i.val = 34 then 6840 else 6700
shrincs_block first := pathRun {} ShrincsMachine.signImage 6700 100 6564 (entry 0)
-- Each case of `frame` is executed once; `frame` only looks the results up.
shrincs_block frame_run_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 100 6564 (entry ⟨0, by decide⟩)
shrincs_block frame_run_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 100 6564 (entry ⟨1, by decide⟩)
shrincs_block frame_run_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 100 6564 (entry ⟨2, by decide⟩)
shrincs_block frame_run_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 100 6564 (entry ⟨3, by decide⟩)
shrincs_block frame_run_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 100 6564 (entry ⟨4, by decide⟩)
shrincs_block frame_run_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 100 6564 (entry ⟨5, by decide⟩)
shrincs_block frame_run_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 100 6564 (entry ⟨6, by decide⟩)
shrincs_block frame_run_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 100 6564 (entry ⟨7, by decide⟩)
shrincs_block frame_run_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 100 6564 (entry ⟨8, by decide⟩)
shrincs_block frame_run_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 100 6564 (entry ⟨9, by decide⟩)
shrincs_block frame_run_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 100 6564 (entry ⟨10, by decide⟩)
shrincs_block frame_run_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 100 6564 (entry ⟨11, by decide⟩)
shrincs_block frame_run_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 100 6564 (entry ⟨12, by decide⟩)
shrincs_block frame_run_13 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨13, by decide⟩) 100 6564 (entry ⟨13, by decide⟩)
shrincs_block frame_run_14 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨14, by decide⟩) 100 6564 (entry ⟨14, by decide⟩)
shrincs_block frame_run_15 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨15, by decide⟩) 100 6564 (entry ⟨15, by decide⟩)
shrincs_block frame_run_16 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨16, by decide⟩) 100 6564 (entry ⟨16, by decide⟩)
shrincs_block frame_run_17 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨17, by decide⟩) 100 6564 (entry ⟨17, by decide⟩)
shrincs_block frame_run_18 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨18, by decide⟩) 100 6564 (entry ⟨18, by decide⟩)
shrincs_block frame_run_19 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨19, by decide⟩) 100 6564 (entry ⟨19, by decide⟩)
shrincs_block frame_run_20 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨20, by decide⟩) 100 6564 (entry ⟨20, by decide⟩)
shrincs_block frame_run_21 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨21, by decide⟩) 100 6564 (entry ⟨21, by decide⟩)
shrincs_block frame_run_22 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨22, by decide⟩) 100 6564 (entry ⟨22, by decide⟩)
shrincs_block frame_run_23 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨23, by decide⟩) 100 6564 (entry ⟨23, by decide⟩)
shrincs_block frame_run_24 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨24, by decide⟩) 100 6564 (entry ⟨24, by decide⟩)
shrincs_block frame_run_25 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨25, by decide⟩) 100 6564 (entry ⟨25, by decide⟩)
shrincs_block frame_run_26 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨26, by decide⟩) 100 6564 (entry ⟨26, by decide⟩)
shrincs_block frame_run_27 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨27, by decide⟩) 100 6564 (entry ⟨27, by decide⟩)
shrincs_block frame_run_28 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨28, by decide⟩) 100 6564 (entry ⟨28, by decide⟩)
shrincs_block frame_run_29 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨29, by decide⟩) 100 6564 (entry ⟨29, by decide⟩)
shrincs_block frame_run_30 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨30, by decide⟩) 100 6564 (entry ⟨30, by decide⟩)
shrincs_block frame_run_31 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨31, by decide⟩) 100 6564 (entry ⟨31, by decide⟩)
shrincs_block frame_run_32 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨32, by decide⟩) 100 6564 (entry ⟨32, by decide⟩)
shrincs_block frame_run_33 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨33, by decide⟩) 100 6564 (entry ⟨33, by decide⟩)
shrincs_block frame_run_34 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨34, by decide⟩) 100 6564 (entry ⟨34, by decide⟩)

def frame_results : List Result := [
  frame_run_0.res,
  frame_run_1.res,
  frame_run_2.res,
  frame_run_3.res,
  frame_run_4.res,
  frame_run_5.res,
  frame_run_6.res,
  frame_run_7.res,
  frame_run_8.res,
  frame_run_9.res,
  frame_run_10.res,
  frame_run_11.res,
  frame_run_12.res,
  frame_run_13.res,
  frame_run_14.res,
  frame_run_15.res,
  frame_run_16.res,
  frame_run_17.res,
  frame_run_18.res,
  frame_run_19.res,
  frame_run_20.res,
  frame_run_21.res,
  frame_run_22.res,
  frame_run_23.res,
  frame_run_24.res,
  frame_run_25.res,
  frame_run_26.res,
  frame_run_27.res,
  frame_run_28.res,
  frame_run_29.res,
  frame_run_30.res,
  frame_run_31.res,
  frame_run_32.res,
  frame_run_33.res,
  frame_run_34.res]

def frame (i : Fin 35) : Result :=
  frame_results.getD (i.val) first.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.signImage (stop i) 100 6564 (entry i) = some (frame i) := by
  fin_cases i
  · exact frame_run_0
  · exact frame_run_1
  · exact frame_run_2
  · exact frame_run_3
  · exact frame_run_4
  · exact frame_run_5
  · exact frame_run_6
  · exact frame_run_7
  · exact frame_run_8
  · exact frame_run_9
  · exact frame_run_10
  · exact frame_run_11
  · exact frame_run_12
  · exact frame_run_13
  · exact frame_run_14
  · exact frame_run_15
  · exact frame_run_16
  · exact frame_run_17
  · exact frame_run_18
  · exact frame_run_19
  · exact frame_run_20
  · exact frame_run_21
  · exact frame_run_22
  · exact frame_run_23
  · exact frame_run_24
  · exact frame_run_25
  · exact frame_run_26
  · exact frame_run_27
  · exact frame_run_28
  · exact frame_run_29
  · exact frame_run_30
  · exact frame_run_31
  · exact frame_run_32
  · exact frame_run_33
  · exact frame_run_34

theorem obligation_list (i : Fin 35) : (frame i).st.obl =
    [.valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+15)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+14)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+13)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+12)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+11)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+10)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+9)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+7)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+6)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+5)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+4)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+3)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+2)⟩ 1,
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+1)⟩ 1,
     .align8 (.reg .x21),
     .valid ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val)⟩ 1] := by
  fin_cases i <;> rfl

theorem obligations (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) (ha : (s.getReg .x21).toNat % 8 = 0) :
    (frame i).obligs s := by
  change Oblig.all s (frame i).st.obl
  rw [obligation_list]
  simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid,
    MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hi := i.isLt
  norm_num only at *
  omega

theorem steps (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) (ha : (s.getReg .x21).toNat % 8 = 0) :
    Steps ShrincsMachine.signImage ((entry i).toState s 6564) 34 34 ((frame i).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop i) s _ _ _ _ (computed i)
    ((Oblig.all_iff s (frame i).st.obl).mp (obligations s i hb ha))).1
  have hn : (frame i).steps = 34 ∧ (frame i).cycles = 34 := by
    fin_cases i <;> exact ⟨rfl,rfl⟩
  exact h.of_eq hn.1 hn.2

theorem pc (s : MachineState) (i : Fin 35) : ((frame i).toState s).pc = stop i := by
  fin_cases i <;> rfl

theorem counter (s : MachineState) (i : Fin 35) :
    ((frame i).toState s).getReg .x19 = BitVec.ofNat 64 (i.val+1) := by
  fin_cases i <;> rfl

theorem entry_eq (s : MachineState) (i : Fin 35) (hp : s.pc = 6564)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hl : s.getReg .x26 = 35) :
    (entry i).toState s 6564 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact hl.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignWotsStore
#print axioms ShrincsGolfCandidate.ShrincsSignWotsStore.steps
