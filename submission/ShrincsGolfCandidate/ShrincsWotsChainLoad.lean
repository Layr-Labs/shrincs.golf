import ShrincsGolfCandidate.ShrincsWotsChecksumDigits

/-! Loading a WOTS signature node and its chain-start digit. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainLoad
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def entry (i : Fin 35) : SymState :=
  let regs := (RegFile.init.set .x2 (.c 16776288)).set .x22 (.c 16776344)
  { SymState.init with regs := regs.set .x19 (.c (BitVec.ofNat 64 i.val)) }
shrincs_block firstLoad := pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨0, by decide⟩)

-- Each case of `result` is executed once; `result` only looks the results up.
shrincs_block result_run_0 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨0, by decide⟩)
shrincs_block result_run_1 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨1, by decide⟩)
shrincs_block result_run_2 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨2, by decide⟩)
shrincs_block result_run_3 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨3, by decide⟩)
shrincs_block result_run_4 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨4, by decide⟩)
shrincs_block result_run_5 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨5, by decide⟩)
shrincs_block result_run_6 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨6, by decide⟩)
shrincs_block result_run_7 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨7, by decide⟩)
shrincs_block result_run_8 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨8, by decide⟩)
shrincs_block result_run_9 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨9, by decide⟩)
shrincs_block result_run_10 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨10, by decide⟩)
shrincs_block result_run_11 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨11, by decide⟩)
shrincs_block result_run_12 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨12, by decide⟩)
shrincs_block result_run_13 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨13, by decide⟩)
shrincs_block result_run_14 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨14, by decide⟩)
shrincs_block result_run_15 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨15, by decide⟩)
shrincs_block result_run_16 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨16, by decide⟩)
shrincs_block result_run_17 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨17, by decide⟩)
shrincs_block result_run_18 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨18, by decide⟩)
shrincs_block result_run_19 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨19, by decide⟩)
shrincs_block result_run_20 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨20, by decide⟩)
shrincs_block result_run_21 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨21, by decide⟩)
shrincs_block result_run_22 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨22, by decide⟩)
shrincs_block result_run_23 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨23, by decide⟩)
shrincs_block result_run_24 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨24, by decide⟩)
shrincs_block result_run_25 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨25, by decide⟩)
shrincs_block result_run_26 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨26, by decide⟩)
shrincs_block result_run_27 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨27, by decide⟩)
shrincs_block result_run_28 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨28, by decide⟩)
shrincs_block result_run_29 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨29, by decide⟩)
shrincs_block result_run_30 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨30, by decide⟩)
shrincs_block result_run_31 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨31, by decide⟩)
shrincs_block result_run_32 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨32, by decide⟩)
shrincs_block result_run_33 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨33, by decide⟩)
shrincs_block result_run_34 :=
  pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry ⟨34, by decide⟩)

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
  result_results.getD (i.val) firstLoad.res

theorem computed (i : Fin 35) :
    pathRun {} ShrincsMachine.verifyImage 5620 10 5588 (entry i) = some (result i) := by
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

theorem obligation_list (i : Fin 35) : (result i).st.obl =
    [.valid ⟨some (.reg .x27), BitVec.ofNat 64 (16*i.val+8)⟩ 8,
     .valid ⟨some (.reg .x27), BitVec.ofNat 64 (16*i.val)⟩ 8] := by
  fin_cases i <;> rfl

theorem obligations (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0) :
    (result i).obligs s := by
  change Oblig.all s (result i).st.obl
  rw [obligation_list]
  simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid,
    MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have hi := i.isLt
  norm_num only at *
  omega

theorem load_steps (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0) :
    Steps ShrincsMachine.verifyImage ((entry i).toState s 5588) 8 8 ((result i).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 5620 s _ _ _ _ (computed i)
    ((Oblig.all_iff s _).mp (obligations s i hb ha))).1
  have hn : (result i).steps = 8 ∧ (result i).cycles = 8 := by fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [hn.1, hn.2] at h
  exact h

theorem parameters (s : MachineState) (i : Fin 35) :
    ((result i).toState s).pc = 5620 ∧
    ((result i).toState s).getReg .x19 = BitVec.ofNat 64 i.val ∧
    ((result i).toState s).getReg .x21 = BitVec.ofNat 64 (16*i.val) ∧
    ((result i).toState s).getReg .x22 = 16776344 ∧
    ((result i).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem loaded_digit (s : MachineState) (i : Fin 35) :
    ((result i).toState s).getReg .x20 =
      (s.getByte (BitVec.ofNat 64 (16776344+i.val))).setWidth 64 := by
  fin_cases i <;> rfl

theorem prepared_digit_bound (s : MachineState) (i : Fin 35) :
    (((result i).toState (ShrincsWotsDecode.prepare.res.toState s)).getReg .x20).toNat ≤ 15 := by
  rw [loaded_digit]
  simp only [BitVec.toNat_setWidth]
  have h := ShrincsWotsChecksumDigits.all_digits_bound s i
  omega

end ShrincsGolfCandidate.ShrincsWotsChainLoad
#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoad.load_steps

#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoad.prepared_digit_bound
