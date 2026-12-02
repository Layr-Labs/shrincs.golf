import ShrincsGolfCandidate.ShrincsForsControl

/-! The byte stores that append a recovered FORS root to the roots buffer. -/
namespace ShrincsGolfCandidate.ShrincsForsRootStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The source state's x22 denotes the aligned start of the destination node. -/
def entry : SymState := { SymState.init with
  regs := RegFile.init.set .x22 (.bin .add (.reg .x22) (.c 7)) }
shrincs_block storeRoot := pathRun {} ShrincsMachine.verifyImage 5132 40 5012 entry

theorem store_steps (s : MachineState) (h : storeRoot.res.obligs s) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5012) 30 30 (storeRoot.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5132 s _ _ _ _ storeRoot ((Oblig.all_iff s _).mp h)).1

shrincs_expr lowWord :=
  ((readMem {} ⟨some (.reg .x22), 0⟩ storeRoot.res.st.mem).getD (.c 0, [])).1
shrincs_expr highWord :=
  ((readMem {} ⟨some (.reg .x22), 8⟩ storeRoot.res.st.mem).getD (.c 0, [])).1

theorem stored_low (s : MachineState) :
    (storeRoot.res.toState s).getMem (s.getReg .x22) = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read storeRoot.res s
    (show readMem {} ⟨some (.reg .x22), 0⟩ storeRoot.res.st.mem = some (lowWord.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) lowWord) (by simp [Oblig.all])
  change (storeRoot.res.toState s).getMem (s.getReg .x22 + 0#64) = lowWord.res.eval s at h
  rw [BitVec.add_zero] at h
  rw [h]
  norm_num [lowWord.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

theorem stored_high (s : MachineState) :
    (storeRoot.res.toState s).getMem (s.getReg .x22 + 8) = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read storeRoot.res s
    (show readMem {} ⟨some (.reg .x22), 8⟩ storeRoot.res.st.mem = some (highWord.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) highWord) (by simp [Oblig.all])
  change (storeRoot.res.toState s).getMem (s.getReg .x22 + 8) = highWord.res.eval s at h
  rw [h]
  norm_num [highWord.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  all_goals
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

theorem obligations (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776424+16*i.val)) : storeRoot.res.obligs s := by
  fin_cases i <;>
    simp [Result.obligs, storeRoot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, hi, accessValid, rangeValid, MEMORY_BYTES]

theorem execute_store (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776424+16*i.val)) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+30) (entry.toState s 5012) =
      (fun r : Execution => r.charge 30 0) <$>
        execute ShrincsMachine.verifyImage fuel (storeRoot.res.toState s) :=
  (store_steps s (obligations s i hi)).execute fuel

end ShrincsGolfCandidate.ShrincsForsRootStore
#print axioms ShrincsGolfCandidate.ShrincsForsRootStore.stored_low
#print axioms ShrincsGolfCandidate.ShrincsForsRootStore.stored_high

#print axioms ShrincsGolfCandidate.ShrincsForsRootStore.execute_store
