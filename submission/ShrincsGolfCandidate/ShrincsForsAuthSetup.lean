import ShrincsGolfCandidate.ShrincsForsAuthEntry

/-! Stack setup and loop initialization for the thirteen-level FORS path. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthSetup
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776288)).set .x13 (.c 16) }

shrincs_block setup := pathRun {} ShrincsMachine.verifyImage 5180 40 5052 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5052) 16 16 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 5180 s _ _ _ _
    setup (by simp [setup.res, Oblig.holds])).1

/-- The loop starts at height one, with all thirteen levels remaining. -/
theorem loop_registers (s : MachineState) :
    let t := setup.res.toState s
    t.pc = 5180 ∧ t.getReg .x2 = 16776000 ∧
    t.getReg .x22 = 16 ∧ t.getReg .x23 = 1 ∧ t.getReg .x24 = 4294967296 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
    t.getReg .x14 = s.getReg .x14 := by
  repeat' constructor

shrincs_expr typeLeaf :=
  ((readMem {} ⟨none, 16776136⟩ setup.res.st.mem).getD (.c 0, [])).1

/-- The stack retains the authentication pointer and the hash-address record. -/
theorem saved_arguments (s : MachineState) :
    (setup.res.toState s).getMem 16776008#64 = s.getReg .x12 ∧
    (setup.res.toState s).getMem 16776120#64 = s.getReg .x15 ∧
    (setup.res.toState s).getMem 16776128#64 = s.getReg .x16 ∧
    ((setup.res.toState s).getMem 16776136#64).setWidth 32 = (s.getReg .x17).setWidth 32 ∧
    ((setup.res.toState s).getMem 16776136#64 >>> 32).setWidth 32 = (s.getReg .x7).setWidth 32 := by
  have h := Result.toState_getMem_of_read setup.res s
    (show readMem {} ⟨none, 16776136⟩ setup.res.st.mem = some (typeLeaf.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) typeLeaf) (by simp [Oblig.all])
  change (setup.res.toState s).getMem 16776136#64 = typeLeaf.res.eval s at h
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> rw [h] <;>
  · norm_num [typeLeaf.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
      StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
    all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
      interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem entry_eq (s : MachineState) (hp : s.pc = 5052)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x13 = 16) :
    entry.toState s 5052 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

theorem execute_setup (s : MachineState) (hp : s.pc = 5052)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x13 = 16) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 16) s =
      (fun r : Execution => r.charge 16 0) <$>
        execute ShrincsMachine.verifyImage fuel (setup.res.toState s) := by
  have h := (setup_steps s).execute fuel
  rw [entry_eq s hp hsp hl] at h
  exact h

/-- The leaf-hash return reaches the initialized loop in 24 ordinary cycles. -/
theorem execute_from_leaf (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 24)
      (ShrincsVerifyHashReturn.returned s a) =
      (fun r : Execution => r.charge 24 0) <$>
        execute ShrincsMachine.verifyImage fuel
          (setup.res.toState (ShrincsForsAuthEntry.callAuth.res.toState
            (ShrincsVerifyHashReturn.returned s a))) := by
  rw [show fuel + 24 = (fuel + 16) + 8 by omega,
    ShrincsForsAuthEntry.execute_call _ (by rfl)]
  rw [execute_setup _ (by rfl) (by rfl) (by rfl)]
  simp only [Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsForsAuthSetup

#print axioms ShrincsGolfCandidate.ShrincsForsAuthSetup.loop_registers
#print axioms ShrincsGolfCandidate.ShrincsForsAuthSetup.execute_setup

#print axioms ShrincsGolfCandidate.ShrincsForsAuthSetup.execute_from_leaf
