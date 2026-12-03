import ShrincsGolfCandidate.ShrincsSignEntry

/-! Stack setup and loop initialization for the thirteen-level FORS path. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthSetup
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776128)).set .x13 (.c 16) }

shrincs_block setup := pathRun {} ShrincsMachine.signImage 6940 40 6788 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 6788) 35 35 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 6940 s _ _ _ _
    setup (by simp [setup.res, Oblig.holds])).1

/-- The loop starts at height one, with all thirteen levels remaining. -/
theorem loop_registers (s : MachineState) :
    let t := setup.res.toState s
    t.pc = 6940 ∧ t.getReg .x2 = 16775840 ∧
    t.getReg .x22 = 16 ∧ t.getReg .x23 = 1 ∧ t.getReg .x24 = 4294967296 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
    t.getReg .x14 = s.getReg .x14 := by
  repeat' constructor

shrincs_expr typeLeaf :=
  ((readMem {} ⟨none, 16775976⟩ setup.res.st.mem).getD (.c 0, [])).1

theorem saved_arguments (s : MachineState) :
    (setup.res.toState s).getMem 16775848#64 = s.getReg .x12 ∧
    (setup.res.toState s).getMem 16775960#64 = s.getReg .x15 ∧
    (setup.res.toState s).getMem 16775968#64 = s.getReg .x16 ∧
    ((setup.res.toState s).getMem 16775976#64).setWidth 32 = (s.getReg .x17).setWidth 32 ∧
    ((setup.res.toState s).getMem 16775976#64 >>> 32).setWidth 32 = (s.getReg .x7).setWidth 32 := by
  have h := Result.toState_getMem_of_read setup.res s
    (show readMem {} ⟨none, 16775976⟩ setup.res.st.mem = some (typeLeaf.res, []) from
      congrArg (fun e => some (e, ([] : List Oblig))) typeLeaf) (by simp [Oblig.all])
  change (setup.res.toState s).getMem 16775976#64 = typeLeaf.res.eval s at h
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> rw [h] <;>
  · norm_num [typeLeaf.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
      StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
    all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
      interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem entry_eq (s : MachineState) (hp : s.pc = 6788)
    (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x13 = 16) :
    entry.toState s 6788 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

theorem execute_setup (s : MachineState) (hp : s.pc = 6788)
    (hsp : s.getReg .x2 = 16776128) (hl : s.getReg .x13 = 16) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 35) s =
      (fun r : Execution => r.charge 35 0) <$>
        execute ShrincsMachine.signImage fuel (setup.res.toState s) := by
  have h := (setup_steps s).execute fuel
  rw [entry_eq s hp hsp hl] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignAuthSetup

#print axioms ShrincsGolfCandidate.ShrincsSignAuthSetup.loop_registers
#print axioms ShrincsGolfCandidate.ShrincsSignAuthSetup.execute_setup

