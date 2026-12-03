import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store each recovered FORS root and advance its counters. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def entry (tree : Fin 10) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776128)
  let regs := regs.set .x18 (.c (BitVec.ofNat 64 (240+224*tree.val)))
  let regs := regs.set .x20 (.c (BitVec.ofNat 64 (8192*tree.val)))
  let regs := regs.set .x21 (.c (BitVec.ofNat 64 (4*tree.val)))
  let regs := regs.set .x22 (.c (BitVec.ofNat 64 (16776431+16*tree.val)))
  let regs := regs.set .x23 (.c 16776208)
  let regs := regs.set .x24 (.c 3)
  let regs := regs.set .x25 (.c 8192)
  { SymState.init with regs := regs.set .x26 (.c 40) }

def stop (tree : Fin 10) : Word := if tree.val < 9 then 5812 else 6048

shrincs_block first := pathRun {} ShrincsMachine.signImage 5812 40 5908 (entry 0)

-- Each case of `frame` is executed once; `frame` only looks the results up.
shrincs_block frame_run_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 40 5908 (entry ⟨0, by decide⟩)
shrincs_block frame_run_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 40 5908 (entry ⟨1, by decide⟩)
shrincs_block frame_run_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 40 5908 (entry ⟨2, by decide⟩)
shrincs_block frame_run_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 40 5908 (entry ⟨3, by decide⟩)
shrincs_block frame_run_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 40 5908 (entry ⟨4, by decide⟩)
shrincs_block frame_run_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 40 5908 (entry ⟨5, by decide⟩)
shrincs_block frame_run_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 40 5908 (entry ⟨6, by decide⟩)
shrincs_block frame_run_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 40 5908 (entry ⟨7, by decide⟩)
shrincs_block frame_run_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 40 5908 (entry ⟨8, by decide⟩)
shrincs_block frame_run_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 40 5908 (entry ⟨9, by decide⟩)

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
  frame_run_9.res]

def frame (tree : Fin 10) : Result :=
  frame_results.getD (tree.val) first.res

theorem computed (tree : Fin 10) :
    pathRun {} ShrincsMachine.signImage (stop tree) 40 5908 (entry tree) = some (frame tree) := by
  fin_cases tree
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

theorem frame_steps (tree : Fin 10) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree).toState s 5908) 35 35 ((frame tree).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop tree) s _ _ _ _ (computed tree)
    ((Oblig.all_iff s (frame tree).st.obl).mp (by fin_cases tree <;> exact True.intro))).1
  have counts : (frame tree).steps = 35 ∧ (frame tree).cycles = 35 := by
    fin_cases tree <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 10) (s : MachineState) : ((frame tree).toState s).pc = stop tree := by
  fin_cases tree <;> rfl

theorem next_counters (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).getReg .x18 = BitVec.ofNat 64 (240+224*(tree.val+1)) ∧
    ((frame tree).toState s).getReg .x20 = BitVec.ofNat 64 (8192*(tree.val+1)) ∧
    ((frame tree).toState s).getReg .x21 = BitVec.ofNat 64 (4*(tree.val+1)) ∧
    ((frame tree).toState s).getReg .x22 = BitVec.ofNat 64 (16776431+16*(tree.val+1)) := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem constants (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).getReg .x2 = 16776128 ∧
    ((frame tree).toState s).getReg .x23 = 16776208 ∧
    ((frame tree).toState s).getReg .x24 = 3 ∧
    ((frame tree).toState s).getReg .x25 = 8192 ∧
    ((frame tree).toState s).getReg .x26 = 40 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsRecoveryStore
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryStore.frame_steps
