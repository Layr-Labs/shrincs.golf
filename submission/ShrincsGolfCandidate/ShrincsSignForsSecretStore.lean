import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store a selected FORS secret and advance to the next signing tree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def entry (tree : Fin 10) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776128)
  let regs := regs.set .x19 (.c (BitVec.ofNat 64 tree.val))
  let regs := regs.set .x21 (.c (BitVec.ofNat 64 (263+224*tree.val)))
  let regs := regs.set .x22 (.c 224)
  let regs := regs.set .x23 (.c 13)
  let regs := regs.set .x24 (.c 6)
  let regs := regs.set .x25 (.c 10)
  { SymState.init with regs := regs.set .x26 (.c (BitVec.ofNat 64 (224*tree.val))) }

def stop (tree : Fin 10) : Word := if tree.val < 9 then 7268 else 5780

def steps (tree : Fin 10) : Nat := if tree.val < 9 then 49 else 33
def cycles (tree : Fin 10) : Nat := if tree.val < 9 then 52 else 33

shrincs_block first := pathRun {} ShrincsMachine.signImage 7268 100 5648 (entry 0)

-- Each case of `frame` is executed once; `frame` only looks the results up.
shrincs_block frame_run_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 100 5648 (entry ⟨0, by decide⟩)
shrincs_block frame_run_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 100 5648 (entry ⟨1, by decide⟩)
shrincs_block frame_run_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 100 5648 (entry ⟨2, by decide⟩)
shrincs_block frame_run_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 100 5648 (entry ⟨3, by decide⟩)
shrincs_block frame_run_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 100 5648 (entry ⟨4, by decide⟩)
shrincs_block frame_run_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 100 5648 (entry ⟨5, by decide⟩)
shrincs_block frame_run_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 100 5648 (entry ⟨6, by decide⟩)
shrincs_block frame_run_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 100 5648 (entry ⟨7, by decide⟩)
shrincs_block frame_run_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 100 5648 (entry ⟨8, by decide⟩)
shrincs_block frame_run_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 100 5648 (entry ⟨9, by decide⟩)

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
    pathRun {} ShrincsMachine.signImage (stop tree) 100 5648 (entry tree) = some (frame tree) := by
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
    Steps ShrincsMachine.signImage ((entry tree).toState s 5648)
      (steps tree) (cycles tree) ((frame tree).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop tree) s _ _ _ _
    (computed tree) ((Oblig.all_iff s (frame tree).st.obl).mp
      (by fin_cases tree <;> exact True.intro))).1
  have counts : (frame tree).steps = steps tree ∧ (frame tree).cycles = cycles tree := by
    fin_cases tree <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).pc = stop tree := by fin_cases tree <;> rfl

theorem next_counter (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).getReg .x19 = BitVec.ofNat 64 (tree.val+1) := by
  fin_cases tree <;> rfl

theorem next_pointer (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).getReg .x21 = BitVec.ofNat 64 (263+224*(tree.val+1)) := by
  fin_cases tree <;> rfl

theorem constants (tree : Fin 10) (s : MachineState) :
    ((frame tree).toState s).getReg .x2 = 16776128 ∧
    ((frame tree).toState s).getReg .x22 = 224 ∧
    ((frame tree).toState s).getReg .x23 = 13 ∧
    ((frame tree).toState s).getReg .x24 = 6 ∧
    ((frame tree).toState s).getReg .x25 = 10 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem next_arguments (tree : Fin 9) (s : MachineState) :
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x18 = 0 ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x20 = BitVec.ofNat 64 (263+224*(tree.val+1)) ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x26 = BitVec.ofNat 64 (224*(tree.val+1)) ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x12 = 0 ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x1 = 5468 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsSecretStore
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretStore.frame_steps
