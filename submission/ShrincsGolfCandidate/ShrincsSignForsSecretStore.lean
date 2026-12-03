import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store a selected FORS secret and advance to the next signing tree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def entry (tree : Fin 8) : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776128)
  let regs := regs.set .x19 (.c (BitVec.ofNat 64 tree.val))
  let regs := regs.set .x21 (.c (BitVec.ofNat 64 (263+272*tree.val)))
  let regs := regs.set .x22 (.c 272)
  let regs := regs.set .x23 (.c 16)
  let regs := regs.set .x24 (.c 6)
  let regs := regs.set .x25 (.c 8)
  { SymState.init with regs := regs.set .x26 (.c (BitVec.ofNat 64 (272*tree.val))) }

def stop (tree : Fin 8) : Word := if tree.val < 7 then 5792 else 4840

def steps (tree : Fin 8) : Nat := if tree.val < 7 then 20 else 5
def cycles (tree : Fin 8) : Nat := if tree.val < 7 then 23 else 5

shrincs_block first := pathRun {} ShrincsMachine.signImage 5792 100 4820 (entry 0)

def frame (tree : Fin 8) : Result :=
  (pathRun {} ShrincsMachine.signImage (stop tree) 100 4820 (entry tree)).getD first.res

theorem computed (tree : Fin 8) :
    pathRun {} ShrincsMachine.signImage (stop tree) 100 4820 (entry tree) = some (frame tree) := by
  fin_cases tree <;> rfl

theorem frame_steps (tree : Fin 8) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree).toState s 4820)
      (steps tree) (cycles tree) ((frame tree).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop tree) s _ _ _ _
    (computed tree) ((Oblig.all_iff s (frame tree).st.obl).mp
      (by fin_cases tree <;> exact True.intro))).1
  have counts : (frame tree).steps = steps tree ∧ (frame tree).cycles = cycles tree := by
    fin_cases tree <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 8) (s : MachineState) :
    ((frame tree).toState s).pc = stop tree := by fin_cases tree <;> rfl

theorem next_counter (tree : Fin 8) (s : MachineState) :
    ((frame tree).toState s).getReg .x19 = BitVec.ofNat 64 (tree.val+1) := by
  fin_cases tree <;> rfl

theorem next_pointer (tree : Fin 8) (s : MachineState) :
    ((frame tree).toState s).getReg .x21 = BitVec.ofNat 64 (263+272*(tree.val+1)) := by
  fin_cases tree <;> rfl

theorem constants (tree : Fin 8) (s : MachineState) :
    ((frame tree).toState s).getReg .x2 = 16776128 ∧
    ((frame tree).toState s).getReg .x22 = 272 ∧
    ((frame tree).toState s).getReg .x23 = 16 ∧
    ((frame tree).toState s).getReg .x24 = 6 ∧
    ((frame tree).toState s).getReg .x25 = 8 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem next_arguments (tree : Fin 7) (s : MachineState) :
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x18 = 0 ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x20 = BitVec.ofNat 64 (263+272*(tree.val+1)) ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x26 = BitVec.ofNat 64 (272*(tree.val+1)) ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x12 = 0 ∧
    ((frame ⟨tree.val,by omega⟩).toState s).getReg .x1 = 4756 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsSecretStore
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretStore.frame_steps
