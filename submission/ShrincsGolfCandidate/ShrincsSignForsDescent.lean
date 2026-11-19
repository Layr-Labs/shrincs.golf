import ShrincsGolfCandidate.ShrincsSignEntry

/-! Recursive FORS dispatch in the signing image at every reachable stack depth. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDescent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def nodeStack (depth : Fin 13) : Nat := 16776128-208*depth.val

def entry (depth height : Fin 13) : SymState :=
  let regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (nodeStack depth)))
  { SymState.init with regs := regs.set .x12 (.c (BitVec.ofNat 64 height.val)) }

shrincs_block firstPrologue := pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry 0 0)
def prologue (depth height : Fin 13) : Result :=
  (pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry depth height)).getD firstPrologue.res

theorem prologue_computed (depth height : Fin 13) :
    pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry depth height) =
      some (prologue depth height) := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem prologue_steps (s : MachineState) (depth height : Fin 13) :
    Steps ShrincsMachine.signImage ((entry depth height).toState s 7268) 13 13
      ((prologue depth height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 7320 s _ _ _ _
    (prologue_computed depth height) ((Oblig.all_iff s (prologue depth height).st.obl).mp
      (by fin_cases depth <;> fin_cases height <;> exact True.intro))).1
  have counts : (prologue depth height).steps = 13 ∧ (prologue depth height).cycles = 13 := by
    fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

shrincs_block firstLeft := pathRun {} ShrincsMachine.signImage 7268 20 7320 (prologue 0 1).st

def left (depth : Fin 13) (height : Fin 12) : Result :=
  (pathRun {} ShrincsMachine.signImage 7268 20 7320
    (prologue depth ⟨height.val+1,by omega⟩).st).getD firstLeft.res

theorem left_computed (depth : Fin 13) (height : Fin 12) :
    pathRun {} ShrincsMachine.signImage 7268 20 7320
      (prologue depth ⟨height.val+1,by omega⟩).st = some (left depth height) := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem left_steps (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    Steps ShrincsMachine.signImage ((prologue depth ⟨height.val+1,by omega⟩).toState s)
      10 10 ((left depth height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 7268 s _ _ _ _
    (left_computed depth height) ((Oblig.all_iff s (left depth height).st.obl).mp
      (by fin_cases depth <;> fin_cases height <;> exact True.intro))).1
  have counts : (left depth height).steps = 10 ∧ (left depth height).cycles = 10 := by
    fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  have hp : (prologue depth ⟨height.val+1,by omega⟩).pc = .c 7320 := by
    fin_cases depth <;> fin_cases height <;> rfl
  simpa only [Result.toState, hp, E.eval] using h.of_eq counts.1 counts.2

theorem descent_steps (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    Steps ShrincsMachine.signImage ((entry depth ⟨height.val+1,by omega⟩).toState s 7268)
      23 23 ((left depth height).toState s) :=
  (prologue_steps s depth ⟨height.val+1,by omega⟩).trans (left_steps s depth height)

theorem child_arguments (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    ((left depth height).toState s).pc = 7268 ∧
    ((left depth height).toState s).getReg .x10 = s.getReg .x10 ∧
    ((left depth height).toState s).getReg .x11 = s.getReg .x11 ∧
    ((left depth height).toState s).getReg .x12 = BitVec.ofNat 64 height.val ∧
    ((left depth height).toState s).getReg .x13 = ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 ∧
    ((left depth height).toState s).getReg .x2 = BitVec.ofNat 64 (nodeStack depth-208) ∧
    ((left depth height).toState s).getReg .x1 = 7360 ∧
    ((left depth height).toState s).getReg .x20 = BitVec.ofNat 64 height.val := by
  fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsDescent
#print axioms ShrincsGolfCandidate.ShrincsSignForsDescent.descent_steps
