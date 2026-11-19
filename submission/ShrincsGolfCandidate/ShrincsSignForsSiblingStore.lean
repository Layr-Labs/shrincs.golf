import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store a FORS authentication node and advance the signing height loop. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def pointer (tree : Fin 10) (height : Fin 13) : Nat := 263+224*tree.val+16*height.val

def entry (tree : Fin 10) (height : Fin 13) : SymState :=
  let regs := RegFile.init.set .x18 (.c (BitVec.ofNat 64 height.val))
  let regs := regs.set .x20 (.c (BitVec.ofNat 64 (pointer tree height)))
  { SymState.init with regs := regs.set .x23 (.c 13) }

def stop (height : Fin 13) : Word := if height.val < 12 then 7268 else 5600

def count (height : Fin 13) : Nat := if height.val < 12 then 40 else 33

shrincs_block first := pathRun {} ShrincsMachine.signImage 7268 60 5468 (entry 0 0)

def frame (tree : Fin 10) (height : Fin 13) : Result :=
  (pathRun {} ShrincsMachine.signImage (stop height) 60 5468 (entry tree height)).getD first.res

theorem computed (tree : Fin 10) (height : Fin 13) :
    pathRun {} ShrincsMachine.signImage (stop height) 60 5468 (entry tree height) =
      some (frame tree height) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem steps (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree height).toState s 5468)
      (count height) (count height) ((frame tree height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop height) s _ _ _ _
    (computed tree height) ((Oblig.all_iff s (frame tree height).st.obl).mp
      (by fin_cases tree <;> fin_cases height <;> exact True.intro))).1
  have counts : (frame tree height).steps = count height ∧
      (frame tree height).cycles = count height := by
    fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).pc = stop height := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_height (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x18 = BitVec.ofNat 64 (height.val+1) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_pointer (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x20 = BitVec.ofNat 64 (pointer tree height+16) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem stack (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_arguments (tree : Fin 10) (height : Fin 12) (s : MachineState) :
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x12 = BitVec.ofNat 64 (height.val+1) ∧
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x1 = 5468 := by
  fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩

theorem limit (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x23 = 13 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem return_address (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hr : s.getReg .x1 = 5468) :
    ((frame tree height).toState s).getReg .x1 = 5468 := by
  fin_cases tree <;> fin_cases height <;> first | rfl | exact hr

theorem entry_eq (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hp : s.pc = 5468) (hc : s.getReg .x18 = BitVec.ofNat 64 height.val)
    (hi : s.getReg .x20 = BitVec.ofNat 64 (pointer tree height))
    (hl : s.getReg .x23 = 13) :
    (entry tree height).toState s 5468 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact hi.symm | exact hl.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignForsSiblingStore
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingStore.steps
