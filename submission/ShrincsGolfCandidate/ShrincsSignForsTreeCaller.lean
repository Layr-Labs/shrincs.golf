import ShrincsGolfCandidate.ShrincsSignForsLeaf
import ShrincsGolfCandidate.ShrincsSignForsPairCaller
import ShrincsGolfCandidate.ShrincsSignForsDescentMemory
import ShrincsGolfCandidate.ShrincsSignForsRightCall
import ShrincsGolfCandidate.ShrincsSignForsDescentRegisters

/-! Caller restoration through the complete recursive signing FORS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack savedReg)
open ShrincsSignForsPairCaller (passthroughReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def nodeStack (depth : Fin 13) : Nat := stack depth+208

def childDepth (depth : Fin 13) (hd : depth.val < 12) : Fin 13 := ⟨depth.val+1, by omega⟩

def run (hash : Hash) : Nat → Fin 13 → MachineState → MachineState
  | 0, depth, s => ShrincsSignForsLeaf.result hash depth s
  | n+1, depth, s =>
    if h : n < 12 ∧ depth.val < 12 then
      let left := run hash n (childDepth depth h.2) ((ShrincsSignForsDescent.left depth ⟨n,h.1⟩).toState s)
      let right := run hash n (childDepth depth h.2) (ShrincsSignForsRightCall.callRight.res.toState left)
      ShrincsSignForsPair.result hash depth right
    else s

structure Restores (depth : Fin 13) (s t : MachineState) : Prop where
  registers : ∀ i : Fin 9, t.getReg (savedReg i) = s.getReg (savedReg i)
  pc : t.pc = s.getReg .x1 &&& 18446744073709551614#64
  sp : t.getReg .x2 = BitVec.ofNat 64 (nodeStack depth)
  memory : ∀ addr : Word, nodeStack depth ≤ addr.toNat → t.getMem addr = s.getMem addr
  untouched : ∀ i : Fin 4, t.getReg (passthroughReg i) = s.getReg (passthroughReg i)

theorem restores_zero (hash : Hash) (depth : Fin 13) (s : MachineState) :
    Restores depth s (run hash 0 depth s) :=
  ⟨ShrincsSignForsLeaf.restored_register hash depth s,
    ShrincsSignForsLeaf.return_pc hash depth s,
    ShrincsSignForsLeaf.return_stack hash depth s,
    ShrincsSignForsMemory.ancestor hash depth s,
    ShrincsSignForsPairCaller.leaf_untouched hash depth s⟩

theorem child_stack (depth : Fin 13) (hd : depth.val < 12) :
    nodeStack (childDepth depth hd) = stack depth := by
  simp only [nodeStack, stack, childDepth]
  omega

theorem slot_bound (depth : Fin 13) (i : Fin 9) :
    stack depth ≤ (BitVec.ofNat 64 (stack depth+136+8*i.val)).toNat := by
  fin_cases depth <;> fin_cases i <;> decide

theorem children_memory (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (s left right : MachineState)
    (hl : Restores (childDepth depth hd) ((ShrincsSignForsDescent.left depth height).toState s) left)
    (hr : Restores (childDepth depth hd) (ShrincsSignForsRightCall.callRight.res.toState left) right)
    (addr : Word) (ha : stack depth ≤ addr.toNat) :
    right.getMem addr = ((ShrincsSignForsDescent.left depth height).toState s).getMem addr := by
  have hc : nodeStack (childDepth depth hd) ≤ addr.toNat := by rwa [child_stack]
  rw [hr.memory addr hc, ShrincsSignForsRightCall.memory_preserved, hl.memory addr hc]

theorem left_untouched (depth : Fin 13) (height : Fin 12) (s : MachineState) (i : Fin 4) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg (passthroughReg i) =
      s.getReg (passthroughReg i) :=
  ShrincsSignForsDescentRegisters.preserved depth height s i

theorem right_untouched (s : MachineState) (i : Fin 4) :
    (ShrincsSignForsRightCall.callRight.res.toState s).getReg (passthroughReg i) =
      s.getReg (passthroughReg i) := by
  fin_cases i <;> rfl

theorem restores_parent (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (hash : Hash) (s left right : MachineState)
    (hl : Restores (childDepth depth hd) ((ShrincsSignForsDescent.left depth height).toState s) left)
    (hr : Restores (childDepth depth hd) (ShrincsSignForsRightCall.callRight.res.toState left) right) :
    Restores depth s (ShrincsSignForsPair.result hash depth right) := by
  have slots (i : Fin 9) :
      right.getMem (BitVec.ofNat 64 (stack depth+136+8*i.val)) = s.getReg (savedReg i) := by
    rw [children_memory depth height hd s left right hl hr _ (slot_bound depth i),
      ShrincsSignForsDescentMemory.saved]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ShrincsSignForsPairCaller.restored_register hash depth right i).trans (slots i)
  · have h : right.getMem (BitVec.ofNat 64 (stack depth+200)) = s.getReg .x1 := by
      simpa only [savedReg, Nat.add_assoc] using slots ⟨8,by decide⟩
    exact (ShrincsSignForsPairCaller.return_pc hash depth right).trans
      (congrArg (fun w : Word => w &&& 18446744073709551614#64) h)
  · exact ShrincsSignForsPairCaller.return_stack hash depth right
  · intro addr ha
    have hc : stack depth+208 ≤ addr.toNat := ha
    rw [ShrincsSignForsPairCaller.result_saved hash depth right addr (by omega),
      children_memory depth height hd s left right hl hr addr (by omega),
      ShrincsSignForsDescentMemory.ancestor depth height s addr hc]
  · intro i
    rw [ShrincsSignForsPairCaller.untouched, hr.untouched, right_untouched,
      hl.untouched, left_untouched]

theorem restores (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12) (s : MachineState) :
    Restores depth s (run hash n depth s) := by
  induction n generalizing depth s with
  | zero => exact restores_zero hash depth s
  | succ n ih =>
    have h : n < 12 ∧ depth.val < 12 := by omega
    rw [run, dif_pos h]
    exact restores_parent depth ⟨n,h.1⟩ h.2 hash s _ _
      (ih (childDepth depth h.2) (by simp only [childDepth]; omega) _)
      (ih (childDepth depth h.2) (by simp only [childDepth]; omega) _)

end ShrincsGolfCandidate.ShrincsSignForsTreeCaller
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeCaller.restores
