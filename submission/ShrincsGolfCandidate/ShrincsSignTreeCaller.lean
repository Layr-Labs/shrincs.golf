import ShrincsGolfCandidate.ShrincsSignLeafCaller
import ShrincsGolfCandidate.ShrincsSignDescentMemory
import ShrincsGolfCandidate.ShrincsSignXmssRightCall

/-! Caller restoration through the complete recursive signing XMSS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignTreeCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignXmssEpilogue (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def nodeStack (depth : Fin 10) : Nat := stack depth+720

def childDepth (depth : Fin 10) (hd : depth.val < 9) : Fin 10 := ⟨depth.val+1, by omega⟩

def run (hash : Hash) : Nat → Fin 10 → MachineState → MachineState
  | 0, depth, s => ShrincsSignLeafExecution.result hash depth s
  | n+1, depth, s =>
    if h : n < 9 ∧ depth.val < 9 then
      let left := run hash n (childDepth depth h.2) ((ShrincsSignXmssDescent.left depth ⟨n,h.1⟩).toState s)
      let right := run hash n (childDepth depth h.2) (ShrincsSignXmssRightCall.callRight.res.toState left)
      ShrincsSignPairExecution.result hash depth right
    else s

structure Restores (depth : Fin 10) (s t : MachineState) : Prop where
  registers : ∀ i : Fin 10, t.getReg (savedReg i) = s.getReg (savedReg i)
  pc : t.pc = s.getReg .x1 &&& 18446744073709551614#64
  sp : t.getReg .x2 = BitVec.ofNat 64 (nodeStack depth)
  memory : ∀ addr : Word, nodeStack depth ≤ addr.toNat → t.getMem addr = s.getMem addr

theorem restores_zero (hash : Hash) (depth : Fin 10) (s : MachineState) :
    Restores depth s (run hash 0 depth s) :=
  ⟨ShrincsSignLeafCaller.restored_register hash depth s,
    ShrincsSignLeafCaller.return_pc hash depth s,
    ShrincsSignLeafCaller.return_stack hash depth s,
    ShrincsSignLeafMemory.ancestor hash depth s⟩

theorem child_stack (depth : Fin 10) (hd : depth.val < 9) :
    nodeStack (childDepth depth hd) = stack depth := by
  simp only [nodeStack, stack, childDepth]
  omega

theorem slot_bound (depth : Fin 10) (i : Fin 10) :
    stack depth ≤ (BitVec.ofNat 64 (stack depth+640+8*i.val)).toNat := by
  fin_cases depth <;> fin_cases i <;> decide

theorem children_memory (depth : Fin 10) (height : Fin 9) (hd : depth.val < 9)
    (s left right : MachineState)
    (hl : Restores (childDepth depth hd) ((ShrincsSignXmssDescent.left depth height).toState s) left)
    (hr : Restores (childDepth depth hd) (ShrincsSignXmssRightCall.callRight.res.toState left) right)
    (addr : Word) (ha : stack depth ≤ addr.toNat) :
    right.getMem addr = ((ShrincsSignXmssDescent.left depth height).toState s).getMem addr := by
  have hc : nodeStack (childDepth depth hd) ≤ addr.toNat := by rwa [child_stack]
  rw [hr.memory addr hc, ShrincsSignXmssRightCall.memory_preserved, hl.memory addr hc]

theorem restores_parent (depth : Fin 10) (height : Fin 9) (hd : depth.val < 9)
    (hash : Hash) (s left right : MachineState)
    (hl : Restores (childDepth depth hd) ((ShrincsSignXmssDescent.left depth height).toState s) left)
    (hr : Restores (childDepth depth hd) (ShrincsSignXmssRightCall.callRight.res.toState left) right) :
    Restores depth s (ShrincsSignPairExecution.result hash depth right) := by
  have slots (i : Fin 10) :
      right.getMem (BitVec.ofNat 64 (stack depth+640+8*i.val)) = s.getReg (savedReg i) := by
    rw [children_memory depth height hd s left right hl hr _ (slot_bound depth i),
      ShrincsSignDescentMemory.saved]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (ShrincsSignPairCaller.restored_register hash depth right i).trans (slots i)
  · have h : right.getMem (BitVec.ofNat 64 (stack depth+712)) = s.getReg .x1 := by
      simpa only [savedReg, Nat.add_assoc] using slots ⟨9,by decide⟩
    exact (ShrincsSignPairCaller.return_pc hash depth right).trans
      (congrArg (fun w : Word => w &&& 18446744073709551614#64) h)
  · exact ShrincsSignPairCaller.return_stack hash depth right
  · intro addr ha
    have hc : stack depth+720 ≤ addr.toNat := ha
    rw [ShrincsSignPairMemory.result_saved hash depth right addr (by omega),
      children_memory depth height hd s left right hl hr addr (by omega),
      ShrincsSignMemoryFrames.descent depth height s addr hc]

theorem restores (hash : Hash) (n : Nat) (depth : Fin 10) (hn : depth.val+n ≤ 9) (s : MachineState) :
    Restores depth s (run hash n depth s) := by
  induction n generalizing depth s with
  | zero => exact restores_zero hash depth s
  | succ n ih =>
    have h : n < 9 ∧ depth.val < 9 := by omega
    rw [run, dif_pos h]
    exact restores_parent depth ⟨n,h.1⟩ h.2 hash s _ _
      (ih (childDepth depth h.2) (by simp only [childDepth]; omega) _)
      (ih (childDepth depth h.2) (by simp only [childDepth]; omega) _)

end ShrincsGolfCandidate.ShrincsSignTreeCaller
#print axioms ShrincsGolfCandidate.ShrincsSignTreeCaller.restores
