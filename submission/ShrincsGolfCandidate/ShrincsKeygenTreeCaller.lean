import ShrincsGolfCandidate.ShrincsKeygenPairCaller

/-! Caller restoration for the complete recursive key-generation tree. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenLeafCaller (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def nodeStack (n : Nat) : Nat := 16770720 + 720*n

def run (hash : Hash) : Nat → MachineState → MachineState
  | 0, s => ShrincsKeygenLeafExecution.result hash s
  | n+1, s =>
    if h : n < 9 then
      let height : Fin 9 := ⟨n,h⟩
      let left := run hash n ((ShrincsKeygenDescent.left height).toState s)
      let right := run hash n ((ShrincsKeygenRightCall.result height).toState left)
      ShrincsKeygenPairExecution.result hash height right
    else s

structure Restores (n : Nat) (s t : MachineState) : Prop where
  registers : ∀ i : Fin 9, t.getReg (savedReg i) = s.getReg (savedReg i)
  pc : t.pc = s.getReg .x1 &&& 18446744073709551614#64
  sp : t.getReg .x2 = BitVec.ofNat 64 (nodeStack n)
  memory : ∀ addr : Word, nodeStack n ≤ addr.toNat → t.getMem addr = s.getMem addr

theorem restores_zero (hash : Hash) (s : MachineState) : Restores 0 s (run hash 0 s) := by
  refine ⟨ShrincsKeygenLeafCaller.restored_register hash s,
    ShrincsKeygenLeafCaller.return_pc hash s, ?_, ?_⟩
  · exact ShrincsKeygenLeafCaller.return_stack hash s
  · exact ShrincsKeygenLeafMemory.ancestor_memory hash s

theorem slot_bound (height : Fin 9) (i : Fin 9) :
    nodeStack height.val ≤
      (BitVec.ofNat 64 (ShrincsKeygenPairHelper.stack height+648+8*i.val)).toNat := by
  fin_cases height <;> fin_cases i <;> decide

theorem frame_end (height : Fin 9) :
    ShrincsKeygenPairHelper.stack height+720 = nodeStack (height.val+1) := by
  simp [ShrincsKeygenPairHelper.stack, nodeStack, Nat.mul_add, Nat.add_assoc]

theorem children_memory (height : Fin 9) (s left right : MachineState)
    (hl : Restores height.val ((ShrincsKeygenDescent.left height).toState s) left)
    (hr : Restores height.val ((ShrincsKeygenRightCall.result height).toState left) right)
    (addr : Word) (ha : nodeStack height.val ≤ addr.toNat) :
    right.getMem addr = ((ShrincsKeygenDescent.left height).toState s).getMem addr := by
  rw [hr.memory addr ha, ShrincsKeygenRightCall.memory_preserved, hl.memory addr ha]

theorem restores_parent (height : Fin 9) (hash : Hash) (s left right : MachineState)
    (hl : Restores height.val ((ShrincsKeygenDescent.left height).toState s) left)
    (hr : Restores height.val ((ShrincsKeygenRightCall.result height).toState left) right) :
    Restores (height.val+1) s (ShrincsKeygenPairExecution.result hash height right) := by
  have slots (i : Fin 9) :
      right.getMem (BitVec.ofNat 64 (ShrincsKeygenPairHelper.stack height+648+8*i.val)) =
        s.getReg (savedReg i) := by
    rw [children_memory height s left right hl hr _ (slot_bound height i),
      ShrincsKeygenPairCaller.descent_saved]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [ShrincsKeygenPairCaller.restored_register, slots]
  · rw [ShrincsKeygenPairCaller.return_pc]
    have h := slots ⟨8, by decide⟩
    change right.getMem (BitVec.ofNat 64 (ShrincsKeygenPairHelper.stack height+648+64)) =
      s.getReg .x1 at h
    rw [Nat.add_assoc] at h
    exact congrArg (fun w : Word => w &&& 18446744073709551614#64) h
  · rw [ShrincsKeygenPairCaller.return_stack, frame_end]
  · intro addr ha
    have hb : nodeStack height.val ≤ addr.toNat := by
      unfold nodeStack at *
      omega
    have hc : ShrincsKeygenPairHelper.stack height+720 ≤ addr.toNat := by
      rwa [frame_end]
    rw [ShrincsKeygenPairMemory.result_saved hash height right addr (by omega),
      children_memory height s left right hl hr addr hb,
      ShrincsKeygenPairCaller.descent_ancestor_memory s height addr hc]

theorem restores (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    Restores n s (run hash n s) := by
  induction n generalizing s with
  | zero => exact restores_zero hash s
  | succ n ih =>
    have h : n < 9 := by omega
    rw [run, dif_pos h]
    exact restores_parent ⟨n,h⟩ hash s _ _ (ih (by omega) _) (ih (by omega) _)

end ShrincsGolfCandidate.ShrincsKeygenTreeCaller
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeCaller.restores
