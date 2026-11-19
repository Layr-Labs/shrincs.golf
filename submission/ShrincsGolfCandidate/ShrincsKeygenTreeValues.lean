import ShrincsGolfCandidate.ShrincsKeygenTreeInput
import ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints
/-! Seed, address, and child-value preservation during recursive key generation. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenWotsEndpoints (seed)
open ShrincsKeygenTreeCaller (run)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def node (s : MachineState) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)
def leftState (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  run hash height.val ((ShrincsKeygenDescent.left height).toState s)
def rightEntry (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  (ShrincsKeygenRightCall.result height).toState (leftState hash height s)
def rightState (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  run hash height.val (rightEntry hash height s)

theorem tree_seed (hash : Hash) (n : Nat) (s : MachineState) : seed (run hash n s) = seed s := by
  unfold seed
  rw [ShrincsKeygenTreeInput.tree_input hash n s 136#64 (by decide),
    ShrincsKeygenTreeInput.tree_input hash n s 128#64 (by decide)]

theorem descent_seed (height : Fin 9) (s : MachineState) :
    seed ((ShrincsKeygenDescent.left height).toState s) = seed s := by
  unfold seed
  rw [ShrincsKeygenTreeInput.descent_input height s 136#64 (by decide),
    ShrincsKeygenTreeInput.descent_input height s 128#64 (by decide)]

theorem right_seed (hash : Hash) (height : Fin 9) (s : MachineState) :
    seed (rightEntry hash height s) = seed s := by
  have hc (t : MachineState) : seed ((ShrincsKeygenRightCall.result height).toState t) = seed t := by
    unfold seed
    rw [ShrincsKeygenRightCall.memory_preserved, ShrincsKeygenRightCall.memory_preserved]
  exact (hc _).trans ((tree_seed hash height.val _).trans (descent_seed height s))

theorem tree_register (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) (i : Fin 9) :
    (run hash n s).getReg (ShrincsKeygenLeafCaller.savedReg i) =
      s.getReg (ShrincsKeygenLeafCaller.savedReg i) :=
  (ShrincsKeygenTreeCaller.restores hash n hn s).registers i

theorem keep_x21 (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    (run hash n s).getReg .x21 = s.getReg .x21 := by
  have h := tree_register hash n hn s (⟨2, by decide⟩ : Fin 9)
  change (run hash n s).getReg .x21 = s.getReg .x21 at h
  exact h

theorem keep_x20 (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    (run hash n s).getReg .x20 = s.getReg .x20 := by
  have h := tree_register hash n hn s (⟨3, by decide⟩ : Fin 9)
  change (run hash n s).getReg .x20 = s.getReg .x20 at h
  exact h

theorem keep_x19 (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    (run hash n s).getReg .x19 = s.getReg .x19 := by
  have h := tree_register hash n hn s (⟨4, by decide⟩ : Fin 9)
  change (run hash n s).getReg .x19 = s.getReg .x19 at h
  exact h

theorem keep_x9 (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    (run hash n s).getReg .x9 = s.getReg .x9 := by
  have h := tree_register hash n hn s (⟨6, by decide⟩ : Fin 9)
  change (run hash n s).getReg .x9 = s.getReg .x9 at h
  exact h

theorem keep_x8 (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState) :
    (run hash n s).getReg .x8 = s.getReg .x8 := by
  have h := tree_register hash n hn s (⟨7, by decide⟩ : Fin 9)
  change (run hash n s).getReg .x8 = s.getReg .x8 at h
  exact h

theorem descent_parent_height (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenDescent.left height).toState s).getReg .x21 = BitVec.ofNat 64 (height.val+1) := by
  fin_cases height <;> rfl

theorem descent_parent_index (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenDescent.left height).toState s).getReg .x8 = s.getReg .x11 := by
  fin_cases height <;> rfl

theorem descent_child_index (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenDescent.left height).toState s).getReg .x19 =
      ((s.getReg .x11).setWidth 32 <<< 1).signExtend 64 := by
  fin_cases height <;> rfl

theorem right_parent_height (hash : Hash) (height : Fin 9) (s : MachineState) :
    (rightState hash height s).getReg .x21 = BitVec.ofNat 64 (height.val+1) := by
  have hr : (rightState hash height s).getReg .x21 = (rightEntry hash height s).getReg .x21 :=
    keep_x21 hash height.val (by omega) (rightEntry hash height s)
  have hc (t : MachineState) : ((ShrincsKeygenRightCall.result height).toState t).getReg .x21 =
      t.getReg .x21 := by fin_cases height <;> rfl
  have hl : (leftState hash height s).getReg .x21 =
      ((ShrincsKeygenDescent.left height).toState s).getReg .x21 :=
    keep_x21 hash height.val (by omega) ((ShrincsKeygenDescent.left height).toState s)
  exact hr.trans ((hc _).trans (hl.trans (descent_parent_height height s)))

theorem right_parent_index (hash : Hash) (height : Fin 9) (s : MachineState) :
    (rightState hash height s).getReg .x8 = s.getReg .x11 := by
  have hr : (rightState hash height s).getReg .x8 = (rightEntry hash height s).getReg .x8 :=
    keep_x8 hash height.val (by omega) (rightEntry hash height s)
  have hc (t : MachineState) : ((ShrincsKeygenRightCall.result height).toState t).getReg .x8 =
      t.getReg .x8 := by fin_cases height <;> rfl
  have hl : (leftState hash height s).getReg .x8 =
      ((ShrincsKeygenDescent.left height).toState s).getReg .x8 :=
    keep_x8 hash height.val (by omega) ((ShrincsKeygenDescent.left height).toState s)
  exact hr.trans ((hc _).trans (hl.trans (descent_parent_index height s)))

theorem right_child_index (hash : Hash) (height : Fin 9) (s : MachineState) :
    (rightEntry hash height s).getReg .x11 =
      ((s.getReg .x11).setWidth 32 <<< 1).signExtend 64 + 1 := by
  have hc := (ShrincsKeygenRightCall.child_arguments (leftState hash height s) height).2.1
  have hl : (leftState hash height s).getReg .x19 =
      ((ShrincsKeygenDescent.left height).toState s).getReg .x19 :=
    keep_x19 hash height.val (by omega) ((ShrincsKeygenDescent.left height).toState s)
  exact hc.trans (congrArg (fun w : Word => w+1) (hl.trans (descent_child_index height s)))

theorem saved_left (hash : Hash) (height : Fin 9) (s : MachineState) :
    ShrincsBytes.unpack ((rightState hash height s).getReg .x9 ++ (rightState hash height s).getReg .x20) =
      node (leftState hash height s) := by
  have h9 : (rightState hash height s).getReg .x9 = (rightEntry hash height s).getReg .x9 :=
    keep_x9 hash height.val (by omega) (rightEntry hash height s)
  have h20 : (rightState hash height s).getReg .x20 = (rightEntry hash height s).getReg .x20 :=
    keep_x20 hash height.val (by omega) (rightEntry hash height s)
  have hc := ShrincsKeygenRightCall.left_child_saved (leftState hash height s) height
  exact congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append (h9.trans hc.2) (h20.trans hc.1))
end ShrincsGolfCandidate.ShrincsKeygenTreeValues
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeValues.right_parent_height
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeValues.right_parent_index
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeValues.saved_left
