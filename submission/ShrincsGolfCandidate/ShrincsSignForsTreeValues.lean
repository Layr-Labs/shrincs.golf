import ShrincsGolfCandidate.ShrincsSignForsInputFrames
import ShrincsGolfCandidate.ShrincsSignChainResult
/-! Values carried through both children of a compiled signing FORS subtree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainResult (seed)
open ShrincsSignForsTreeCaller (run childDepth)
open ShrincsSignForsLeaf (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def node (s : MachineState) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)
def leftState (hash : Hash) (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (s : MachineState) : MachineState :=
  run hash height.val (childDepth depth hd) ((ShrincsSignForsDescent.left depth height).toState s)
def rightEntry (hash : Hash) (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (s : MachineState) : MachineState :=
  ShrincsSignForsRightCall.callRight.res.toState (leftState hash depth height hd s)
def rightState (hash : Hash) (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (s : MachineState) : MachineState :=
  run hash height.val (childDepth depth hd) (rightEntry hash depth height hd s)

theorem tree_seed (hash : Hash) (n : Nat) (depth : Fin 13) (s : MachineState) :
    seed (run hash n depth s) = seed s := by
  unfold seed
  rw [ShrincsSignForsInputFrames.tree hash n depth s 136#64 (by decide),
    ShrincsSignForsInputFrames.tree hash n depth s 128#64 (by decide)]

theorem descent_seed (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    seed ((ShrincsSignForsDescent.left depth height).toState s) = seed s := by
  unfold seed
  rw [ShrincsSignForsInputFrames.descent depth height s 136#64 (by decide),
    ShrincsSignForsInputFrames.descent depth height s 128#64 (by decide)]

theorem right_seed (hash : Hash) (depth : Fin 13) (height : Fin 12) (hd : depth.val < 12)
    (s : MachineState) : seed (rightEntry hash depth height hd s) = seed s := by
  have hc (t : MachineState) : seed (ShrincsSignForsRightCall.callRight.res.toState t) = seed t := by
    unfold seed
    rw [ShrincsSignForsRightCall.memory_preserved, ShrincsSignForsRightCall.memory_preserved]
  exact (hc _).trans ((tree_seed hash height.val _ _).trans (descent_seed depth height s))

theorem tree_register (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) (i : Fin 9) :
    (run hash n depth s).getReg (savedReg i) = s.getReg (savedReg i) :=
  (ShrincsSignForsTreeCaller.restores hash n depth hn s).registers i

theorem keep_x18 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x18 = s.getReg .x18 := by
  have h := tree_register hash n depth hn s (⟨5, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x18 = s.getReg .x18 at h
  exact h

theorem keep_x9 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x9 = s.getReg .x9 := by
  have h := tree_register hash n depth hn s (⟨6, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x9 = s.getReg .x9 at h
  exact h

theorem keep_x8 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x8 = s.getReg .x8 := by
  have h := tree_register hash n depth hn s (⟨7, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x8 = s.getReg .x8 at h
  exact h

theorem keep_x23 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x23 = s.getReg .x23 := by
  have h := tree_register hash n depth hn s (⟨0, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x23 = s.getReg .x23 at h
  exact h

theorem keep_x20 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x20 = s.getReg .x20 := by
  have h := tree_register hash n depth hn s (⟨3, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x20 = s.getReg .x20 at h
  exact h

theorem keep_x21 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x21 = s.getReg .x21 := by
  have h := tree_register hash n depth hn s (⟨2, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x21 = s.getReg .x21 at h
  exact h

theorem keep_x19 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x19 = s.getReg .x19 := by
  have h := tree_register hash n depth hn s (⟨4, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x19 = s.getReg .x19 at h
  exact h

theorem keep_x22 (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) : (run hash n depth s).getReg .x22 = s.getReg .x22 := by
  have h := tree_register hash n depth hn s (⟨1, by decide⟩ : Fin 9)
  change (run hash n depth s).getReg .x22 = s.getReg .x22 at h
  exact h

theorem descent_tree (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x18 = s.getReg .x10 := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_tree (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x18 = s.getReg .x10 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x18 =
      (rightEntry hash depth height hd s).getReg .x18 := keep_x18 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x18 =
      t.getReg .x18 := rfl
  have hl : (leftState hash depth height hd s).getReg .x18 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x18 :=
    keep_x18 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_tree depth height s)))

theorem descent_leaf (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x9 = s.getReg .x11 := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_leaf (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x9 = s.getReg .x11 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x9 =
      (rightEntry hash depth height hd s).getReg .x9 := keep_x9 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x9 =
      t.getReg .x9 := rfl
  have hl : (leftState hash depth height hd s).getReg .x9 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x9 :=
    keep_x9 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_leaf depth height s)))

theorem descent_index (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x8 = s.getReg .x13 := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_index (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x8 = s.getReg .x13 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x8 =
      (rightEntry hash depth height hd s).getReg .x8 := keep_x8 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x8 =
      t.getReg .x8 := rfl
  have hl : (leftState hash depth height hd s).getReg .x8 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x8 :=
    keep_x8 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_index depth height s)))

theorem descent_height (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x23 = BitVec.ofNat 64 (height.val+1) := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_height (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x23 = BitVec.ofNat 64 (height.val+1) := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x23 =
      (rightEntry hash depth height hd s).getReg .x23 := keep_x23 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x23 =
      t.getReg .x23 := rfl
  have hl : (leftState hash depth height hd s).getReg .x23 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x23 :=
    keep_x23 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_height depth height s)))

theorem descent_childheight (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x20 = BitVec.ofNat 64 height.val := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_childheight (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x20 = BitVec.ofNat 64 height.val := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x20 =
      (rightEntry hash depth height hd s).getReg .x20 := keep_x20 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x20 =
      t.getReg .x20 := rfl
  have hl : (leftState hash depth height hd s).getReg .x20 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x20 :=
    keep_x20 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_childheight depth height s)))

theorem descent_childindex (depth : Fin 13) (height : Fin 12) (s : MachineState) :
    ((ShrincsSignForsDescent.left depth height).toState s).getReg .x21 = ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem right_parent_childindex (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightState hash depth height hd s).getReg .x21 = ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hr : (rightState hash depth height hd s).getReg .x21 =
      (rightEntry hash depth height hd s).getReg .x21 := keep_x21 hash height.val _ hb _
  have hc (t : MachineState) : (ShrincsSignForsRightCall.callRight.res.toState t).getReg .x21 =
      t.getReg .x21 := rfl
  have hl : (leftState hash depth height hd s).getReg .x21 =
      ((ShrincsSignForsDescent.left depth height).toState s).getReg .x21 :=
    keep_x21 hash height.val _ hb _
  exact hr.trans ((hc _).trans (hl.trans (descent_childindex depth height s)))

theorem right_child_tree (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightEntry hash depth height hd s).getReg .x10 = s.getReg .x10 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hc : (rightEntry hash depth height hd s).getReg .x10 =
      (leftState hash depth height hd s).getReg .x18 := rfl
  exact hc.trans ((keep_x18 hash height.val _ hb _).trans (descent_tree depth height s))

theorem right_child_leaf (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightEntry hash depth height hd s).getReg .x11 = s.getReg .x11 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hc : (rightEntry hash depth height hd s).getReg .x11 =
      (leftState hash depth height hd s).getReg .x9 := rfl
  exact hc.trans ((keep_x9 hash height.val _ hb _).trans (descent_leaf depth height s))

theorem right_child_index (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    (rightEntry hash depth height hd s).getReg .x13 =
      ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 + 1 := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have hc : (rightEntry hash depth height hd s).getReg .x13 =
      (leftState hash depth height hd s).getReg .x21+1 := rfl
  exact hc.trans (congrArg (fun w : Word => w+1)
    ((keep_x21 hash height.val _ hb _).trans (descent_childindex depth height s)))

theorem saved_left (hash : Hash) (depth : Fin 13) (height : Fin 12)
    (hd : depth.val < 12) (hn : depth.val+height.val < 12) (s : MachineState) :
    ShrincsBytes.unpack ((rightState hash depth height hd s).getReg .x19 ++
      (rightState hash depth height hd s).getReg .x22) = node (leftState hash depth height hd s) := by
  have hb : (childDepth depth hd).val+height.val ≤ 12 := by simp only [childDepth]; omega
  have h19 : (rightState hash depth height hd s).getReg .x19 =
      (rightEntry hash depth height hd s).getReg .x19 := keep_x19 hash height.val _ hb _
  have h22 : (rightState hash depth height hd s).getReg .x22 =
      (rightEntry hash depth height hd s).getReg .x22 := keep_x22 hash height.val _ hb _
  have hc := ShrincsSignForsRightCall.left_child_saved (leftState hash depth height hd s)
  exact congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append (h19.trans hc.2) (h22.trans hc.1))
end ShrincsGolfCandidate.ShrincsSignForsTreeValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeValues.saved_left
