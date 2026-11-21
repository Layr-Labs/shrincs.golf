import ShrincsGolfCandidate.ShrincsLayerRegisters
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! The machine's address transition is the typed hypertree position transition. -/
namespace ShrincsGolfCandidate.ShrincsHypertreePosition
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SLHDSA (LayerPosition)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

abbrev Position := LayerPosition ShrincsSha2.validated

theorem tree_bound (pos : Position) : pos.tree.val < 2^36 := by
  have hh : SLHDSA.layerTreeHeight ShrincsSha2.validated pos.layer.val ≤ 36 := by
    change (5-(pos.layer.val+1))*9 ≤ 36
    omega
  exact lt_of_lt_of_le pos.tree.isLt (Nat.pow_le_pow_right (by decide) hh)

def treeBits (pos : Position) : BitVec 36 := BitVec.ofNat 36 pos.tree.val
def leafBits (pos : Position) : BitVec 9 := BitVec.ofNat 9 pos.leaf.val
def layerBits (pos : Position) : BitVec 3 := BitVec.ofNat 3 pos.layer.val

theorem tree_val (pos : Position) : (treeBits pos).toNat = pos.tree.val :=
  Nat.mod_eq_of_lt (tree_bound pos)

theorem leaf_val (pos : Position) : (leafBits pos).toNat = pos.leaf.val :=
  Nat.mod_eq_of_lt pos.leaf.isLt

theorem layer_val (pos : Position) : (layerBits pos).toNat = pos.layer.val :=
  Nat.mod_eq_of_lt (by have := pos.layer.isLt; change pos.layer.val < 5 at this; omega)

theorem tree_word (pos : Position) :
    (treeBits pos).setWidth 64 = BitVec.ofNat 64 pos.tree.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 36 ≤ 64), tree_val,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := tree_bound pos; omega)).symm

theorem leaf_word (pos : Position) :
    (leafBits pos).setWidth 64 = BitVec.ofNat 64 pos.leaf.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 9 ≤ 64), leaf_val,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := pos.leaf.isLt; change pos.leaf.val < 512 at this; omega)).symm

theorem bounded_address (pos : Position) :
    ShrincsBoundedAddress.address (layerBits pos) (treeBits pos) 0 0 0 0 =
      pos.toAdrs := by
  simp only [ShrincsBoundedAddress.address, LayerPosition.toAdrs, SLHDSA.Adrs.zero,
    SLHDSA.Adrs.setLayerAddress, SLHDSA.Adrs.setTreeAddress,
    layer_val, tree_val]
  rfl

theorem next_tree_word (pos : Position) (h : pos.layer.val+1 < 5) :
    BitVec.ofNat 64 pos.tree.val >>> 9 =
      BitVec.ofNat 64 (pos.next h).tree.val := by
  have ht : pos.tree.val < 2^64 := by have := tree_bound pos; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Nat.shiftRight_eq_div_pow,
    LayerPosition.next_tree_val]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ht)).symm

theorem next_leaf_word (pos : Position) (h : pos.layer.val+1 < 5) :
    BitVec.ofNat 64 pos.tree.val &&& 511 =
      BitVec.ofNat 64 (pos.next h).leaf.val := by
  have ht : pos.tree.val < 2^64 := by have := tree_bound pos; omega
  have hn : (pos.next h).leaf.val < 2^64 := by
    have := (pos.next h).leaf.isLt
    change (pos.next h).leaf.val < 512 at this
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hn]
  change pos.tree.val &&& (2^9-1) = pos.tree.val % 2^9
  exact Nat.and_two_pow_sub_one_eq_mod pos.tree.val 9

theorem auth_tree (hash : Hash) (s : MachineState) (base : Nat)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base) :
    (ShrincsXmssAuthExecution.returned hash s).getReg .x8 = s.getReg .x8 := by
  have h := ShrincsXmssAuthCaller.caller_registers hash (ShrincsXmssAuthExecution.called s)
    (base+560) (ShrincsXmssAuthExecution.auth_pointer s base hp) ⟨11, by decide⟩
  exact h

theorem advance_node (s : MachineState) (i : Fin 5) :
    ShrincsForsAuthStep.currentNode ((ShrincsLayerAdvance.result i).toState s) =
      ShrincsForsAuthStep.currentNode s := by
  fin_cases i <;> rfl

end ShrincsGolfCandidate.ShrincsHypertreePosition
#print axioms ShrincsGolfCandidate.ShrincsHypertreePosition.next_tree_word
#print axioms ShrincsGolfCandidate.ShrincsHypertreePosition.next_leaf_word
