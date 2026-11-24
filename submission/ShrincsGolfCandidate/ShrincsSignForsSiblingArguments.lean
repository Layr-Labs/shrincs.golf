import Mathlib.Data.Nat.Bitwise
import ShrincsGolfCandidate.ShrincsSignForsLoopPreserved
import ShrincsGolfCandidate.ShrincsSignForsTreeIndices
/-! The signing path calls the sibling subtree determined by the selected global FORS index. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingArguments
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def siblingIndex (selected height : Nat) : Nat :=
  PerfectMerkleTree.sibling (selected / 2^height)

theorem sibling_xor (i : Nat) : PerfectMerkleTree.sibling i = i ^^^ 1 := by
  unfold PerfectMerkleTree.sibling
  by_cases he : i % 2 = 0
  · rw [if_pos he]
    exact (Nat.xor_one_of_even (by simpa [Nat.even_iff] using he)).symm
  · rw [if_neg he]
    exact (Nat.xor_one_of_odd (by simpa [Nat.odd_iff] using he)).symm

theorem sibling_bound (selected height : Nat) (hs : selected < 2^17) (hh : height < 13) :
    siblingIndex selected height < 2^(17-height) := by
  rw [siblingIndex, sibling_xor]
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos height)).2
    rwa [← Nat.pow_add, Nat.sub_add_cancel (by omega : height ≤ 17)]
  · exact Nat.one_lt_two_pow (by omega)

theorem sibling_word (selected height : Nat) (hs : selected < 2^17) (hh : height < 13) :
    (((BitVec.ofNat 64 selected).setWidth 32 >>> height).signExtend 64 ^^^ 1) =
      BitVec.ofNat 64 (siblingIndex selected height) := by
  let w := (BitVec.ofNat 64 selected).setWidth 32 >>> height
  have hs32 : selected < 2^32 := by omega
  have hw : w.toNat = selected / 2^height := by
    simp only [w, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64), BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs32, Nat.shiftRight_eq_div_pow]
  have hm : w.msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [hw]
    have hd := Nat.div_le_self selected (2^height)
    omega
  change (w.signExtend 64 ^^^ 1) = _
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  have hbase : siblingIndex selected height < 2^64 := by
    have h := sibling_bound selected height hs hh
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show 17-height ≤ 64 by omega)
    omega
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), hw,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase, siblingIndex, sibling_xor]
  rfl

theorem next_arguments (j : Fin 10) (level : Fin 12) (s : MachineState) :
    let out := (ShrincsSignForsSiblingStore.frame j ⟨level.val,by omega⟩).toState s
    out.getReg .x10 = s.getReg .x8 ∧ out.getReg .x11 = s.getReg .x9 ∧
    out.getReg .x13 = ((s.getReg .x27).setWidth 32 >>> (level.val+1)).signExtend 64 ^^^ 1 := by
  fin_cases j <;> fin_cases level <;> exact ⟨rfl,rfl,rfl⟩

theorem next_call (hash : Hash) (j : Fin 10) (level : Fin 12) (s : MachineState)
    (selected : Nat) (hs : selected < 2^17) (hsel : s.getReg .x27 = BitVec.ofNat 64 selected) :
    let out := ShrincsSignForsSiblingIteration.result hash j ⟨level.val,by omega⟩ s
    out.getReg .x10 = s.getReg .x8 ∧ out.getReg .x11 = s.getReg .x9 ∧
    out.getReg .x13 = BitVec.ofNat 64 (siblingIndex selected (level.val+1)) := by
  let h : Fin 13 := ⟨level.val,by omega⟩
  let t := ShrincsSignForsSiblingIteration.called hash h s
  have ha := next_arguments j level t
  have h8 : t.getReg .x8 = s.getReg .x8 := ShrincsSignForsLoopPreserved.tree hash h s 0
  have h9 : t.getReg .x9 = s.getReg .x9 := ShrincsSignForsLoopPreserved.tree hash h s 1
  have h27 : t.getReg .x27 = s.getReg .x27 := ShrincsSignForsLoopPreserved.tree hash h s 8
  refine ⟨ha.1.trans h8,ha.2.1.trans h9,ha.2.2.trans ?_⟩
  rw [h27, hsel]
  exact sibling_word selected (level.val+1) hs (by omega)
end ShrincsGolfCandidate.ShrincsSignForsSiblingArguments
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingArguments.next_call
