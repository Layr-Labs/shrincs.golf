import ShrincsGolfCandidate.V3.CompactKeygenPrefix

namespace ShrincsGolfCandidate.V3.CompactKeygenRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private theorem sub_count (n : Nat) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 ((n + 1) / 2) := by
  have decomp : BitVec.ofNat 64 n =
      BitVec.ofNat 64 ((n + 1) / 2) + BitVec.ofNat 64 (n / 2) := by
    rw [ofNat64_add]
    congr 1
    omega
  conv_lhs => rw [decomp]
  simp

/-- The last two stores touch slot `pairs`. For even populations it lies just
    beyond the live prefix. The only odd population is three, whose unpaired
    child in slot two becomes the second output in slot one. -/
theorem advance_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 384)
    (shape : cnt % 2 = 0 ∨ cnt = 3) (cursor : TreeHead s height (cnt / 2) cnt) :
    ∃ t, Steps image s 8 8 t ∧ LevelHead t (height + 1) ((cnt + 1) / 2) ∧
      ∀ j < (cnt + 1) / 2, arrayNode t 0x5000 j =
        if j < cnt / 2 then arrayNode s 0x5000 j else arrayNode s 0x5000 (2 * j) := by
  let branch := parentBranch.res.toState s
  let out := carryLevel.res.toState branch
  have br : Steps image s 1 1 branch :=
    block_steps parentBranch (codeAt_drop 0x110c 67 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : branch.pc = 0x1178 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1178 : Word) else 0x1110) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have lo : branch.getReg .x29 + 16 = treeBase (cnt / 2) := cursor.nextStore (by omega)
  have hi : branch.getReg .x29 + 24 = treeBase (cnt / 2) + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have small : cnt / 2 < 384 := by omega
  have valid := slot_valid 0x5000 (cnt / 2) (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  have ok : carryLevel.res.obligs branch := by
    change accessValid (branch.getReg .x29 + 24) 8 = true ∧
      accessValid (branch.getReg .x29 + 16) 8 = true
    rw [hi, lo]
    exact ⟨valid.2, valid.1⟩
  have execute : Steps image branch 7 7 out :=
    path_steps carryLevel ok (pin_entry (entry _ go) cursor.regs.base)
  have store (a : Word) : out.getMem a =
      writeNode s (treeBase (cnt / 2)) (arrayNode s 0x5000 2) a := by
    change (if a = branch.getReg .x29 + 24 then s.getMem 0x5028
      else if a = branch.getReg .x29 + 16 then s.getMem 0x5020 else s.getMem a) = _
    rw [hi, lo]
    rfl
  have below (a : Word) (ha : a.toNat < 0x5000) : out.getMem a = s.getMem a := by
    rw [store a]
    have addr := slot_low 0x5000 (cnt / 2) (tree_bound _ small)
    change (treeBase (cnt / 2)).toNat = _ at addr
    apply writeNode_outside _ _ _ _ (Or.inl (by omega))
    rw [addr]
    omega
  refine ⟨out, br.trans execute, ?_, ?_⟩
  · refine ⟨rfl, ⟨cursor.regs.bases.src, cursor.regs.bases.dst, cursor.regs.bases.zero⟩,
      rfl, ?_, ?_, ⟨(below 0x2008 (by decide)).trans cursor.zeros.t1,
        (below 0x2038 (by decide)).trans cursor.zeros.t7⟩⟩
    · change s.getReg .x9 + BitVec.ofNat 64 1 = _
      rw [cursor.regs.heightReg,ofNat64_add]
    · change s.getReg .x18 - s.getReg .x22 = _
      rw [cursor.regs.fullCount,cursor.regs.countReg,sub_count]
  · intro j hj
    rw [arrayNode_store (tree_bound _ small) (tree_bound j (by omega)) (store _) (store _)]
    by_cases paired : j < cnt / 2
    · rw [if_neg (by omega : j ≠ cnt / 2),if_pos paired]
    · have same : j = cnt / 2 := by omega
      have one : j = 1 := by omega
      rw [if_pos same,if_neg paired,one]

end ShrincsGolfCandidate.V3.CompactKeygenRefinement
