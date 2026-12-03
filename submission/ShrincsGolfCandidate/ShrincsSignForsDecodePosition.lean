import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsForsLoaded
/-! The signing decoder recovers the tree and keypair from the H_msg response. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDecodePosition
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsEntry (prepare)
open ShrincsVerifyDigest (treeWord leafWord)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
shrincs_expr treeExpr := prepare.res.st.regs.get .x8
shrincs_expr leafExpr := prepare.res.st.regs.get .x9

theorem tree_result (s : MachineState) :
    (prepare.res.toState s).getReg .x8 = treeWord (s.getMem 16777080#64) := by
  change (prepare.res.st.regs.get .x8).eval s = _
  rw [treeExpr]
  norm_num [treeExpr.res, E.eval, BinOp.eval, UnOp.eval, StoreKind.merge,
    LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte, treeWord]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp

theorem leaf_result (s : MachineState) :
    (prepare.res.toState s).getReg .x9 = leafWord (s.getMem 16777080#64) := by
  change (prepare.res.st.regs.get .x9).eval s = _
  rw [leafExpr]
  norm_num [leafExpr.res, E.eval, BinOp.eval, UnOp.eval, StoreKind.merge,
    LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte, leafWord]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp

theorem positions (s : MachineState) (a : BitVec 256)
    (hw : s.getMem 16777080#64 = a.extractLsb' 128 64) :
    (prepare.res.toState s).getReg .x8 = (ShrincsForsLoaded.treeBits a).setWidth 64 ∧
    (prepare.res.toState s).getReg .x9 = (ShrincsForsLoaded.leafBits a).setWidth 64 := by
  constructor
  · rw [tree_result, hw, ShrincsForsLoaded.tree_word]
    change _ = BitVec.ofNat 64 (SLHDSA.splitDigest ShrincsSha2.params
      (ShrincsBytes.unpack (a.extractLsb' 0 184))).idxTree.val
    rw [ShrincsDigestPosition.tree_spec]
    try rw [ShrincsDigestPosition.extract_extract _ (by decide)]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [leaf_result, hw, ShrincsForsLoaded.leaf_word]
    change _ = BitVec.ofNat 64 (SLHDSA.splitDigest ShrincsSha2.params
      (ShrincsBytes.unpack (a.extractLsb' 0 184))).idxLeaf.val
    rw [ShrincsDigestPosition.leaf_spec]
    try rw [ShrincsDigestPosition.extract_extract _ (by decide)]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
end ShrincsGolfCandidate.ShrincsSignForsDecodePosition
#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodePosition.positions
