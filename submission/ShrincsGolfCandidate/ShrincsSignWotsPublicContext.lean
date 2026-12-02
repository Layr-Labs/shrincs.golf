import ShrincsGolfCandidate.ShrincsSignWotsPublicQuery
import ShrincsGolfCandidate.ShrincsBoundedAddress
/-! The compiled selected WOTS chain helper hashes the addressed public chain step. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPublicContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPublicQuery (inputMem calledView chainQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_expr word0 := inputMem 16770616#64
shrincs_expr word1 := inputMem 16770624#64
shrincs_expr word2 := inputMem 16770632#64
shrincs_expr word3 := inputMem 16770640#64

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (i : Fin 4) :
    inputMem (BitVec.ofNat 64 (16770616+8*i.val)) = addressExpr i := by
  fin_cases i <;> shrincs_kernel_rfl

theorem address_word (s : MachineState) (i : Fin 4) :
    (calledView s).getMem (BitVec.ofNat 64 (16770616+8*i.val)) = (addressExpr i).eval s := by
  have hv := ShrincsRvRebind.view_mem ShrincsSignWotsPublicCall.callHash.res.st.regs.get
    inputMem s (BitVec.ofNat 64 (16770616+8*i.val))
  exact hv.trans (congrArg (fun e : E => e.eval s) (address_read i))

theorem packed_address (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hc : s.getReg .x19 = chain.setWidth 64) (hs : s.getReg .x25 = step.setWidth 64) :
    ShrincsKeygenChainQuery.packedAddress (calledView s) =
      ShrincsBoundedAddress.addressBits layer tree 0 leaf chain step := by
  have h0 := address_word s ⟨0, by decide⟩
  have h1 := address_word s ⟨1, by decide⟩
  have h2 := address_word s ⟨2, by decide⟩
  have h3 := address_word s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenChainQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x8 = tree.setWidth 64 at htree
  change s.regs .x9 = leaf.setWidth 64 at hleaf
  change s.regs .x19 = chain.setWidth 64 at hc
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x25 = step.setWidth 64 at hs
  norm_num [ShrincsKeygenChainQuery.low32, ShrincsKeygenChainQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    MachineState.getReg,
    htree, hleaf, hc, hlayer, hs, ShrincsBoundedAddress.addressBits]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

def current (s : MachineState) : Bytes 16 := s.getMem 16777104#64 ++ s.getMem 16777096#64

theorem query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hly : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64) (hc : s.getReg .x19 = chain.setWidth 64)
    (hs : s.getReg .x25 = step.setWidth 64) :
    hashInput (ShrincsSignWotsChainHash.frame.res.toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 0 leaf chain step))
        [ShrincsBytes.unpack (current s)])) := by
  rw [ShrincsSignWotsPublicQuery.frame_query,
    ShrincsForsLeafEncoding.single_leaf_request _ (ShrincsBoundedAddress.address_fits _ _ _ _ _ _),
    ShrincsBoundedAddress.compact_address]
  have h0 : (calledView s).getMem 16770600#64 = s.getMem 16777096#64 := rfl
  have h1 : (calledView s).getMem 16770608#64 = s.getMem 16777104#64 := rfl
  rw [chainQuery, ShrincsKeygenChainQuery.chainQuery, h0, h1,
    packed_address s layer tree leaf chain step hly ht hl hc hs]
  rfl
end ShrincsGolfCandidate.ShrincsSignWotsPublicContext
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPublicContext.query
