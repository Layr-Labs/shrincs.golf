import ShrincsGolfCandidate.ShrincsSignWotsPrfQuery
import ShrincsGolfCandidate.ShrincsBoundedAddress
/-! The compiled selected WOTS secret PRF selects the intended layer, tree, keypair, and chain. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPrfContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsPrfQuery (inputMem calledView secretQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_expr word0 := inputMem 16770008#64
shrincs_expr word1 := inputMem 16770016#64
shrincs_expr word2 := inputMem 16770024#64
shrincs_expr word3 := inputMem 16770032#64

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (i : Fin 4) :
    inputMem (BitVec.ofNat 64 (16770008+8*i.val)) = addressExpr i := by
  fin_cases i <;> shrincs_kernel_rfl

theorem address_word (s : MachineState) (i : Fin 4) :
    (calledView s).getMem (BitVec.ofNat 64 (16770008+8*i.val)) = (addressExpr i).eval s := by
  have hv := ShrincsRvRebind.view_mem ShrincsSignWotsPrfCall.callHash.res.st.regs.get
    inputMem s (BitVec.ofNat 64 (16770008+8*i.val))
  exact hv.trans (congrArg (fun e : E => e.eval s) (address_read i))

theorem packed_address (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (hkind : s.getReg .x22 = 5)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hc : s.getReg .x19 = chain.setWidth 64) :
    ShrincsKeygenSecretQuery.packedAddress (calledView s) =
      ShrincsBoundedAddress.addressBits layer tree 5 leaf chain 0 := by
  have h0 := address_word s ⟨0, by decide⟩
  have h1 := address_word s ⟨1, by decide⟩
  have h2 := address_word s ⟨2, by decide⟩
  have h3 := address_word s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenSecretQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x8 = tree.setWidth 64 at htree
  change s.regs .x9 = leaf.setWidth 64 at hleaf
  change s.regs .x19 = chain.setWidth 64 at hc
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x22 = 5 at hkind
  norm_num [ShrincsKeygenSecretQuery.low32, ShrincsKeygenSecretQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    MachineState.getReg,
    htree, hleaf, hc, hlayer, hkind, ShrincsBoundedAddress.addressBits]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem secret_word (s : MachineState) (i : Fin 2) :
    (calledView s).getMem (BitVec.ofNat 64 (128+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (128+8*i.val)) := by
  fin_cases i <;> rfl

theorem query (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (hkind : s.getReg .x22 = 5)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hc : s.getReg .x19 = chain.setWidth 64) :
    hashInput (ShrincsSignWotsSecret.frame.res.toState s) =
      ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsBoundedAddress.address layer tree 5 leaf chain 0)) := by
  rw [ShrincsSignWotsPrfQuery.frame_query,
    ShrincsKeygenEncoding.secret_request _ (ShrincsBoundedAddress.address_fits _ _ _ _ _ _),
    ShrincsBoundedAddress.compact_address]
  have h0 : (calledView s).getMem 128#64 = s.getMem 128#64 := secret_word s ⟨0,by decide⟩
  have h1 : (calledView s).getMem 136#64 = s.getMem 136#64 := secret_word s ⟨1,by decide⟩
  rw [secretQuery, ShrincsKeygenSecretQuery.secretQuery, h0, h1,
    packed_address s layer tree leaf chain hlayer hkind htree hleaf hc]

end ShrincsGolfCandidate.ShrincsSignWotsPrfContext
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPrfContext.query
