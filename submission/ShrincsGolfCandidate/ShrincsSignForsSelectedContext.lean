import ShrincsGolfCandidate.ShrincsSignForsSelectedQuery
import ShrincsGolfCandidate.ShrincsBoundedAddress
/-! The compiled selected FORS secret PRF selects the intended tree, keypair, and leaf index. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSelectedContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSelectedQuery (inputMem calledView secretQuery)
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
  have hv := ShrincsRvRebind.view_mem ShrincsSignForsSelectedCall.callHash.res.st.regs.get
    inputMem s (BitVec.ofNat 64 (16770008+8*i.val))
  exact hv.trans (congrArg (fun e : E => e.eval s) (address_read i))

theorem packed_address (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    ShrincsKeygenSecretQuery.packedAddress (calledView s) =
      ShrincsBoundedAddress.addressBits19 0 tree 6 leaf 0 index := by
  have h0 := address_word s ⟨0, by decide⟩
  have h1 := address_word s ⟨1, by decide⟩
  have h2 := address_word s ⟨2, by decide⟩
  have h3 := address_word s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenSecretQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x8 = tree.setWidth 64 at htree
  change s.regs .x9 = leaf.setWidth 64 at hleaf
  change s.regs .x27 = index.setWidth 64 at hi
  norm_num [ShrincsKeygenSecretQuery.low32, ShrincsKeygenSecretQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    MachineState.getReg,
    htree, hleaf, hi, ShrincsBoundedAddress.addressBits19]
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
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    hashInput (ShrincsSignForsSecret.frame.res.toState s) =
      ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index)) := by
  rw [ShrincsSignForsSelectedQuery.frame_query,
    ShrincsKeygenEncoding.secret_request _ (ShrincsBoundedAddress.address19_fits _ _ _ _ _ _),
    ShrincsBoundedAddress.compact_address19]
  have h0 : (calledView s).getMem 128#64 = s.getMem 128#64 := secret_word s ⟨0,by decide⟩
  have h1 : (calledView s).getMem 136#64 = s.getMem 136#64 := secret_word s ⟨1,by decide⟩
  rw [secretQuery, ShrincsKeygenSecretQuery.secretQuery, h0, h1,
    packed_address s tree leaf index htree hleaf hi]

end ShrincsGolfCandidate.ShrincsSignForsSelectedContext
#print axioms ShrincsGolfCandidate.ShrincsSignForsSelectedContext.query
