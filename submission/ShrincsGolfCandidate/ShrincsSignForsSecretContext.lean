import ShrincsGolfCandidate.ShrincsSignForsSecretQuery
import ShrincsGolfCandidate.ShrincsBoundedAddress
/-! The compiled signing FORS leaf PRF selects the intended tree, keypair, and leaf index. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsSecretQuery (inputMem calledView secretQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def offset (depth : Fin 16) : Word := BitVec.ofNat 64 (stack depth) - 16775920
shrincs_expr word0 := inputMem 0 16770008#64
shrincs_expr word1 := inputMem 0 16770016#64
shrincs_expr word2 := inputMem 0 16770024#64
shrincs_expr word3 := inputMem 0 16770032#64

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 16) (i : Fin 4) :
    inputMem depth (BitVec.ofNat 64 (16770008+8*i.val)) =
      ShrincsRelocatedReads.relocate (offset depth) (addressExpr i) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 16) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770008+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have hv := ShrincsRvRebind.view_mem (ShrincsSignForsSecretCall.callHash depth).st.regs.get
    (inputMem depth) s (BitVec.ofNat 64 (16770008+8*i.val))
  have h := congrArg (fun e : E => e.eval s) (address_read depth i)
  exact hv.trans (h.trans (ShrincsRelocatedReads.relocate_eval
    (addressExpr i) s (offset depth) (by fin_cases i <;> rfl)))

theorem packed_address (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    ShrincsKeygenSecretQuery.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits19 0 tree 6 leaf 0 index := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenSecretQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x10 = tree.setWidth 64 at htree
  change s.regs .x11 = leaf.setWidth 64 at hleaf
  change s.regs .x13 = index.setWidth 64 at hi
  norm_num [ShrincsKeygenSecretQuery.low32, ShrincsKeygenSecretQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    htree, hleaf, hi, ShrincsBoundedAddress.addressBits19]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem secret_word (depth : Fin 16) (s : MachineState) (i : Fin 2) :
    (calledView depth s).getMem (BitVec.ofNat 64 (128+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (128+8*i.val)) := by
  fin_cases depth <;> fin_cases i <;> rfl

theorem query (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    hashInput ((ShrincsSignForsLeaf.secretFrame depth).toState s) =
      ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index)) := by
  rw [ShrincsSignForsSecretQuery.frame_query,
    ShrincsKeygenEncoding.secret_request _ (ShrincsBoundedAddress.address19_fits _ _ _ _ _ _),
    ShrincsBoundedAddress.compact_address19]
  have h0 : (calledView depth s).getMem 128#64 = s.getMem 128#64 := secret_word depth s ⟨0,by decide⟩
  have h1 : (calledView depth s).getMem 136#64 = s.getMem 136#64 := secret_word depth s ⟨1,by decide⟩
  rw [secretQuery, ShrincsKeygenSecretQuery.secretQuery, h0, h1,
    packed_address depth s tree leaf index htree hleaf hi]

end ShrincsGolfCandidate.ShrincsSignForsSecretContext
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretContext.query
