import ShrincsGolfCandidate.ShrincsSignSecretQuery
import ShrincsGolfCandidate.ShrincsSignInputFrames
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! Signing leaf calls select the intended secret PRF address at every depth. -/
namespace ShrincsGolfCandidate.ShrincsSignSecretContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignSecretCall (callHash)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def offset (depth : Fin 10) : Word := BitVec.ofNat 64 (stack depth) - 16775408

def calledView (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsRvRelocate.view (ShrincsSignSecretQuery.relocate depth) ((callHash depth).toState s)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16775408⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16775416⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16775424⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16775432⟩ (callHash 0).st.mem).getD (.c 0, [])).1

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 10) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth+8*i.val)⟩ (callHash depth).st.mem =
      some (ShrincsRelocatedReads.relocate (offset depth) (addressExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 10) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770008+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have ha : ShrincsSignSecretQuery.relocate depth (BitVec.ofNat 64 (16770008+8*i.val)) =
      BitVec.ofNat 64 (stack depth+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((callHash depth).toState s).getMem
    (ShrincsSignSecretQuery.relocate depth (BitVec.ofNat 64 (16770008+8*i.val))) = _
  rw [ha]
  exact (Result.toState_getMem_of_read (callHash depth) s (address_read depth i)
    (by simp [Oblig.all])).trans
    (ShrincsRelocatedReads.relocate_eval _ s _ (by fin_cases i <;> rfl))

theorem packed_address (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hkind : s.getReg .x20 = 5) :
    ShrincsKeygenSecretQuery.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits layer tree 5 leaf chain 0 := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenSecretQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x9 = tree.setWidth 64 at htree
  change s.regs .x8 = leaf.setWidth 64 at hleaf
  change s.regs .x19 = chain.setWidth 64 at hchain
  change s.regs .x20 = 5 at hkind
  norm_num [ShrincsKeygenSecretQuery.low32, ShrincsKeygenSecretQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    hlayer, htree, hleaf, hchain, hkind, ShrincsBoundedAddress.addressBits]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem secret_word (depth : Fin 10) (s : MachineState) (i : Fin 2) :
    (calledView depth s).getMem (BitVec.ofNat 64 (128+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (128+8*i.val)) := by
  have ha : ShrincsSignSecretQuery.relocate depth (BitVec.ofNat 64 (128+8*i.val)) =
      BitVec.ofNat 64 (128+8*i.val) := by fin_cases i <;> rfl
  change ((callHash depth).toState s).getMem
    (ShrincsSignSecretQuery.relocate depth (BitVec.ofNat 64 (128+8*i.val))) = _
  rw [ha]
  exact ShrincsSignInputFrames.secret_call depth s _ (by fin_cases i <;> decide)

theorem query (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hkind : s.getReg .x20 = 5) :
    hashInput ((ShrincsSignSecretHelper.frame depth).toState ((callHash depth).toState s)) =
      ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64))
        (ShrincsBoundedAddress.address layer tree 5 leaf chain 0)) := by
  rw [ShrincsSignSecretQuery.frame_query, ShrincsKeygenEncoding.secret_request _
    (ShrincsBoundedAddress.address_fits _ _ _ _ _ _), ShrincsBoundedAddress.compact_address]
  change ShrincsKeygenSecretQuery.secretQuery (calledView depth s) = _
  rw [ShrincsKeygenSecretQuery.secretQuery,
    packed_address depth s layer tree leaf chain hlayer htree hleaf hchain hkind]
  have h0 := secret_word depth s ⟨0, by decide⟩
  have h1 := secret_word depth s ⟨1, by decide⟩
  change (calledView depth s).getMem 128#64 = s.getMem 128#64 at h0
  change (calledView depth s).getMem 136#64 = s.getMem 136#64 at h1
  rw [h0, h1]

end ShrincsGolfCandidate.ShrincsSignSecretContext
#print axioms ShrincsGolfCandidate.ShrincsSignSecretContext.query
