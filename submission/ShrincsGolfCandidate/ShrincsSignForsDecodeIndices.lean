import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsForsLoaded
/-! Decode all ten FORS indices from the signer's H_msg response. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDecodeIndices
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsEntry (prepare)
open ShrincsForsIndices (indexBits digestBits)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def afterDigest (s : MachineState) (a : BitVec 256) : MachineState :=
  writeHash (ShrincsSignDigestFrame.prepare.res.toState s) a

shrincs_expr index0 :=
  ((readMem {} ⟨none, 16776208⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr index1 :=
  ((readMem {} ⟨none, 16776216⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr index2 :=
  ((readMem {} ⟨none, 16776224⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr index3 :=
  ((readMem {} ⟨none, 16776232⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr index4 :=
  ((readMem {} ⟨none, 16776240⟩ prepare.res.st.mem).getD (.c 0, [])).1

private def indexExpr (i : Fin 5) : E :=
  match i.val with
  | 0 => index0.res
  | 1 => index1.res
  | 2 => index2.res
  | 3 => index3.res
  | _ => index4.res

private theorem index_read (i : Fin 5) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776208 + 8 * i.val)⟩ prepare.res.st.mem =
      some (indexExpr i, []) := by
  fin_cases i <;> first
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index0
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index1
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index2
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index3
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index4

theorem after_words (s : MachineState) (a : BitVec 256) (i : Fin 4) :
    (afterDigest s a).getMem (BitVec.ofNat 64 (16776208 + 8 * i.val)) =
      a.extractLsb' (64 * i.val) 64 := by
  change ((((ShrincsSignDigestFrame.prepare.res.toState s).setMem 16776208#64
    (a.extractLsb' 0 64)).setMem 16776216#64 (a.extractLsb' 64 64)).setMem
    16776224#64 (a.extractLsb' 128 64) |>.setMem
    16776232#64 (a.extractLsb' 192 64)).getMem _ = _
  fin_cases i <;> simp

/-- Each machine word contains two consecutive, zero-extended 13-bit indices. -/
theorem index_words (s : MachineState) (a : BitVec 256) (i : Fin 5) :
    (prepare.res.toState (afterDigest s a)).getMem
      (BitVec.ofNat 64 (16776208 + 8 * i.val)) =
      indexBits a ⟨2 * i.val + 1, by omega⟩ ++ indexBits a ⟨2 * i.val, by omega⟩ := by
  have h := Result.toState_getMem_of_read prepare.res (afterDigest s a)
    (index_read i) (by simp [Oblig.all])
  change (prepare.res.toState (afterDigest s a)).getMem
    (BitVec.ofNat 64 (16776208 + 8 * i.val)) = (indexExpr i).eval (afterDigest s a) at h
  rw [h]
  have h0 : (afterDigest s a).getMem 16776208#64 = a.extractLsb' 0 64 := after_words s a ⟨0, by decide⟩
  have h1 : (afterDigest s a).getMem 16776216#64 = a.extractLsb' 64 64 := after_words s a ⟨1, by decide⟩
  have h2 : (afterDigest s a).getMem 16776224#64 = a.extractLsb' 128 64 := after_words s a ⟨2, by decide⟩
  have h3 : (afterDigest s a).getMem 16776232#64 = a.extractLsb' 192 64 := after_words s a ⟨3, by decide⟩
  fin_cases i <;>
    norm_num [indexExpr, index0.res, index1.res, index2.res, index3.res, index4.res,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset] <;>
    try simp only [extractByte, replaceByte, replaceWord32, h0, h1, h2, h3, indexBits, digestBits]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend]

end ShrincsGolfCandidate.ShrincsSignForsDecodeIndices

#print axioms ShrincsGolfCandidate.ShrincsSignForsDecodeIndices.index_words
