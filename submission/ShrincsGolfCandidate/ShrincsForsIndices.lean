import ShrincsGolfCandidate.ShrincsDigestPosition

/-!
# FORS index decoding

The ten 13-bit FORS indices are read from the message digest in big-endian bit
order. This module connects that representation to the compiled decoder.
-/
namespace ShrincsGolfCandidate.ShrincsForsIndices
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsVerifyDigest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The first 17 bytes in their big-endian numeric order. -/
def digestBits (a : BitVec 256) : BitVec 136 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++
  a.extractLsb' 24 8 ++ a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++
  a.extractLsb' 48 8 ++ a.extractLsb' 56 8 ++ a.extractLsb' 64 8 ++
  a.extractLsb' 72 8 ++ a.extractLsb' 80 8 ++ a.extractLsb' 88 8 ++
  a.extractLsb' 96 8 ++ a.extractLsb' 104 8 ++ a.extractLsb' 112 8 ++
  a.extractLsb' 120 8 ++ a.extractLsb' 128 8

def indexBits (a : BitVec 256) (i : Fin 10) : BitVec 32 :=
  ((digestBits a).extractLsb' (136 - 13 * (i.val + 1)) 13).setWidth 32

shrincs_expr index0 :=
  ((readMem {} ⟨none, 16776304⟩ decodeDigest.res.st.mem).getD (.c 0, [])).1
shrincs_expr index1 :=
  ((readMem {} ⟨none, 16776312⟩ decodeDigest.res.st.mem).getD (.c 0, [])).1
shrincs_expr index2 :=
  ((readMem {} ⟨none, 16776320⟩ decodeDigest.res.st.mem).getD (.c 0, [])).1
shrincs_expr index3 :=
  ((readMem {} ⟨none, 16776328⟩ decodeDigest.res.st.mem).getD (.c 0, [])).1
shrincs_expr index4 :=
  ((readMem {} ⟨none, 16776336⟩ decodeDigest.res.st.mem).getD (.c 0, [])).1

private def indexExpr (i : Fin 5) : E :=
  match i.val with
  | 0 => index0.res
  | 1 => index1.res
  | 2 => index2.res
  | 3 => index3.res
  | _ => index4.res

private theorem index_read (i : Fin 5) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776304 + 8 * i.val)⟩ decodeDigest.res.st.mem =
      some (indexExpr i, []) := by
  fin_cases i <;> first
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index0
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index1
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index2
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index3
  | exact congrArg (fun e => some (e, ([] : List Oblig))) index4

theorem after_words (s : MachineState) (a : BitVec 256) (i : Fin 4) :
    (afterDigest s a).getMem (BitVec.ofNat 64 (16777064 + 8 * i.val)) =
      a.extractLsb' (64 * i.val) 64 := by
  change ((((ShrincsVerifyEntry.prepare.res.toState s).setMem 16777064#64
    (a.extractLsb' 0 64)).setMem 16777072#64 (a.extractLsb' 64 64)).setMem
    16777080#64 (a.extractLsb' 128 64) |>.setMem
    16777088#64 (a.extractLsb' 192 64)).getMem _ = _
  fin_cases i <;> simp

/-- Each machine word contains two consecutive, zero-extended 13-bit indices. -/
theorem index_words (s : MachineState) (a : BitVec 256) (i : Fin 5) :
    (decodeDigest.res.toState (afterDigest s a)).getMem
      (BitVec.ofNat 64 (16776304 + 8 * i.val)) =
      indexBits a ⟨2 * i.val + 1, by omega⟩ ++ indexBits a ⟨2 * i.val, by omega⟩ := by
  have h := Result.toState_getMem_of_read decodeDigest.res (afterDigest s a)
    (index_read i) (by simp [Oblig.all])
  change (decodeDigest.res.toState (afterDigest s a)).getMem
    (BitVec.ofNat 64 (16776304 + 8 * i.val)) = (indexExpr i).eval (afterDigest s a) at h
  rw [h]
  have h0 : (afterDigest s a).getMem 16777064#64 = a.extractLsb' 0 64 := after_words s a ⟨0, by decide⟩
  have h1 : (afterDigest s a).getMem 16777072#64 = a.extractLsb' 64 64 := after_words s a ⟨1, by decide⟩
  have h2 : (afterDigest s a).getMem 16777080#64 = a.extractLsb' 128 64 := after_words s a ⟨2, by decide⟩
  have h3 : (afterDigest s a).getMem 16777088#64 = a.extractLsb' 192 64 := after_words s a ⟨3, by decide⟩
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

end ShrincsGolfCandidate.ShrincsForsIndices

#print axioms ShrincsGolfCandidate.ShrincsForsIndices.index_words
