import ShrincsGolfCandidate.ShrincsKeygenPairExecution
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage
import ShrincsGolfCandidate.ShrincsLegacyKeygenChainHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenLeafHash
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairHelper

/-! Every key-generation hash helper returns the low 128 bits of its answer. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem low_of_expr (r : Result) (e : E) (he : r.st.regs.get .x10 = e)
    (s : MachineState) : (r.toState s).getReg .x10 = e.eval s := by
  change (r.st.regs.get .x10).eval s = _
  rw [he]

private theorem high_of_expr (r : Result) (e : E) (he : r.st.regs.get .x11 = e)
    (s : MachineState) : (r.toState s).getReg .x11 = e.eval s := by
  change (r.st.regs.get .x11).eval s = _
  rw [he]

shrincs_expr lowExpr := ShrincsLegacyKeygenCompressHelper.returnNode.res.st.regs.get .x10

theorem low_result (s : MachineState) :
    (ShrincsLegacyKeygenCompressHelper.returnNode.res.toState s).getReg .x10 = s.getMem 16769320#64 := by
  rw [low_of_expr _ _ lowExpr]
  norm_num [lowExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

shrincs_expr highExpr := ShrincsLegacyKeygenCompressHelper.returnNode.res.st.regs.get .x11

theorem high_result (s : MachineState) :
    (ShrincsLegacyKeygenCompressHelper.returnNode.res.toState s).getReg .x11 = s.getMem 16769328#64 := by
  rw [high_of_expr _ _ highExpr]
  norm_num [highExpr.res, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

private theorem hash_words (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = 16769320) (i : Fin 2) :
    (writeHash s a).getMem (BitVec.ofNat 64 (16769320+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases i <;>
    norm_num only [Nat.reduceMul, Nat.reduceAdd] <;>
    norm_num [MachineState.getMem, MachineState.setMem] <;>
    simp (disch := decide) only [if_pos, if_neg]

private theorem returned_word (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = 16769320) (r : Result)
    (hlo : ∀ t, (r.toState t).getReg .x10 = t.getMem 16769320#64)
    (hhi : ∀ t, (r.toState t).getReg .x11 = t.getMem 16769328#64) :
    (r.toState (writeHash s a)).getReg .x11 ++
      (r.toState (writeHash s a)).getReg .x10 = a.extractLsb' 0 128 := by
  rw [hhi, hlo]
  have h0 : (writeHash s a).getMem 16769320#64 = a.extractLsb' 0 64 :=
    hash_words s a hout ⟨0, by decide⟩
  have h1 : (writeHash s a).getMem 16769328#64 = a.extractLsb' 64 64 :=
    hash_words s a hout ⟨1, by decide⟩
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

theorem compress_node (s : MachineState) (a : BitVec 256) :
    (ShrincsLegacyKeygenCompressHelper.returned s a).getReg .x11 ++
      (ShrincsLegacyKeygenCompressHelper.returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  exact returned_word (ShrincsLegacyKeygenCompressHelper.frame.res.toState s) a rfl
    ShrincsLegacyKeygenCompressHelper.returnNode.res low_result high_result

theorem secret_node (s : MachineState) (a : BitVec 256) :
    (ShrincsLegacyKeygenLeafHash.returned s a).getReg .x11 ++
      (ShrincsLegacyKeygenLeafHash.returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  exact returned_word (ShrincsLegacyKeygenLeafHash.frame.res.toState s) a rfl
    ShrincsLegacyKeygenLeafHash.returnNode.res low_result high_result

theorem chain_node (s : MachineState) (a : BitVec 256) :
    (ShrincsLegacyKeygenChainHelper.returned s a).getReg .x11 ++
      (ShrincsLegacyKeygenChainHelper.returned s a).getReg .x10 = a.extractLsb' 0 128 := by
  exact returned_word (ShrincsLegacyKeygenChainHelper.frame.res.toState s) a rfl
    ShrincsLegacyKeygenChainHelper.returnNode.res low_result high_result

shrincs_expr pairLow0 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨0, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh0 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨0, by decide⟩).st.regs.get .x11
shrincs_expr pairLow1 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨1, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh1 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨1, by decide⟩).st.regs.get .x11
shrincs_expr pairLow2 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨2, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh2 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨2, by decide⟩).st.regs.get .x11
shrincs_expr pairLow3 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨3, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh3 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨3, by decide⟩).st.regs.get .x11
shrincs_expr pairLow4 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨4, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh4 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨4, by decide⟩).st.regs.get .x11
shrincs_expr pairLow5 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨5, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh5 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨5, by decide⟩).st.regs.get .x11
shrincs_expr pairLow6 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨6, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh6 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨6, by decide⟩).st.regs.get .x11
shrincs_expr pairLow7 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨7, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh7 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨7, by decide⟩).st.regs.get .x11
shrincs_expr pairLow8 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨8, by decide⟩).st.regs.get .x10
shrincs_expr pairHigh8 := (ShrincsLegacyKeygenPairHelper.returnNode ⟨8, by decide⟩).st.regs.get .x11

private def pairLowExpr (height : Fin 9) : E :=
  match height.val with
  | 0 => pairLow0.res
  | 1 => pairLow1.res
  | 2 => pairLow2.res
  | 3 => pairLow3.res
  | 4 => pairLow4.res
  | 5 => pairLow5.res
  | 6 => pairLow6.res
  | 7 => pairLow7.res
  | _ => pairLow8.res

private theorem pair_low_expr (height : Fin 9) :
    (ShrincsLegacyKeygenPairHelper.returnNode height).st.regs.get .x10 = pairLowExpr height := by
  fin_cases height
  · exact pairLow0
  · exact pairLow1
  · exact pairLow2
  · exact pairLow3
  · exact pairLow4
  · exact pairLow5
  · exact pairLow6
  · exact pairLow7
  · exact pairLow8

theorem pair_low (s : MachineState) (height : Fin 9) :
    ((ShrincsLegacyKeygenPairHelper.returnNode height).toState s).getReg .x10 =
      s.getMem (BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-680)) := by
  rw [low_of_expr _ _ (pair_low_expr height)]
  fin_cases height
  · norm_num [pairLowExpr, pairLow0.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow1.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow2.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow3.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow4.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow5.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow6.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow7.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairLowExpr, pairLow8.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

private def pairHighExpr (height : Fin 9) : E :=
  match height.val with
  | 0 => pairHigh0.res
  | 1 => pairHigh1.res
  | 2 => pairHigh2.res
  | 3 => pairHigh3.res
  | 4 => pairHigh4.res
  | 5 => pairHigh5.res
  | 6 => pairHigh6.res
  | 7 => pairHigh7.res
  | _ => pairHigh8.res

private theorem pair_high_expr (height : Fin 9) :
    (ShrincsLegacyKeygenPairHelper.returnNode height).st.regs.get .x11 = pairHighExpr height := by
  fin_cases height
  · exact pairHigh0
  · exact pairHigh1
  · exact pairHigh2
  · exact pairHigh3
  · exact pairHigh4
  · exact pairHigh5
  · exact pairHigh6
  · exact pairHigh7
  · exact pairHigh8

theorem pair_high (s : MachineState) (height : Fin 9) :
    ((ShrincsLegacyKeygenPairHelper.returnNode height).toState s).getReg .x11 =
      s.getMem (BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-672)) := by
  rw [high_of_expr _ _ (pair_high_expr height)]
  fin_cases height
  · norm_num [pairHighExpr, pairHigh0.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh1.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh2.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh3.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh4.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh5.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh6.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh7.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp
  · norm_num [pairHighExpr, pairHigh8.res, ShrincsLegacyKeygenPairHelper.stack,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset]
    simp only [extractByte, replaceByte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

theorem pair_hash_words (s : MachineState) (height : Fin 9) (a : BitVec 256) (i : Fin 2) :
    (ShrincsLegacyKeygenPairHelper.afterHash height s a).getMem
      (BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-680+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  have hout : ((ShrincsLegacyKeygenPairHelper.frame height).toState s).getReg .x12 =
      BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-680) := by fin_cases height <;> rfl
  unfold ShrincsLegacyKeygenPairHelper.afterHash
  generalize ht : (ShrincsLegacyKeygenPairHelper.frame height).toState s = t at hout ⊢
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases height <;> fin_cases i <;>
    norm_num only [ShrincsLegacyKeygenPairHelper.stack, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] <;>
    norm_num [MachineState.getMem, MachineState.setMem] <;>
    simp (disch := decide) only [if_pos, if_neg]

private theorem pair_return_words (t : MachineState) (height : Fin 9) (a : BitVec 256)
    (h0 : t.getMem (BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-680)) =
      a.extractLsb' 0 64)
    (h1 : t.getMem (BitVec.ofNat 64 (ShrincsLegacyKeygenPairHelper.stack height-672)) =
      a.extractLsb' 64 64) :
    ((ShrincsLegacyKeygenPairHelper.returnNode height).toState t).getReg .x11 ++
      ((ShrincsLegacyKeygenPairHelper.returnNode height).toState t).getReg .x10 =
        a.extractLsb' 0 128 := by
  rw [pair_high, pair_low, h0, h1,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

theorem pair_node (s : MachineState) (height : Fin 9) (a : BitVec 256) :
    (ShrincsLegacyKeygenPairHelper.returned height s a).getReg .x11 ++
      (ShrincsLegacyKeygenPairHelper.returned height s a).getReg .x10 = a.extractLsb' 0 128 := by
  have h0 := pair_hash_words s height a ⟨0, by decide⟩
  have h1 := pair_hash_words s height a ⟨1, by decide⟩
  have he : ShrincsLegacyKeygenPairHelper.stack height-680+8 =
      ShrincsLegacyKeygenPairHelper.stack height-672 := by
    unfold ShrincsLegacyKeygenPairHelper.stack
    omega
  norm_num only [Nat.reduceMul, Nat.add_zero] at h0 h1
  rw [he] at h1
  exact pair_return_words (ShrincsLegacyKeygenPairHelper.afterHash height s a) height a h0 h1

end ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn.compress_node
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn.secret_node
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn.chain_node
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn.pair_node
