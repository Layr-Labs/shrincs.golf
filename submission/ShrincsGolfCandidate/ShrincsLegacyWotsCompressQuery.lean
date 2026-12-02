import ShrincsGolfCandidate.ShrincsWotsCompressQuery
import ShrincsGolfCandidate.ShrincsLegacyWotsCompressHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery

/-! The original verifier compression frame, related to the original key-generation frame. -/
namespace ShrincsGolfCandidate.ShrincsLegacyWotsCompressQuery
open ShrincsWotsCompressQuery (mapping mapped query)
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000




private theorem constant_reads (i : Fin 80) :
    ShrincsRelocatedReads.constantReads (ShrincsLegacyKeygenCompressFrame.frameExpr i) = true := by
  fin_cases i <;> rfl

private theorem frame_read (i : Fin 80) :
    readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩ ShrincsLegacyWotsCompressHelper.frame.res.st.mem =
      some (ShrincsMappedReads.rename mapping (ShrincsLegacyKeygenCompressFrame.frameExpr i), []) := by
  fin_cases i <;> rfl

theorem frame_word (s : MachineState) (i : Fin 80) :
    (ShrincsLegacyWotsCompressHelper.frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) =
      (query s).2.extractLsb' (64*i.val) 64 := by
  have h := Result.toState_getMem_of_read ShrincsLegacyWotsCompressHelper.frame.res s (frame_read i)
    (by simp [Oblig.all])
  exact h.trans ((ShrincsMappedReads.rename_eval _ s mapping (constant_reads i)).trans
    ((ShrincsLegacyKeygenCompressFrame.frame_word_expr (mapped s) i).symm.trans
    (ShrincsLegacyKeygenCompressQuery.frame_word (mapped s) i)))

theorem frame_query (s : MachineState) :
    hashInput (ShrincsLegacyWotsCompressHelper.frame.res.toState s) = query s := by
  have words : (ShrincsLegacyWotsCompressHelper.frame.res.toState s).readWords 16775640 80 =
      List.ofFn (fun i : Fin 80 => (query s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn (ShrincsLegacyWotsCompressHelper.frame.res.toState s) 16775640 80).trans
      (congrArg List.ofFn (funext (frame_word s)))
  rw [hashInput_eq_words (ShrincsLegacyWotsCompressHelper.frame.res.toState s) 9 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 9 ((ShrincsLegacyWotsCompressHelper.frame.res.toState s).readWords 16775640 80) = query s
  rw [words]
  change (⟨9, BitVec.ofNat 5120 (wordsToNat _)⟩ : Query) = query s
  rw [ShrincsWordAssembly.word_slices (n := 80)]
  rfl

end ShrincsGolfCandidate.ShrincsLegacyWotsCompressQuery
#print axioms ShrincsGolfCandidate.ShrincsLegacyWotsCompressQuery.frame_query
