import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressWords0
import ShrincsGolfCandidate.ShrincsLegacyKeygenShiftedWord
import ShrincsGolfCandidate.ShrincsKeygenQuerySlices
import ShrincsGolfCandidate.ShrincsWordAssembly
import ShrincsGolfCandidate.ShrincsLegacyKeygenImage
import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressHelper

/-! Exact HASH request for the compiled key-generation WOTS compression helper. -/
namespace ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLegacyKeygenCompressHelper ShrincsLegacyKeygenCompressFrame
open ShrincsKeygenCompressFrame (low32 high32 packedAddress payload compressQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem frame_word (s : MachineState) (i : Fin 80) :
    (frame.res.toState s).getMem (BitVec.ofNat 64 (16769352+8*i.val)) =
      (compressQuery s).2.extractLsb' (64*i.val) 64 := by
  rcases i with ⟨i, hi⟩
  dsimp only
  by_cases hfirst : i < 4
  · interval_cases i
    · exact ShrincsLegacyKeygenCompressWords0.word0 s
    · exact ShrincsLegacyKeygenCompressWords0.word1 s
    · exact ShrincsLegacyKeygenCompressWords0.word2 s
    · exact ShrincsLegacyKeygenCompressWords0.word3 s
  · by_cases hdata : i < 73
    · have hj : i-4+4 = i := by omega
      exact (hj ▸ ShrincsLegacyKeygenShiftedWord.frame_word_data s ⟨i-4, by omega⟩).trans
        (hj ▸ (ShrincsKeygenQuerySlices.query_data_word s ⟨i-4, by omega⟩).symm)
    · by_cases hlast : i = 73
      · subst i
        exact (ShrincsLegacyKeygenShiftedWord.frame_word_last s).trans
          (ShrincsKeygenQuerySlices.query_last_word s).symm
      · have hj : i-74+74 = i := by omega
        exact (hj ▸ ShrincsLegacyKeygenShiftedWord.frame_word_padding s ⟨i-74, by omega⟩).trans
          (hj ▸ (ShrincsKeygenQuerySlices.query_padding_word s ⟨i-74, by omega⟩).symm)

theorem frame_query (s : MachineState) : hashInput (frame.res.toState s) = compressQuery s := by
  have words : (frame.res.toState s).readWords 16769352 80 =
      List.ofFn (fun i : Fin 80 => (compressQuery s).2.extractLsb' (64*i.val) 64) := by
    exact (ShrincsWordAssembly.readWords_ofFn (frame.res.toState s) 16769352 80).trans
      (congrArg List.ofFn (funext (frame_word s)))
  rw [hashInput_eq_words (frame.res.toState s) 9 rfl (by decide)
    (by change 16769352 % 8 = 0; decide)]
  change queryOfWords 9 ((frame.res.toState s).readWords 16769352 80) = compressQuery s
  rw [words]
  change (⟨9, BitVec.ofNat 5120 (wordsToNat _)⟩ : Query) = compressQuery s
  rw [ShrincsWordAssembly.word_slices (n := 80)]
  rfl

theorem execute_helper (s : MachineState) (fuel : Nat) :
    execute ShrincsLegacyKeygenImage.image (fuel+7959) (helperEntry.toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (compressQuery s)
      (fun r : Execution => r.charge 10958 10) <$>
        execute ShrincsLegacyKeygenImage.image fuel (returned s answer)) := by
  rw [ShrincsLegacyKeygenCompressHelper.execute_helper, frame_query]
end ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery.frame_query
#print axioms ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery.execute_helper
