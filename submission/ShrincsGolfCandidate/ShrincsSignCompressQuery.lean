import ShrincsGolfCandidate.ShrincsSignCompressHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenCompressQuery
import ShrincsGolfCandidate.ShrincsWordAssembly
import ShrincsGolfCandidate.ShrincsSignSecretQuery

/-! Exact signer WOTS compression frames, reusing checked key-generation word values. -/
namespace ShrincsGolfCandidate.ShrincsSignCompressQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignCompressHelper (stack frame)
open ShrincsRvRelocate
open ShrincsRelocatedReads (constantReads)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev relocate := ShrincsSignSecretQuery.relocate

def compressQuery (depth : Fin 10) (s : MachineState) : Query :=
  ShrincsKeygenCompressFrame.compressQuery (view (relocate depth) s)

abbrev baseExpr := ShrincsLegacyKeygenCompressFrame.frameExpr

theorem base_constant (i : Fin 80) : constantReads (baseExpr i) = true := by
  fin_cases i <;> rfl


theorem frame_read (depth : Fin 10) (i : Fin 80) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (frame depth).st.mem =
      some (remapLoads (relocate depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 10) (i : Fin 80) :
    ((frame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (compressQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (frame depth) s (frame_read depth i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenCompressHelper.frame.res
    (view (relocate depth) s) (ShrincsLegacyKeygenCompressFrame.frame_read i) (by simp [Oblig.all])
  have he := eval_remap (relocate depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenCompressQuery.frame_word (view (relocate depth) s) i)))

theorem frame_query (s : MachineState) (depth : Fin 10) :
    hashInput ((frame depth).toState s) = compressQuery depth s := by
  have words : ((frame depth).toState s).readWords (BitVec.ofNat 64 (stack depth-648)) 80 =
      List.ofFn (fun i : Fin 80 => (compressQuery depth s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((frame depth).toState s) (stack depth-648) 80).trans
      (congrArg List.ofFn (funext (frame_word s depth)))
  have h10 : ((frame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
    fin_cases depth <;> rfl
  have h11 : ((frame depth).toState s).getReg .x11 = 640 := by fin_cases depth <;> rfl
  rw [hashInput_eq_words ((frame depth).toState s) 9 h11 (by decide)
    (by rw [h10]; fin_cases depth <;> decide), h10, words]
  change (⟨9, BitVec.ofNat 5120 (wordsToNat _)⟩ : Query) = compressQuery depth s
  rw [ShrincsWordAssembly.word_slices (n := 80)]
  rfl

end ShrincsGolfCandidate.ShrincsSignCompressQuery
#print axioms ShrincsGolfCandidate.ShrincsSignCompressQuery.frame_query
