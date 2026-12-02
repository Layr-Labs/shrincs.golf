import ShrincsGolfCandidate.ShrincsSignPairHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairWords
import ShrincsGolfCandidate.ShrincsRvRelocate

/-! Exact signer XMSS parent-hash frames at every supported depth. -/
namespace ShrincsGolfCandidate.ShrincsSignPairQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPairHelper (stack frame)
open ShrincsRvRelocate
open ShrincsRelocatedReads (constantReads)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def relocate (depth : Fin 10) (a : Word) : Word :=
  a + BitVec.ofNat 64 (stack depth) - (if a.toNat < 16770720 then 16770720 else 16770728)

def pairQuery (depth : Fin 10) (s : MachineState) : Query :=
  ShrincsKeygenPairFrame.baseQuery (view (relocate depth) s)

abbrev baseExpr := ShrincsLegacyKeygenPairFrame.baseExpr

theorem base_constant (i : Fin 8) : constantReads (baseExpr i) = true := by
  fin_cases i <;> rfl

theorem frame_read (depth : Fin 10) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (frame depth).st.mem =
      some (remapLoads (relocate depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 10) (i : Fin 8) :
    ((frame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (pairQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (frame depth) s (frame_read depth i) (by simp [Oblig.all])
  have he := eval_remap (relocate depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (ShrincsLegacyKeygenPairWords.base_word (view (relocate depth) s) i))

theorem frame_query (s : MachineState) (depth : Fin 10) :
    hashInput ((frame depth).toState s) = pairQuery depth s := by
  have words : ((frame depth).toState s).readWords (BitVec.ofNat 64 (stack depth-648)) 8 =
      List.ofFn (fun i : Fin 8 => (pairQuery depth s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((frame depth).toState s) (stack depth-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s depth)))
  have h10 : ((frame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
    fin_cases depth <;> rfl
  have h11 : ((frame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  rw [hashInput_eq_words ((frame depth).toState s) 0 h11 (by decide)
    (by rw [h10]; fin_cases depth <;> decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = pairQuery depth s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignPairQuery
#print axioms ShrincsGolfCandidate.ShrincsSignPairQuery.frame_query
