import ShrincsGolfCandidate.ShrincsSignSecretHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenSecretQuery
import ShrincsGolfCandidate.ShrincsWordAssembly
import ShrincsGolfCandidate.ShrincsRvRelocate

/-! Exact signer secret-PRF frames, reusing checked key-generation word values. -/
namespace ShrincsGolfCandidate.ShrincsSignSecretQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack frame)
open ShrincsRvRelocate
open ShrincsRelocatedReads (constantReads)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The caller address and the helper scratch frame have distinct offsets. -/
def relocate (depth : Fin 10) (a : Word) : Word :=
  if a.toNat < 6000 then a else a + BitVec.ofNat 64 (stack depth) -
    (if a.toNat < 16770000 then 16770000 else 16770008)

def secretQuery (depth : Fin 10) (s : MachineState) : Query :=
  ShrincsKeygenSecretQuery.secretQuery (view (relocate depth) s)

def baseExpr (i : Fin 8) : E :=
  match i.val with
  | 0 => ShrincsLegacyKeygenSecretQuery.word0.res
  | 1 => ShrincsLegacyKeygenSecretQuery.word1.res
  | 2 => ShrincsLegacyKeygenSecretQuery.word2.res
  | 3 => ShrincsLegacyKeygenSecretQuery.word3.res
  | 4 => ShrincsLegacyKeygenSecretQuery.word4.res
  | 5 => ShrincsLegacyKeygenSecretQuery.word5.res
  | 6 => ShrincsLegacyKeygenSecretQuery.word6.res
  | _ => ShrincsLegacyKeygenSecretQuery.word7.res

theorem base_constant (i : Fin 8) : constantReads (baseExpr i) = true := by
  fin_cases i <;> rfl

theorem base_read (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (16769352+8*i.val)⟩ ShrincsLegacyKeygenLeafHash.frame.res.st.mem =
      some (baseExpr i, []) := by
  fin_cases i <;> shrincs_kernel_rfl

theorem frame_read (depth : Fin 10) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (frame depth).st.mem =
      some (remapLoads (relocate depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 10) (i : Fin 8) :
    ((frame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (secretQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (frame depth) s (frame_read depth i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenLeafHash.frame.res
    (view (relocate depth) s) (base_read i) (by simp [Oblig.all])
  have he := eval_remap (relocate depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenSecretQuery.frame_word (view (relocate depth) s) i)))

theorem frame_query (s : MachineState) (depth : Fin 10) :
    hashInput ((frame depth).toState s) = secretQuery depth s := by
  have words : ((frame depth).toState s).readWords (BitVec.ofNat 64 (stack depth-648)) 8 =
      List.ofFn (fun i : Fin 8 => (secretQuery depth s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((frame depth).toState s) (stack depth-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s depth)))
  have h10 : ((frame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
    fin_cases depth <;> rfl
  have h11 : ((frame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  rw [hashInput_eq_words ((frame depth).toState s) 0 h11 (by decide)
    (by rw [h10]; fin_cases depth <;> decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = secretQuery depth s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignSecretQuery
#print axioms ShrincsGolfCandidate.ShrincsSignSecretQuery.frame_query
