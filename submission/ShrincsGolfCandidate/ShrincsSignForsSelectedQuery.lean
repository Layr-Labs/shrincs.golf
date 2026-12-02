import ShrincsGolfCandidate.ShrincsSignForsSelectedCall
import ShrincsGolfCandidate.ShrincsSignSecretQuery
import ShrincsGolfCandidate.ShrincsRvRebind
/-! Reuse the common helper's proven encoding for the selected FORS signing secret. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSelectedQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv

open ShrincsSignForsSelectedCall (callHash)
open ShrincsSignSecretQuery (baseExpr base_constant base_read)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def relocate (a : Word) : Word :=
  if a.toNat < 6000 then a else a + BitVec.ofNat 64 (16776128) -
    (if a.toNat < 16770000 then 16770000 else 16769960)

def inputMem (a : Word) : E :=
  ((readMem {} ⟨none, relocate a⟩ (callHash.res).st.mem).getD
    (.ld (.c (relocate a)), [])).1

def calledView (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash.res).st.regs.get inputMem s

def secretQuery (s : MachineState) : Query :=
  ShrincsKeygenSecretQuery.secretQuery (calledView s)

theorem frame_read (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776128-648+8*i.val)⟩ (ShrincsSignForsSecret.frame.res).st.mem =
      some (ShrincsRvRebind.rebind (callHash.res).st.regs.get inputMem (baseExpr i), []) := by
  fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (i : Fin 8) :
    ((ShrincsSignForsSecret.frame.res).toState s).getMem (BitVec.ofNat 64 (16776128-648+8*i.val)) =
      (secretQuery s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (ShrincsSignForsSecret.frame.res) s (frame_read i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenLeafHash.frame.res
    (calledView s) (base_read i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash.res).st.regs.get inputMem s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenSecretQuery.frame_word (calledView s) i)))

theorem frame_query (s : MachineState) :
    hashInput ((ShrincsSignForsSecret.frame.res).toState s) = secretQuery s := by
  have words : ((ShrincsSignForsSecret.frame.res).toState s).readWords (BitVec.ofNat 64 (16776128-648)) 8 =
      List.ofFn (fun i : Fin 8 => (secretQuery s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((ShrincsSignForsSecret.frame.res).toState s) (16776128-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s)))
  have h10 : ((ShrincsSignForsSecret.frame.res).toState s).getReg .x10 = BitVec.ofNat 64 (16776128-648) := by
    rfl
  have h11 : ((ShrincsSignForsSecret.frame.res).toState s).getReg .x11 = 64 := by rfl
  rw [hashInput_eq_words ((ShrincsSignForsSecret.frame.res).toState s) 0 h11 (by decide)
    (by rw [h10]; decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = secretQuery s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignForsSelectedQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsSelectedQuery.frame_query
