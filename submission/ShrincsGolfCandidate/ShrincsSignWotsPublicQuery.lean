import ShrincsGolfCandidate.ShrincsSignWotsPublicCall
import ShrincsGolfCandidate.ShrincsSignChainQuery
import ShrincsGolfCandidate.ShrincsRvRebind
/-! Reuse the common helper's proven encoding for a public WOTS signing-chain step. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPublicQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv

open ShrincsSignWotsPublicCall (callHash)
open ShrincsSignChainQuery (baseExpr base_constant base_read)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def relocate (a : Word) : Word :=
  if a.toNat < 6000 then a
  else if a.toNat < 16770000 then a + (16776128 - 16770000)
  else if a.toNat < 16770616 then a + (16777096 - 16770600)
  else a + (16776344 - 16770616)

def inputMem (a : Word) : E :=
  ((readMem {} ⟨none, relocate a⟩ (callHash.res).st.mem).getD
    (.ld (.c (relocate a)), [])).1

def calledView (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash.res).st.regs.get inputMem s

def chainQuery (s : MachineState) : Query :=
  ShrincsKeygenChainQuery.chainQuery (calledView s)

theorem frame_read (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776128-648+8*i.val)⟩ (ShrincsSignWotsChainHash.frame.res).st.mem =
      some (ShrincsRvRebind.rebind (callHash.res).st.regs.get inputMem (baseExpr i), []) := by
  fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (i : Fin 8) :
    ((ShrincsSignWotsChainHash.frame.res).toState s).getMem (BitVec.ofNat 64 (16776128-648+8*i.val)) =
      (chainQuery s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (ShrincsSignWotsChainHash.frame.res) s (frame_read i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenChainHelper.frame.res
    (calledView s) (base_read i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash.res).st.regs.get inputMem s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenChainQuery.frame_word (calledView s) i)))

theorem frame_query (s : MachineState) :
    hashInput ((ShrincsSignWotsChainHash.frame.res).toState s) = chainQuery s := by
  have words : ((ShrincsSignWotsChainHash.frame.res).toState s).readWords (BitVec.ofNat 64 (16776128-648)) 8 =
      List.ofFn (fun i : Fin 8 => (chainQuery s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((ShrincsSignWotsChainHash.frame.res).toState s) (16776128-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s)))
  have h10 : ((ShrincsSignWotsChainHash.frame.res).toState s).getReg .x10 = BitVec.ofNat 64 (16776128-648) := by
    rfl
  have h11 : ((ShrincsSignWotsChainHash.frame.res).toState s).getReg .x11 = 64 := by rfl
  rw [hashInput_eq_words ((ShrincsSignWotsChainHash.frame.res).toState s) 0 h11 (by decide)
    (by rw [h10]; decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = chainQuery s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignWotsPublicQuery
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPublicQuery.frame_query
