import ShrincsGolfCandidate.ShrincsSignForsRecoveryLeaf
import ShrincsGolfCandidate.ShrincsSignChainQuery
import ShrincsGolfCandidate.ShrincsRvRebind
/-! Reuse the common helper's proven encoding for the signer’s FORS recovery leaf hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryLeaf (entry frame)
open ShrincsSignChainQuery (baseExpr base_constant base_read)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

shrincs_block call0 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 0)
shrincs_block call1 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 1)
shrincs_block call2 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 2)
shrincs_block call3 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 3)
shrincs_block call4 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 4)
shrincs_block call5 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 5)
shrincs_block call6 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 6)
shrincs_block call7 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 7)
shrincs_block call8 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 8)
shrincs_block call9 := pathRun {} ShrincsMachine.signImage 7832 50 5812 (entry 9)

def callHash (j : Fin 10) : Result :=
  match j.val with
  | 0 => call0.res
  | 1 => call1.res
  | 2 => call2.res
  | 3 => call3.res
  | 4 => call4.res
  | 5 => call5.res
  | 6 => call6.res
  | 7 => call7.res
  | 8 => call8.res
  | _ => call9.res

def relocate (j : Fin 10) (a : Word) : Word :=
  if a.toNat < 6000 then a else
  if a.toNat < 16770000 then a+6128 else
  if a.toNat < 16770616 then a-16770600+BitVec.ofNat 64 (240+224*j.val) else a+5728

def inputMem (j : Fin 10) (a : Word) : E :=
  ((readMem {} ⟨none, relocate j a⟩ (callHash j).st.mem).getD
    (.ld (.c (relocate j a)), [])).1

def calledView (j : Fin 10) (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash j).st.regs.get (inputMem j) s

def leafQuery (j : Fin 10) (s : MachineState) : Query :=
  ShrincsKeygenChainQuery.chainQuery (calledView j s)

theorem frame_read (j : Fin 10) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (16775480+8*i.val)⟩ (frame j).st.mem =
      some (ShrincsRvRebind.rebind (callHash j).st.regs.get (inputMem j) (baseExpr i), []) := by
  fin_cases j <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (j : Fin 10) (i : Fin 8) :
    ((frame j).toState s).getMem (BitVec.ofNat 64 (16775480+8*i.val)) =
      (leafQuery j s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (frame j) s (frame_read j i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenChainHelper.frame.res
    (calledView j s) (base_read i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash j).st.regs.get (inputMem j) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenChainQuery.frame_word (calledView j s) i)))

theorem frame_query (s : MachineState) (j : Fin 10) :
    hashInput ((frame j).toState s) = leafQuery j s := by
  have words : ((frame j).toState s).readWords (BitVec.ofNat 64 (16775480)) 8 =
      List.ofFn (fun i : Fin 8 => (leafQuery j s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((frame j).toState s) (16775480) 8).trans
      (congrArg List.ofFn (funext (frame_word s j)))
  have h10 : ((frame j).toState s).getReg .x10 = BitVec.ofNat 64 (16775480) := by
    fin_cases j <;> rfl
  have h11 : ((frame j).toState s).getReg .x11 = 64 := by fin_cases j <;> rfl
  rw [hashInput_eq_words ((frame j).toState s) 0 h11 (by decide)
    (by rw [h10]; decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = leafQuery j s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafQuery.frame_query
