import ShrincsGolfCandidate.ShrincsSignForsLeafCall
import ShrincsGolfCandidate.ShrincsSignChainQuery
import ShrincsGolfCandidate.ShrincsRvRebind
/-! Reuse the common helper's proven encoding for the signing FORS public leaf hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack leafFrame)
open ShrincsSignForsLeafCall (callHash)
open ShrincsSignChainQuery (baseExpr base_constant base_read)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def relocate (depth : Fin 13) (a : Word) : Word :=
  if a.toNat < 6000 then a else a + BitVec.ofNat 64 (stack depth) -
    (if a.toNat < 16770000 then 16770000 else (if a.toNat < 16770616 then 16770496 else 16770608))

def inputMem (depth : Fin 13) (a : Word) : E :=
  ((readMem {} ⟨none, relocate depth a⟩ (callHash depth).st.mem).getD
    (.ld (.c (relocate depth a)), [])).1

def calledView (depth : Fin 13) (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash depth).st.regs.get (inputMem depth) s

def leafQuery (depth : Fin 13) (s : MachineState) : Query :=
  ShrincsKeygenChainQuery.chainQuery (calledView depth s)

theorem frame_read (depth : Fin 13) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (leafFrame depth).st.mem =
      some (ShrincsRvRebind.rebind (callHash depth).st.regs.get (inputMem depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 13) (i : Fin 8) :
    ((leafFrame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (leafQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (leafFrame depth) s (frame_read depth i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenChainHelper.frame.res
    (calledView depth s) (base_read i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash depth).st.regs.get (inputMem depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenChainQuery.frame_word (calledView depth s) i)))

theorem frame_query (s : MachineState) (depth : Fin 13) :
    hashInput ((leafFrame depth).toState s) = leafQuery depth s := by
  have words : ((leafFrame depth).toState s).readWords (BitVec.ofNat 64 (stack depth-648)) 8 =
      List.ofFn (fun i : Fin 8 => (leafQuery depth s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((leafFrame depth).toState s) (stack depth-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s depth)))
  have h10 : ((leafFrame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
    fin_cases depth <;> rfl
  have h11 : ((leafFrame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  rw [hashInput_eq_words ((leafFrame depth).toState s) 0 h11 (by decide)
    (by rw [h10]; fin_cases depth <;> decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = leafQuery depth s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignForsLeafQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafQuery.frame_query
