import ShrincsGolfCandidate.ShrincsSignForsSecretCall
import ShrincsGolfCandidate.ShrincsSignSecretQuery
import ShrincsGolfCandidate.ShrincsRvRebind
/-! Reuse the common helper's proven encoding for a complete signing FORS leaf call. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSecretQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack secretFrame)
open ShrincsSignForsSecretCall (callHash)
open ShrincsSignSecretQuery (baseExpr base_constant base_read)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def relocate (depth : Fin 13) (a : Word) : Word :=
  if a.toNat < 6000 then a else a + BitVec.ofNat 64 (stack depth) -
    (if a.toNat < 16770000 then 16770000 else 16769968)

def inputMem (depth : Fin 13) (a : Word) : E :=
  ((readMem {} ⟨none, relocate depth a⟩ (callHash depth).st.mem).getD
    (.ld (.c (relocate depth a)), [])).1

def calledView (depth : Fin 13) (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash depth).st.regs.get (inputMem depth) s

def secretQuery (depth : Fin 13) (s : MachineState) : Query :=
  ShrincsKeygenSecretQuery.secretQuery (calledView depth s)

theorem frame_read (depth : Fin 13) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (secretFrame depth).st.mem =
      some (ShrincsRvRebind.rebind (callHash depth).st.regs.get (inputMem depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 13) (i : Fin 8) :
    ((secretFrame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (secretQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (secretFrame depth) s (frame_read depth i) (by simp [Oblig.all])
  have hk := Result.toState_getMem_of_read ShrincsLegacyKeygenLeafHash.frame.res
    (calledView depth s) (base_read i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash depth).st.regs.get (inputMem depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (hk.symm.trans
    (ShrincsLegacyKeygenSecretQuery.frame_word (calledView depth s) i)))

theorem frame_query (s : MachineState) (depth : Fin 13) :
    hashInput ((secretFrame depth).toState s) = secretQuery depth s := by
  have words : ((secretFrame depth).toState s).readWords (BitVec.ofNat 64 (stack depth-648)) 8 =
      List.ofFn (fun i : Fin 8 => (secretQuery depth s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((secretFrame depth).toState s) (stack depth-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s depth)))
  have h10 : ((secretFrame depth).toState s).getReg .x10 = BitVec.ofNat 64 (stack depth-648) := by
    fin_cases depth <;> rfl
  have h11 : ((secretFrame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  rw [hashInput_eq_words ((secretFrame depth).toState s) 0 h11 (by decide)
    (by rw [h10]; fin_cases depth <;> decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = secretQuery depth s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

end ShrincsGolfCandidate.ShrincsSignForsSecretQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsSecretQuery.frame_query
