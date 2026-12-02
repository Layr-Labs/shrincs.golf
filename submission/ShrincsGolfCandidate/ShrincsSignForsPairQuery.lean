import ShrincsGolfCandidate.ShrincsSignForsPairCall
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairWords
import ShrincsGolfCandidate.ShrincsRvRebind
/-! The complete compiled FORS parent call reuses the common pair-hash wire proof. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPairQuery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsPair (frame)
open ShrincsSignForsPairCall (callHash)
open ShrincsLegacyKeygenPairFrame (baseExpr)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def relocate (depth : Fin 13) (a : Word) : Word :=
  a + BitVec.ofNat 64 (stack depth) -
    (if a.toNat < 16770720 then 16770720 else
      if a.toNat < 16771336 then 16770656 else 16771264)

def inputMem (depth : Fin 13) (a : Word) : E :=
  ((readMem {} ⟨none, relocate depth a⟩ (callHash depth).st.mem).getD
    (.ld (.c (relocate depth a)), [])).1

def calledView (depth : Fin 13) (s : MachineState) : MachineState :=
  ShrincsRvRebind.view (callHash depth).st.regs.get (inputMem depth) s

def pairQuery (depth : Fin 13) (s : MachineState) : Query :=
  ShrincsKeygenPairFrame.baseQuery (calledView depth s)

theorem base_constant (i : Fin 8) : ShrincsRelocatedReads.constantReads (baseExpr i) = true := by
  fin_cases i <;> rfl

theorem frame_read (depth : Fin 13) (i : Fin 8) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth-648+8*i.val)⟩ (frame depth).st.mem =
      some (ShrincsRvRebind.rebind (callHash depth).st.regs.get (inputMem depth) (baseExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem frame_word (s : MachineState) (depth : Fin 13) (i : Fin 8) :
    ((frame depth).toState s).getMem (BitVec.ofNat 64 (stack depth-648+8*i.val)) =
      (pairQuery depth s).2.extractLsb' (64*i.val) 64 := by
  have hs := Result.toState_getMem_of_read (frame depth) s (frame_read depth i) (by simp [Oblig.all])
  have he := ShrincsRvRebind.eval_rebind (callHash depth).st.regs.get (inputMem depth) s (baseExpr i) (base_constant i)
  exact hs.trans (he.trans (ShrincsLegacyKeygenPairWords.base_word (calledView depth s) i))

theorem frame_query (s : MachineState) (depth : Fin 13) :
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

end ShrincsGolfCandidate.ShrincsSignForsPairQuery
#print axioms ShrincsGolfCandidate.ShrincsSignForsPairQuery.frame_query
