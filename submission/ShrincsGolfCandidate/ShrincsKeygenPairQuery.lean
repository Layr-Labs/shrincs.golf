import ShrincsGolfCandidate.ShrincsKeygenPairWords
/-! Exact parent-hash requests at all key-generation tree heights. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack frame)
open ShrincsKeygenPairFrame ShrincsRelocatedReads
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem frame_word (s : MachineState) (height : Fin 9) (i : Fin 8) :
    ((frame height).toState s).getMem (BitVec.ofNat 64 (stack height-648+8*i.val)) =
      (pairQuery height s).2.extractLsb' (64*i.val) 64 :=
  (frame_word_expr s height i).trans
    (ShrincsKeygenPairWords.base_word (shifted s (BitVec.ofNat 64 (720*height.val))) i)

theorem frame_query (s : MachineState) (height : Fin 9) :
    hashInput ((frame height).toState s) = pairQuery height s := by
  have words : ((frame height).toState s).readWords (BitVec.ofNat 64 (stack height-648)) 8 =
      List.ofFn (fun i : Fin 8 => (pairQuery height s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn ((frame height).toState s) (stack height-648) 8).trans
      (congrArg List.ofFn (funext (frame_word s height)))
  have h10 : ((frame height).toState s).getReg .x10 = BitVec.ofNat 64 (stack height-648) := by
    fin_cases height <;> rfl
  have h11 : ((frame height).toState s).getReg .x11 = 64 := by fin_cases height <;> rfl
  rw [hashInput_eq_words ((frame height).toState s) 0 h11 (by decide)
    (by rw [h10]; fin_cases height <;> decide), h10, words]
  change (⟨0, BitVec.ofNat 512 (wordsToNat _)⟩ : Query) = pairQuery height s
  rw [ShrincsWordAssembly.word_slices (n := 8)]
  rfl

theorem execute_helper (height : Fin 9) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.keygenImage (fuel+951) ((ShrincsKeygenPairHelper.entry height).toState s 5036) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (pairQuery height s)
      (fun r : Execution => r.charge 1250 1) <$>
        execute ShrincsMachine.keygenImage fuel (ShrincsKeygenPairHelper.returned height s answer)) := by
  rw [ShrincsKeygenPairHelper.execute_helper, frame_query]
end ShrincsGolfCandidate.ShrincsKeygenPairQuery
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairQuery.frame_query
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairQuery.execute_helper
