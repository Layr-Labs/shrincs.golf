import ShrincsGolfCandidate.BigRung.M.Grouped.TailRead
import ShrincsGolfCandidate.BigRung.M.Grouped.TailArithmetic

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

attribute [local irreducible] readBuffer GroupedWire.pack GroupedWire.expand0
  MachineState.getMem MachineState.getByte BitVec.getLsbD

private theorem lt_tail {a : Word} (h : a.toNat < 5328) :
    a ≠ 5352 ∧ a ≠ 5344 ∧ a ≠ 5336 ∧ a ≠ 5328 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> contradiction

private theorem compress_pre {s t : MachineState} (h : ∀ a, t.getMem a = compressMemory s a)
    (i : Nat) (hi : i<26240) :
    (readBuffer t 2048 3307).getLsbD i = (GroupedWire.pack (readBuffer s 2048 3312)).getLsbD i := by
  apply Eq.trans (commonPrefix (s:=s) (t:=t) ?_ i hi) (GroupedWire.pack_prefix (readBuffer s 2048 3312) i hi).symm
  intro a ha
  obtain ⟨w,z,y,x⟩ := lt_tail ha
  simp only [h,compressMemory,if_neg w,if_neg z,if_neg y,if_neg x]

private theorem expand_pre {s t : MachineState} (h : ∀ a, t.getMem a = expandMemory s a)
    (i : Nat) (hi : i<26240) :
    (readBuffer t 2048 3312).getLsbD i = (GroupedWire.expand0 (readBuffer s 2048 3307)).getLsbD i := by
  apply Eq.trans (commonPrefix (s:=t) (t:=s) ?_ i hi).symm (GroupedWire.expand0_prefix (readBuffer s 2048 3307) i hi).symm
  intro a ha
  obtain ⟨w,z,y,x⟩ := lt_tail ha
  simp only [h,expandMemory,if_neg w,if_neg z,if_neg y,if_neg x]


theorem compress_buffer {s t : MachineState} (h : ∀ a, t.getMem a = compressMemory s a) :
    readBuffer t 2048 3307 = GroupedWire.pack (readBuffer s 2048 3312) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases small : i < 26240
  · exact compress_pre h i small
  · let j := i-26240
    have hj : j < 216 := by dsimp [j]; change i < 26456 at hi; omega
    have eq : i = 26240+j := by dsimp [j]; omega
    have result := congrArg (fun x : BitVec 216 => x.getLsbD j)
      (GroupedWire.pack_tail (readBuffer s 2048 3312))
    change (GroupedWire.pack (readBuffer s 2048 3312) |>.extractLsb' 26240 216).getLsbD j = _ at result
    rw [BitVec.getLsbD_extractLsb',show decide (j < 216) = true from decide_eq_true hj,Bool.true_and,
      longTail,← packNative_eq] at result
    rw [eq,tailBit _ _ _ (by decide) (by omega),compressLane _ _ h _ (by omega)]
    exact result.symm

theorem expand_buffer {s t : MachineState} (h : ∀ a, t.getMem a = expandMemory s a) :
    readBuffer t 2048 3312 = GroupedWire.expand0 (readBuffer s 2048 3307) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases small : i < 26240
  · exact expand_pre h i small
  · let j := i-26240
    have hj : j < 256 := by dsimp [j]; change i < 26496 at hi; omega
    have eq : i = 26240+j := by dsimp [j]; omega
    have result := congrArg (fun x : BitVec 256 => x.getLsbD j)
      (GroupedWire.expand0_tail (readBuffer s 2048 3307))
    change (GroupedWire.expand0 (readBuffer s 2048 3307) |>.extractLsb' 26240 256).getLsbD j = _ at result
    rw [BitVec.getLsbD_extractLsb',show decide (j < 256) = true from decide_eq_true hj,Bool.true_and,
      shortTail,← expandNative_eq] at result
    rw [eq,tailBit _ _ _ (by decide) (by omega),expandLane _ _ h _ (by omega)]
    exact result.symm

end ShrincsGolfCandidate.BigRung.M.Grouped
