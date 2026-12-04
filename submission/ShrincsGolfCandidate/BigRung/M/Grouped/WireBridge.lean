import ShrincsGolfCandidate.BigRung.M.Grouped.TailRead
import ShrincsGolfCandidate.BigRung.GroupedWire

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

attribute [local irreducible] readBuffer GroupedWire.pack GroupedWire.expand0
  MachineState.getMem MachineState.getByte BitVec.getLsbD

private theorem lt_tail {a : Word} (h : a.toNat < 5328) :
    a ≠ 5352 ∧ a ≠ 5344 ∧ a ≠ 5336 ∧ a ≠ 5328 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> contradiction

private theorem compress_pre {s t : MachineState} (h : ∀ a, t.getMem a = compressMemory s a)
    (i : Nat) (hi : i<26240) :
    (readBuffer t 2048 3308).getLsbD i = (GroupedWire.pack (readBuffer s 2048 3312)).getLsbD i := by
  apply Eq.trans (commonPrefix (s:=s) (t:=t) ?_ i hi) (GroupedWire.pack_prefix (readBuffer s 2048 3312) i hi).symm
  intro a ha
  obtain ⟨w,z,y,x⟩ := lt_tail ha
  simp only [h,compressMemory,if_neg w,if_neg z,if_neg y,if_neg x]

private theorem expand_pre {s t : MachineState} (h : ∀ a, t.getMem a = expandMemory s a)
    (i : Nat) (hi : i<26240) :
    (readBuffer t 2048 3312).getLsbD i = (GroupedWire.expand0 (readBuffer s 2048 3308)).getLsbD i := by
  apply Eq.trans (commonPrefix (s:=t) (t:=s) ?_ i hi).symm (GroupedWire.expand0_prefix (readBuffer s 2048 3308) i hi).symm
  intro a ha
  obtain ⟨w,z,y,x⟩ := lt_tail ha
  simp only [h,expandMemory,if_neg w,if_neg z,if_neg y,if_neg x]
  exact (Lib.tabMem_low s a (by simp only [Rv.DATA]; omega)).symm

private theorem compact_bound (i : Nat) (hi:i<224) : i+GroupedWire.tailOffset i < 256 := by
  unfold GroupedWire.tailOffset
  split_ifs <;> omega

private theorem short_bound (i k : Nat) (hi : GroupedWire.shortBit i=some k) : k < 224 := by
  unfold GroupedWire.shortBit at hi
  by_cases e6 : i < 6
  · rw [if_pos e6] at hi
    contradiction
  rw [if_neg e6] at hi
  by_cases e25 : i < 25
  · rw [if_pos e25] at hi
    cases hi; omega
  rw [if_neg e25] at hi
  by_cases e31 : i < 31
  · rw [if_pos e31] at hi
    contradiction
  rw [if_neg e31] at hi
  by_cases e48 : i < 48
  · rw [if_pos e48] at hi
    cases hi; omega
  rw [if_neg e48] at hi
  by_cases e54 : i < 54
  · rw [if_pos e54] at hi
    contradiction
  rw [if_neg e54] at hi
  by_cases e71 : i < 71
  · rw [if_pos e71] at hi
    cases hi; omega
  rw [if_neg e71] at hi
  by_cases e77 : i < 77
  · rw [if_pos e77] at hi
    contradiction
  rw [if_neg e77] at hi
  by_cases e94 : i < 94
  · rw [if_pos e94] at hi
    cases hi; omega
  rw [if_neg e94] at hi
  by_cases e100 : i < 100
  · rw [if_pos e100] at hi
    contradiction
  rw [if_neg e100] at hi
  by_cases e254 : i < 254
  · rw [if_pos e254] at hi
    cases hi; omega
  rw [if_neg e254] at hi
  contradiction

theorem compress_buffer {s t : MachineState} (h : ∀ a, t.getMem a = compressMemory s a) :
    readBuffer t 2048 3308 = GroupedWire.pack (readBuffer s 2048 3312) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases pre : i < 26240
  · exact compress_pre h i pre
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=26240+j := ⟨i-26240, by omega⟩
    have b : j<224 := by change 26240+j < 26464 at hi; omega
    have lim := compact_bound j b
    have lx := tailBit t 3308 j (by decide) (by omega)
    have ly := compressLane s t h j b
    have lz := tailBit s 3312 (j+GroupedWire.tailOffset j) (by decide) (by omega)
    have lw := GroupedWire.pack_tail (readBuffer s 2048 3312) j b
    rw [Nat.add_assoc] at lw
    exact ((lx.trans ly).trans lz.symm).trans lw.symm

private theorem option_eq (o : Option Nat) (u v : Nat → Bool)
    (h : ∀ k, o=some k → u k=v k) : (o.map u).getD false = o.elim false v := by
  cases o with
  | none => rfl
  | some k => exact h k rfl

private theorem expand_edge (s : MachineState) (j : Nat) :
    ((expansionIndex j).map (memoryLane s)).getD false =
      (GroupedWire.shortBit j).elim false (fun k => (readBuffer s 2048 3308).getLsbD (26240+k)) := by
  apply option_eq (GroupedWire.shortBit j)
  intro k hk
  have lt := short_bound j k hk
  exact (tailBit s 3308 k (by decide) (by omega)).symm

private theorem expand_tail {s t : MachineState} (h : ∀ a, t.getMem a = expandMemory s a)
    (j : Nat) (hj : j<256) : (readBuffer t 2048 3312).getLsbD (26240+j) =
      (GroupedWire.expand0 (readBuffer s 2048 3308)).getLsbD (26240+j) := by
  calc
    _ = memoryLane t j := tailBit t 3312 j (by decide) (by omega)
    _ = ((expansionIndex j).map (memoryLane s)).getD false := expandLane s t h j hj
    _ = (GroupedWire.shortBit j).elim false (fun k => (readBuffer s 2048 3308).getLsbD (26240+k)) :=
      expand_edge s j
    _ = _ := (GroupedWire.expand0_tail (readBuffer s 2048 3308) j hj).symm

theorem expand_buffer {s t : MachineState} (h : ∀ a, t.getMem a = expandMemory s a) :
    readBuffer t 2048 3312 = GroupedWire.expand0 (readBuffer s 2048 3308) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases pre : i < 26240
  · exact expand_pre h i pre
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=26240+j := ⟨i-26240, by omega⟩
    exact expand_tail h j (by change 26240+j < 26496 at hi; omega)

end ShrincsGolfCandidate.BigRung.M.Grouped
