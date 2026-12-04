import ShrincsGolfCandidate.BigRung.M.Grouped.Buffer
import ShrincsGolfCandidate.BigRung.M.Grouped.TailModel

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def lane (w0 w1 w2 w3 : Word) (i : Nat) : Bool :=
  (if i<64 then w0 else if i<128 then w1 else if i<192 then w2 else w3).getLsbD (i%64)

def memoryLane (s : MachineState) := lane (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352)

theorem tailBit (s : MachineState) (n i : Nat) (hn : n ≤ 3312) (hi : 26240+i < 8*n) :
    (readBuffer s 2048 n).getLsbD (26240+i) = memoryLane s i := by
  rw [bufferWordBit s n _ hi hn]
  have h0 : (26240+i)%64 = i%64 := by omega
  rw [h0]
  unfold memoryLane lane
  split_ifs
  · rw [show 2048+8*((26240+i)/64)=5328 by omega]; rfl
  · rw [show 2048+8*((26240+i)/64)=5336 by omega]; rfl
  · rw [show 2048+8*((26240+i)/64)=5344 by omega]; rfl
  · rw [show 2048+8*((26240+i)/64)=5352 by omega]; rfl

theorem commonPrefix {s t : MachineState} (mem : ∀ a, a.toNat < 5328 → t.getMem a = s.getMem a)
    (i : Nat) (hi : i < 26240) : (readBuffer t 2048 3307).getLsbD i =
      (readBuffer s 2048 3312).getLsbD i := by
  rw [bufferWordBit _ _ _ (by omega) (by decide),bufferWordBit _ _ _ (by omega) (by decide)]
  congr 1
  apply mem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega


def memoryWords (s : MachineState) : BitVec 256 :=
  words256 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352)

theorem words_lane (a b c d : Word) (i : Nat) (hi : i < 256) :
    (words256 a b c d).getLsbD i = lane a b c d i := by
  unfold words256 lane
  simp only [BitVec.getLsbD_append]
  by_cases a0 : i < 64
  · simp only [if_pos a0, Nat.mod_eq_of_lt a0]
  · by_cases a1 : i < 128
    · simp only [if_neg a0,if_pos a1,if_pos (show i-64<64 by omega)]
      exact congrArg _ (by omega : i-64=i%64)
    · by_cases a2 : i < 192
      · simp only [if_neg a0,if_neg a1,if_pos a2,if_neg (by omega : ¬i-64<64),
          if_pos (by omega : i-64-64<64)]
        exact congrArg _ (by omega : i-64-64=i%64)
      · simp only [if_neg a0,if_neg a1,if_neg a2,if_neg (by omega : ¬i-64<64),
          if_neg (by omega : ¬i-64-64<64)]
        exact congrArg _ (by omega : i-64-64-64=i%64)

theorem slices_lane {n : Nat} (x : BitVec n) (i : Nat) (hi : i < 256) :
    lane (x.extractLsb' 0 64) (x.extractLsb' 64 64) (x.extractLsb' 128 64)
      (x.extractLsb' 192 64) i = x.getLsbD i := by
  unfold lane
  have m : i%64 < 64 := Nat.mod_lt _ (by decide)
  split_ifs <;> simp only [BitVec.getLsbD_extractLsb',m,decide_true,Bool.true_and] <;>
    congr 1 <;> omega

theorem longTail (s : MachineState) :
    (readBuffer s 2048 3312).extractLsb' 26240 256 = memoryWords s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',tailBit _ _ _ (by decide) (by omega),memoryWords,words_lane _ _ _ _ i hi]
  simp only [hi,decide_true,Bool.true_and,memoryLane]

theorem shortTail (s : MachineState) :
    (readBuffer s 2048 3307).extractLsb' 26240 216 = (memoryWords s).extractLsb' 0 216 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',tailBit _ _ _ (by decide) (by omega)]
  rw [memoryWords,Nat.zero_add,words_lane _ _ _ _ i (by omega)]
  rfl

end ShrincsGolfCandidate.BigRung.M.Grouped
