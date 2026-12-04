import ShrincsGolfCandidate.BigRung.M.Grouped.Buffer
import ShrincsGolfCandidate.BigRung.M.Grouped.TailBits

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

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
    (i : Nat) (hi : i < 26240) : (readBuffer t 2048 3308).getLsbD i =
      (readBuffer s 2048 3312).getLsbD i := by
  rw [bufferWordBit _ _ _ (by omega) (by decide),bufferWordBit _ _ _ (by omega) (by decide)]
  congr 1
  apply mem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem compressLane (s t : MachineState) (h : ∀ a, t.getMem a = compressMemory s a)
    (i : Nat) (hi : i < 224) :
    memoryLane t i = memoryLane s (compactIndex i) := by
  have at0 := h 5328; have at1 := h 5336; have at2 := h 5344; have at3 := h 5352
  dsimp only [compressMemory] at at0 at1 at2 at3
  simp only [reduceCtorEq, BitVec.reduceEq, if_false, if_true] at at0 at1 at2 at3
  change (if i<64 then t.getMem 5328 else if i<128 then t.getMem 5336 else if i<192 then t.getMem 5344 else t.getMem 5352).getLsbD (i%64) = _
  unfold memoryLane
  split_ifs with a b c
  · rw [at0, compress0_bit _ _ _ _ _ (by omega)]
    simp only [show 0+i%64=i by omega, if_pos hi]
  · rw [at1, compress1_bit _ _ _ _ _ (by omega), show 64+i%64=i by omega, if_pos hi]
  · rw [at2, compress2_bit _ _ _ _ _ (by omega), show 128+i%64=i by omega, if_pos hi]
  · rw [at3, compress3_bit _ _ _ _ _ (by omega), show 192+i%64=i by omega, if_pos hi]

theorem expandLane (s t : MachineState) (h : ∀ a, t.getMem a = expandMemory s a)
    (i : Nat) (hi : i < 256) :
    memoryLane t i = ((expansionIndex i).map (memoryLane s)).getD false := by
  have at0 := h 5328; have at1 := h 5336; have at2 := h 5344; have at3 := h 5352
  dsimp only [expandMemory] at at0 at1 at2 at3
  simp only [reduceCtorEq, BitVec.reduceEq, if_false, if_true] at at0 at1 at2 at3
  change (if i<64 then t.getMem 5328 else if i<128 then t.getMem 5336 else if i<192 then t.getMem 5344 else t.getMem 5352).getLsbD (i%64) = _
  unfold memoryLane
  split_ifs with a b c
  · rw [at0, expand0_bit _ _ _ _ _ (by omega), show 0+i%64=i by omega]
  · rw [at1, expand1_bit _ _ _ _ _ (by omega), show 64+i%64=i by omega]
  · rw [at2, expand2_bit _ _ _ _ _ (by omega), show 128+i%64=i by omega]
  · rw [at3, expand3_bit _ _ _ _ _ (by omega), show 192+i%64=i by omega]
end ShrincsGolfCandidate.BigRung.M.Grouped
