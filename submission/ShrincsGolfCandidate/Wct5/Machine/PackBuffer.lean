import ShrincsGolfCandidate.Wct5.Machine.PackWords

namespace ShrincsGolfCandidate.Wct5.Machine.PackBuffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.PackWords

/-- A signature bit belongs to the aligned 64-bit machine word containing it. -/
theorem buffer_bit (s : MachineState) (n i : Nat) (hi : i < 8*n) (hn : n ≤ 3437) :
    (readBuffer s LAYOUT_SIG n).getLsbD i =
      (s.getMem (BitVec.ofNat 64 (80+8*(i/64)))).getLsbD (i%64) := by
  rw [readBuffer_getLsbD s LAYOUT_SIG n i hi]
  have hb := getByte_aligned_eq s 80#64 (by decide) (i/64) (i/8%8)
    (Nat.mod_lt _ (by decide)) (by change 80 + 8*(i/64) + i/8%8 < 2^64; omega)
  change s.getByte (BitVec.ofNat 64 (80+(8*(i/64)+i/8%8))) =
    extractByte (s.getMem (80#64 + BitVec.ofNat 64 (8*(i/64)))) (i/8%8) at hb
  rw [show 8*(i/64)+i/8%8 = i/8 by omega] at hb
  change (s.getByte (BitVec.ofNat 64 (80+i/8))).getLsbD (i%8) = _
  rw [hb, extractByte_getLsbD]
  have haddr : 80#64 + BitVec.ofNat 64 (8*(i/64)) = BitVec.ofNat 64 (80+8*(i/64)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  simp only [show i%8<8 by omega, decide_true, Bool.true_and, haddr]
  congr 1; omega

/-- Memory writes made by the compact signer immediately before it returns. -/
def PackedMemory (s t : MachineState) : Prop :=
  ∀ a, t.getMem a =
    (if a=0xdb8#64 then word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
     else if a=0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
     else if a=0xda8#64 then word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
     else s.getMem a)

theorem prefix_bit (s t : MachineState) (hm : PackedMemory s t)
    (kept : ∀ x : Nat, x < 19 →
      (word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)).getLsbD x =
        (s.getMem 0xda8#64).getLsbD x)
    (i : Nat) (hi : i < 27347) :
    (readBuffer t LAYOUT_SIG 3436).getLsbD i = (readBuffer s LAYOUT_SIG 3437).getLsbD i := by
  rw [buffer_bit t 3436 i (by omega) (by decide), buffer_bit s 3437 i (by omega) (by decide)]
  by_cases h : i < 27328
  · have small : 80 + 8*(i/64) < 3496 := by omega
    have un {k : Nat} (hk : 3496 ≤ k) (hb : k < 2^64) :
        BitVec.ofNat 64 (80+8*(i/64)) ≠ BitVec.ofNat 64 k := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (show 80+8*(i/64)<2^64 by omega)] at this
      omega
    rw [hm, if_neg (un (k:=3512) (by decide) (by decide)),
      if_neg (un (k:=3504) (by decide) (by decide)), if_neg (un (k:=3496) (by decide) (by decide))]
  · rw [show i/64=427 by omega]
    change (t.getMem 0xda8#64).getLsbD _ = (s.getMem 0xda8#64).getLsbD _
    rw [hm]; simp only [show (0xda8#64) ≠ 0xdb8#64 by decide, show (0xda8#64) ≠ 0xdb0#64 by decide,
      ↓reduceIte]
    exact kept _ (by omega)

theorem suffix_bit (s t : MachineState) (hm : PackedMemory s t)
    (j : Nat) (hj : j < 141) :
    (readBuffer t LAYOUT_SIG 3436).getLsbD (27347+j) =
      if j < 45 then (word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)).getLsbD (19+j)
      else if j < 109 then (word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)).getLsbD (j-45)
      else (word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)).getLsbD (j-109) := by
  rw [buffer_bit t 3436 (27347+j) (by omega) (by decide)]
  by_cases one : j < 45
  · rw [if_pos one, show (27347+j)/64=427 by omega, show (27347+j)%64=19+j by omega]
    change (t.getMem 0xda8#64).getLsbD _ = _
    rw [hm]; rfl
  · rw [if_neg one]
    by_cases two : j < 109
    · rw [if_pos two, show (27347+j)/64=428 by omega, show (27347+j)%64=j-45 by omega]
      change (t.getMem 0xdb0#64).getLsbD _ = _
      rw [hm]; rfl
    · rw [if_neg two, show (27347+j)/64=429 by omega, show (27347+j)%64=j-109 by omega]
      change (t.getMem 0xdb8#64).getLsbD _ = _
      rw [hm]; rfl

end ShrincsGolfCandidate.Wct5.Machine.PackBuffer
