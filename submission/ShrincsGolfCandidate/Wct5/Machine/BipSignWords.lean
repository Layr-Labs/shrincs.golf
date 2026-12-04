import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5

/-- A signature bit belongs to the aligned 64-bit machine word containing it. -/
theorem buffer_bit (s : MachineState) (n i : Nat) (hi : i < 8*n) (hn : n ≤ 3453) :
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


abbrev A (s : MachineState) := s.getMem 3480#64
abbrev B (s : MachineState) := s.getMem 3488#64
abbrev C (s : MachineState) := s.getMem 3496#64
def blocked (a : Word) : Bool := (((a >>> 5 ||| a >>> 17) &&& 1#64) != 0#64)
def up (w : Word) (off : Nat) : Nat := (w.extractLsb' off 7).toNat
def todo (b c : Word) : List Nat := [up b 4,up b 27,up b 50,up c 9,up c 32]
def packedAges (b c : Word) : Word :=
  ((b <<< 53) >>> 57) ||| (((b <<< 30) >>> 57) <<< 8) ||| (((b <<< 7) >>> 57) <<< 16) ||| (((c <<< 48) >>> 57) <<< 24) ||| (((c <<< 25) >>> 57) <<< 32)
def output1 (a b c r : Word) : Word :=
  ((a <<< 59) >>> 59) ||| (((a <<< 47) >>> 53) <<< 5) ||| (((a <<< 12) >>> 30) <<< 16) ||| (((c <<< 11) >>> 50) <<< 50)
def output2 (a b c r : Word) : Word :=
  (c >>> 53) ||| ((a >>> 52) <<< 11) ||| (((b <<< 60) >>> 60) <<< 23) ||| (((b <<< 37) >>> 48) <<< 27) ||| (((b <<< 14) >>> 48) <<< 43) ||| (((b <<< 2) >>> 59) <<< 59)
def output3 (a b c r : Word) : Word :=
  (b >>> 62) ||| (((c <<< 55) >>> 55) <<< 2) ||| (((c <<< 32) >>> 48) <<< 11) ||| (((r <<< 35) >>> 35) <<< 27)

def Written (s t : MachineState) (r : Word) : Prop := ∀ addr, t.getMem addr =
  if addr=3496#64 then output3 (A s) (B s) (C s) r
  else if addr=3488#64 then output2 (A s) (B s) (C s) r
  else if addr=3480#64 then output1 (A s) (B s) (C s) r
  else s.getMem addr

theorem todo_small (b c : Word) : ∀ i ∈ todo b c, i<256 := by
  have bound (w : Word) (off : Nat) : up w off < 128 := (w.extractLsb' off 7).isLt
  intro i h; simp [todo] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> apply Nat.lt_trans (bound _ _) (by decide)

private theorem low7 (w : Word) (n : Nat) : BitVec.ofNat 64 (up w n) = (w.extractLsb' n 7).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h := (w.extractLsb' n 7).isLt
  simp only [BitVec.toNat_setWidth_of_le (show 7 ≤ 64 by decide),BitVec.toNat_ofNat,up]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem gap_of_packed (b c : Word) (i : Fin 5) :
    ((packedAges b c >>> (8*i.val)) &&& 255#64) = BitVec.ofNat 64 ((todo b c)[i.val]'(by simpa [todo] using i.isLt)) := by
  fin_cases i <;> simp only [todo,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
    <;> rw [low7] <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;> interval_cases j <;> simp [packedAges]

theorem blocked_bits (a : Word) :
    blocked a = (a.getLsbD 5 || a.getLsbD 17) := by
  have hb : ((a >>> 5 ||| a >>> 17) &&& 1#64) = (BitVec.ofBool (a.getLsbD 5 || a.getLsbD 17)).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp [Bool.or_eq_true] <;> rfl
  unfold blocked; rw [hb]; cases (a.getLsbD 5 || a.getLsbD 17) <;> rfl

end ShrincsGolfCandidate.Wct5.Machine.BipSignWords
