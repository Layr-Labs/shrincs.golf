import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec
import ShrincsGolfCandidate.F139_2846.Machine.AutoLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open private verifyDataChunks from ShrincsGolfCandidate.F139_2846.Machine.Images

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem dataLength : verifyImage.data.length = 135271 := by
  simp only [verifyImage, verifyRodataBytes_length]

private theorem dataEnd : dataBase verifyImage + verifyImage.data.length = 0xfffff7 := by
  rw [dataBase_verify, dataLength]

private def dataByte (i : Nat) : Byte :=
  BitVec.ofNat 8 ((verifyDataChunks[i / 64]?.getD 0) >>> (8 * (i % 64)))

private theorem dataByte_eq (i : Nat) (hi : i < verifyImage.data.length) :
    verifyImage.data.getD i 0#8 = dataByte i := by
  rw [dataLength] at hi
  simp only [verifyImage, verifyRodataBytes, List.getD, List.getElem?_map]
  rw [List.getElem?_range hi]
  rfl

private def word (a : Nat) : Word :=
  bytesToWordLE ((List.range 8).map (fun i => dataByte (a - 0xfdef90 + i)))

private theorem mem_word (s : MachineState) (h : RodataAt verifyImage s) (a : Nat)
    (ha : a % 8 = 0) (hl : dataBase verifyImage ≤ a)
    (hh : a + 8 ≤ dataBase verifyImage + verifyImage.data.length) :
    s.getMem (BitVec.ofNat 64 a) = word a := by
  have hr : a + 8 < 2 ^ 64 := by
    have he : dataBase verifyImage + verifyImage.data.length < 2 ^ 64 := by rw [dataEnd]; decide
    omega
  have hna : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have hb (j : Nat) (hj : j < 8) :
      extractByte (s.getMem (BitVec.ofNat 64 a)) j = extractByte (word a) j := by
    have hx := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rwa [hna]) 0 j hj (by omega)
    simp only [hna, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at hx
    rw [← hx, word, extractByte_bytesToWordLE _ j hj, List.getElem?_map,
      List.getElem?_range hj]
    have he := h (a - dataBase verifyImage + j) (by omega)
    have haddr : dataBase verifyImage + (a - dataBase verifyImage + j) = a + j := by omega
    rw [haddr] at he
    rw [dataByte_eq _ (by omega)] at he
    simpa only [dataBase_verify, Option.map_some, Option.getD_some] using he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := congrArg (fun x : Byte => x.getLsbD (i % 8)) (hb (i / 8) (by omega))
  rw [extractByte_getLsbD, extractByte_getLsbD] at hx
  simpa only [show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] using hx

def highAddr (i : Fin 5) : Word := BitVec.ofNat 64 (0xfdf0d0 + 8 * i.val)
def capAddr (i : Fin 5) : Word := BitVec.ofNat 64 (0xfdf100 + 16 * i.val)
def stepAddr (i : Fin 4) : Word := BitVec.ofNat 64 (0xfdefd8 + 8 * i.val)

def highCap (i : Fin 5) : Nat :=
  if h : i.val < 4 then hiAuthCap ⟨i.val, h⟩ else hiTopCap

theorem highCap_bounds (i : Fin 5) : 0 < highCap i ∧ highCap i < 2 ^ 31 := by
  fin_cases i <;> decide

theorem highCap_get (s : MachineState) (h : RodataAt verifyImage s) (i : Fin 5) :
    (s.getWord32 (highAddr i)).signExtend 64 = BitVec.ofNat 64 (highCap i) := by
  have he : s.getMem (highAddr i) = word (0xfdf0d0 + 8 * i.val) := by
    refine mem_word s h _ (by omega) (by rw [dataBase_verify]; omega) ?_
    rw [dataEnd]
    omega
  unfold MachineState.getWord32
  have ha : alignToDword (highAddr i) = highAddr i := by fin_cases i <;> decide
  rw [ha, he]
  fin_cases i <;> decide

theorem cap_get (s : MachineState) (h : RodataAt verifyImage s) (i : Fin 5) :
    s.getMem (capAddr i) = (BitVec.ofNat 128 (VerifyDecodeCodec.cap i)).extractLsb' 0 64 ∧
      s.getMem (capAddr i + 8#64) = (BitVec.ofNat 128 (VerifyDecodeCodec.cap i)).extractLsb' 64 64 := by
  have he : s.getMem (capAddr i) = word (0xfdf100 + 16 * i.val) := by
    refine mem_word s h _ (by omega) (by rw [dataBase_verify]; omega) ?_
    rw [dataEnd]
    omega
  have hf : capAddr i + 8#64 = BitVec.ofNat 64 (0xfdf100 + 16 * i.val + 8) := by
    fin_cases i <;> decide
  rw [he, hf, mem_word s h (0xfdf100 + 16 * i.val + 8)
    (by fin_cases i <;> decide) (by rw [dataBase_verify]; fin_cases i <;> decide)
    (by rw [dataEnd]; fin_cases i <;> decide)]
  fin_cases i <;> decide

theorem step_get (s : MachineState) (h : RodataAt verifyImage s) (i : Fin 4) :
    (s.getWord32 (stepAddr i)).signExtend 64 = BitVec.ofNat 64 (Simplex.step i) := by
  have he : s.getMem (stepAddr i) = word (0xfdefd8 + 8 * i.val) := by
    refine mem_word s h _ (by omega) (by rw [dataBase_verify]; omega) ?_
    rw [dataEnd]
    omega
  unfold MachineState.getWord32
  have ha : alignToDword (stepAddr i) = stepAddr i := by fin_cases i <;> decide
  rw [ha, he]
  fin_cases i <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables
