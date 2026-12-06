import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows (imageNat)
open private chunkSlice from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
open private verifyDataChunks from ShrincsGolfCandidate.F139_2846.Machine.Images
open private dataByte dataByte_eq dataLength from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

private abbrev base := VerifyAccHtCdfRows.dataBase
private abbrev word := BitVec.ofNat 64

private theorem chunks_bound : verifyDataChunks.toList.all (fun c => decide (c < 2 ^ 512)) = true := by
  decide +kernel

private theorem chunk_lt (j : Nat) : (verifyDataChunks.toList[j]?.getD 0) < 2 ^ 512 := by
  cases h : verifyDataChunks.toList[j]? with
  | none => decide
  | some c =>
    exact of_decide_eq_true (List.all_eq_true.mp chunks_bound c (List.mem_of_getElem? h))

/-- The bit index is relative to the beginning of the verifier's data. -/
private def dataBit (i : Nat) : Bool :=
  (verifyDataChunks.toList[i / 512]?.getD 0).testBit (i % 512)

private theorem slice_bit (chunks : List Nat) (index size i : Nat)
    (bound : ∀ j : Nat, (chunks[j]?.getD 0) < 2 ^ 512) (hi : i < 8 * size) (hsize : size ≤ 16) :
    (chunkSlice (chunks.drop (index / 64)) (index % 64) size).testBit i =
      (chunks[(8 * index + i) / 512]?.getD 0).testBit ((8 * index + i) % 512) := by
  let off := index % 64
  let j := index / 64
  let low := (chunks[j]?.getD 0) >>> (8 * off)
  let high := chunks[j + 1]?.getD 0
  have hOff : off < 64 := Nat.mod_lt _ (by decide)
  have he : chunkSlice (chunks.drop (index / 64)) (index % 64) size = (low + (high <<< (8 * (64 - off)))) % 2 ^ (8 * size) := by
    simp only [chunkSlice, List.getElem?_drop, j, off, low, high, Nat.add_zero]
  have hLow : low < 2 ^ (8 * (64 - off)) := by
    have hc := bound j
    have hp : (2 : Nat) ^ (8 * (64 - off)) * 2 ^ (8 * off) = 2 ^ 512 := by
      rw [← pow_add, show 8 * (64 - off) + 8 * off = 512 by omega]
    unfold low
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), hp]
    exact hc
  have hor := nat_lor_eq_add_of_shift (b := high) hLow
  rw [← Nat.shiftLeft_eq] at hor
  rw [he, ← hor]
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  by_cases h : i < 8 * (64 - off)
  · have hJ : (8 * index + i) / 512 = j := by dsimp [j, off] at *; omega
    have hI : (8 * index + i) % 512 = i + 8 * off := by dsimp [off] at *; omega
    simp [hJ, hI, low, Nat.testBit_shiftRight, Nat.add_comm (8 * off) i,
      show ¬8 * (64 - off) ≤ i by omega]
  · have hJ : (8 * index + i) / 512 = j + 1 := by dsimp [j, off] at *; omega
    have hI : (8 * index + i) % 512 = i - 8 * (64 - off) := by dsimp [off] at *; omega
    have hL : low.testBit i = false := Nat.testBit_lt_two_pow
      (hLow.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hJ, hI, high, hL, show 8 * (64 - off) ≤ i by omega]

private theorem image_bit (a size i : Nat) (hi : i < 8 * size) (hsize : size ≤ 16) :
    (imageNat a size).testBit i = dataBit (8 * (a - base) + i) :=
  slice_bit verifyDataChunks.toList (a - base) size i chunk_lt hi hsize

private theorem dataByte_bit (a i : Nat) (hi : i < 8) :
    (dataByte a).getLsbD i = dataBit (8 * a + i) := by
  have hj : (8 * a + i) / 512 = a / 64 := by omega
  have hk : (8 * a + i) % 512 = i + 8 * (a % 64) := by omega
  simp only [dataByte, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_shiftRight,
    dataBit, hj, hk, Array.getElem?_toList]
  rw [Nat.add_comm (8 * (a % 64)) i]

/-- Relate a byte of machine read-only memory to the packed image. -/
theorem mem_byte_bit (s : MachineState) (h : RodataAt verifyImage s) (a i : Nat)
    (ha : base ≤ a) (hend : a < 0xfffff7) (hi : i < 8) :
    (s.getByte (word a)).getLsbD i = dataBit (8 * (a - base) + i) := by
  change 0xfdef90 ≤ a at ha
  have hind : a - base < verifyImage.data.length := by
    rw [dataLength]
    change a - 0xfdef90 < 135271
    omega
  have hbyte := h (a - base) hind
  have he : 0xfdef90 + (a - base) = a := Nat.add_sub_of_le ha
  rw [dataBase_verify, he, dataByte_eq _ hind] at hbyte
  rw [hbyte, dataByte_bit _ _ hi]

/-- Aligned 64-bit loads and the CDF slice checker read the same image bytes. -/
theorem aligned_word (s : MachineState) (h : RodataAt verifyImage s) (a : Nat)
    (ha : base ≤ a) (hal : a % 8 = 0) (hend : a + 8 ≤ 0xfffff7) :
    s.getMem (word a) = word (imageNat a 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : i / 8 < 8 := by omega
  have hget := getByte_aligned_eq s (word a) (by rwa [bv_ofNat_toNat_of_lt (by omega)])
    0 (i / 8) hlt (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at hget
  have hb := congrArg (fun x : Byte => x.getLsbD (i % 8)) hget
  rw [extractByte_getLsbD] at hb
  simp only [show i % 8 < 8 by omega, decide_true, Bool.true_and, show i / 8 * 8 + i % 8 = i by omega] at hb
  rw [← hb, bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64),
    mem_byte_bit s h _ _ (by omega) (by omega) (by omega)]
  have hbit := image_bit a 8 i hi (by decide)
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, hbit]
  exact congrArg dataBit (by omega)

/-- The two-load implementation of a potentially unaligned data word. -/
def unaligned (s : MachineState) (a : Nat) : Word :=
  let off := a % 8
  let p := a - off
  if off = 0 then s.getMem (word p)
  else (s.getMem (word p) >>> (8 * off)) |||
    (s.getMem (word (p + 8)) <<< (64 - 8 * off))

private theorem image_word_bit (a i : Nat) (hi : i < 64) :
    (word (imageNat a 8)).getLsbD i = dataBit (8 * (a - base) + i) := by
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  exact image_bit a 8 i hi (by decide)

theorem unaligned_word (s : MachineState) (h : RodataAt verifyImage s) (a : Nat)
    (ha : base ≤ a) (hend : a + 16 ≤ 0xfffff7) :
    unaligned s a = word (imageNat a 8) := by
  let o := a % 8
  let p := a - o
  have hb : base % 8 = 0 := by decide
  have ho : o < 8 := Nat.mod_lt _ (by decide)
  have hlo : base ≤ p := by dsimp [p, o]; omega
  have hp : p % 8 = 0 := by dsimp [p, o]; omega
  change (if o = 0 then s.getMem (word p) else
    (s.getMem (word p) >>> (8 * o)) ||| (s.getMem (word (p + 8)) <<< (64 - 8 * o))) = _
  rw [aligned_word s h p hlo hp (by dsimp [p]; omega)]
  by_cases hz : o = 0
  · have he : p = a := by unfold p; omega
    rw [if_pos hz, he]
  rw [if_neg hz, aligned_word s h (p + 8) (by omega) (by omega) (by dsimp [p]; omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [image_word_bit _ _ hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < 64 - 8 * o
  · rw [image_word_bit _ _ (by omega)]
    simp only [hi, hlt, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    apply congrArg dataBit
    dsimp [p]
    omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [hi, hlt, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
    rw [image_word_bit _ _ (by omega)]
    apply congrArg dataBit
    dsimp [p]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory
