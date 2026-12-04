import ShrincsGolfCandidate.W2.Asm.Encode
import ShrincsGolfCandidate.W2.Asm.Layout
import ShrincsGolfCandidate.ShrincsRvBytes

/-!
# Wave 2 RV64IM Macros, Memory Byte/Word Algebra, and `HALT`/`HASH` Primitives

Provides:
1. `Steps.of_state_eq` and state normalization lemmas (`set*_setPC`, `getByte_set*`).
2. `CodeAt` slicing and indexed instruction fetch lemmas.
3. Exact byte/word memory lemmas (`setByte`/`getByte`, `writeBytesAsWords`, `writeHash`,
   `readBuffer_congr`) bridging `initialState` and `HASH` queries to byte-level operations.
4. Single-instruction `Steps` lemmas and verified `HALT` / `HASH` macro theorems.
-/

theorem ShrincsGolfCandidate.ShrincsRv.Steps.of_state_eq
    {image : ShrincsGolf.Riscv.Image} {s t t' : RiscvZkvm.Rv64.MachineState} {k c : Nat}
    (h : ShrincsGolfCandidate.ShrincsRv.Steps image s k c t) (ht : t = t') :
    ShrincsGolfCandidate.ShrincsRv.Steps image s k c t' := by
  subst ht; exact h

namespace ShrincsGolfCandidate.W2.Asm
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open MachineState OracleComp OracleSpec

/-! ### State normalization -/

@[simp] theorem setReg_setPC (s : MachineState) (p : Word) (r : Reg) (v : Word) :
    (s.setPC p).setReg r v = (s.setReg r v).setPC p := by
  cases r <;> rfl

@[simp] theorem setMem_setPC (s : MachineState) (p a v : Word) :
    (s.setPC p).setMem a v = (s.setMem a v).setPC p := rfl

@[simp] theorem setByte_setPC (s : MachineState) (p a : Word) (b : BitVec 8) :
    (s.setPC p).setByte a b = (s.setByte a b).setPC p := rfl

@[simp] theorem setPC_setPC (s : MachineState) (p₁ p₂ : Word) :
    (s.setPC p₁).setPC p₂ = s.setPC p₂ := rfl

@[simp] theorem setReg_zero (s : MachineState) (v : Word) :
    s.setReg zero v = s := rfl

@[simp] theorem getReg_zero (s : MachineState) : s.getReg zero = 0#64 := rfl

@[simp] theorem pc_setPC' (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

@[simp] theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

@[simp] theorem getByte_setReg (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [getMem_setReg]

@[simp] theorem getByte_setPC (s : MachineState) (pc a : Word) :
    (s.setPC pc).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [getMem_setPC]

/-! ### `CodeAt` slicing and fetch helpers -/

theorem codeAt_slice {image : Image} {base : Word} {pre mid post : List (BitVec 32)}
    (h : CodeAt image base (pre ++ mid ++ post)) :
    CodeAt image (base + BitVec.ofNat 64 (4 * pre.length)) mid := by
  rcases h with ⟨hge, hmod, hlt, hpref⟩
  simp only [List.length_append] at hlt
  have hadd : (base + BitVec.ofNat 64 (4 * pre.length)).toNat = base.toNat + 4 * pre.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : 4 * pre.length < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hadd]
  have hidx : (base.toNat + 4 * pre.length - 0x1000) / 4 =
      (base.toNat - 0x1000) / 4 + pre.length := by omega
  rw [hidx, ← List.drop_drop]
  obtain ⟨rest, hrest⟩ := hpref
  rw [← hrest, List.append_assoc, List.append_assoc, List.drop_left]
  exact List.prefix_append mid (post ++ rest)

theorem codeAt_of_append_left {image : Image} {base : Word} {a b : List (BitVec 32)}
    (h : CodeAt image base (a ++ b)) : CodeAt image base a := by
  have h' : CodeAt image base ([] ++ a ++ b) := by simpa using h
  simpa using codeAt_slice h'

theorem codeAt_of_append_right {image : Image} {base : Word} {a b : List (BitVec 32)}
    (h : CodeAt image base (a ++ b)) :
    CodeAt image (base + BitVec.ofNat 64 (4 * a.length)) b := by
  have h' : CodeAt image base (a ++ b ++ []) := by simpa using h
  exact codeAt_slice h'

theorem codeAt_of_image_code {image : Image} (hlt : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    CodeAt image 0x1000#64 image.code := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simpa using hlt
  · simp

theorem codeAt_fetch_at {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) {i : Nat} {w : BitVec 32} {instr : Instruction}
    (hi : code[i]? = some w) (hdec : decodeInstruction w = some instr)
    {s : MachineState} (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    fetch image s = some instr := by
  rcases hcode with ⟨hge, hmod, hlt, hpref⟩
  have hilt : i < code.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hadd : s.pc.toNat = base.toNat + 4 * i := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : 4 * i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  unfold fetch
  rw [if_pos ⟨by omega, by omega⟩]
  have hidx : (s.pc.toNat - 0x1000) / 4 = (base.toNat - 0x1000) / 4 + i := by omega
  rw [hidx]
  obtain ⟨rest, hrest⟩ := hpref
  have hdrop : image.code[(base.toNat - 0x1000) / 4 + i]? =
      (image.code.drop ((base.toNat - 0x1000) / 4))[i]? := by
    rw [List.getElem?_drop]
  rw [hdrop, ← hrest, List.getElem?_append_left hilt, hi]
  exact hdec

/-! ### Byte/Word memory algebra -/

theorem bit_eq_getLsbD' {w : Nat} (x : BitVec w) {i : Nat} (hi : i < w) :
    x[i] = x.getLsbD i := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD]

theorem extractByte_replaceByte_eq (w : Word) {pos : Nat} (hpos : pos < 8) (b : BitVec 8) :
    extractByte (replaceByte w pos b) pos = b := by
  unfold extractByte replaceByte
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have hlt64 : pos * 8 + i < 64 := by omega
  have hge : ¬ (pos * 8 + i < pos * 8) := by omega
  have hsub : pos * 8 + i - pos * 8 = i := by omega
  have hi64 : i < 64 := by omega
  have hmask : (0xFF#64).getLsbD i = true := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [hlt64, hge, hsub, hi64, hmask, hi]

theorem extractByte_replaceByte_ne (w : Word) {pos pos' : Nat} (_hpos : pos < 8) (hpos' : pos' < 8)
    (hne : pos' ≠ pos) (b : BitVec 8) :
    extractByte (replaceByte w pos b) pos' = extractByte w pos' := by
  unfold extractByte replaceByte
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have hlt64 : pos' * 8 + i < 64 := by omega
  by_cases hlt : pos' * 8 + i < pos * 8
  · simp [hlt64, hlt]
  · have hge8 : 8 ≤ pos' * 8 + i - pos * 8 := by omega
    have hmask : (0xFF#64).getLsbD (pos' * 8 + i - pos * 8) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ (pos' * 8 + i - pos * 8) := Nat.pow_le_pow_right (by omega) hge8
        omega)
    have hge_b : b.getLsbD (pos' * 8 + i - pos * 8) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ (pos' * 8 + i - pos * 8) := Nat.pow_le_pow_right (by omega) hge8
        have hb : b.toNat < 2 ^ 8 := b.isLt
        omega)
    simp [hlt64, hlt, hmask, hge_b]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  unfold byteOffset
  have h : (a &&& 7#64).toNat = a.toNat % 8 := by
    rw [BitVec.toNat_and]
    change a.toNat &&& (2 ^ 3 - 1) = a.toNat % 2 ^ 3
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  omega

theorem alignToDword_add_byteOffset (a : Word) :
    alignToDword a + BitVec.ofNat 64 (byteOffset a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, alignToDword_toNat, BitVec.toNat_ofNat]
  have hbo : byteOffset a = a.toNat % 8 := by
    unfold byteOffset
    rw [BitVec.toNat_and]
    change a.toNat &&& (2 ^ 3 - 1) = a.toNat % 2 ^ 3
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  rw [hbo]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hmod1 : a.toNat % 8 % 2 ^ 64 = a.toNat % 8 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1]
  omega

theorem alignToDword_and_byteOffset_inj {a b : Word}
    (h1 : alignToDword a = alignToDword b) (h2 : byteOffset a = byteOffset b) : a = b := by
  rw [← alignToDword_add_byteOffset a, ← alignToDword_add_byteOffset b, h1, h2]

@[simp] theorem getByte_setByte_eq (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).getByte a = b := by
  unfold MachineState.setByte MachineState.getByte
  dsimp only
  rw [getMem_setMem_eq]
  exact extractByte_replaceByte_eq _ (byteOffset_lt_8 a) b

theorem getByte_setByte_ne (s : MachineState) {a a' : Word} (hne : a' ≠ a) (b : BitVec 8) :
    (s.setByte a b).getByte a' = s.getByte a' := by
  unfold MachineState.setByte MachineState.getByte
  dsimp only
  by_cases ha : alignToDword a' = alignToDword a
  · rw [ha, getMem_setMem_eq]
    have hbo : byteOffset a' ≠ byteOffset a := fun h => hne (alignToDword_and_byteOffset_inj ha h)
    exact extractByte_replaceByte_ne _ (byteOffset_lt_8 a) (byteOffset_lt_8 a') hbo b
  · rw [getMem_setMem_ne ha]

theorem getMem_setByte_of_align_ne (s : MachineState) {a wa : Word} (hne : alignToDword a ≠ wa)
    (b : BitVec 8) : (s.setByte a b).getMem wa = s.getMem wa := by
  unfold MachineState.setByte
  dsimp only
  exact getMem_setMem_ne (Ne.symm hne)

theorem getByte_setMem_of_align_ne (s : MachineState) {a wa : Word} (hne : alignToDword a ≠ wa)
    (v : Word) : (s.setMem wa v).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [getMem_setMem_ne hne]

theorem alignToDword_add_lt8 {base : Word} (hal : base.toNat % 8 = 0) {pos : Nat} (hpos : pos < 8)
    (hlt : base.toNat + pos < 2 ^ 64) :
    alignToDword (base + BitVec.ofNat 64 pos) = base ∧
    byteOffset (base + BitVec.ofNat 64 pos) = pos := by
  have hadd : (base + BitVec.ofNat 64 pos).toNat = base.toNat + pos := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hp : pos % 2 ^ 64 = pos := Nat.mod_eq_of_lt (by omega)
    rw [hp, Nat.mod_eq_of_lt hlt]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hadd]
    omega
  · unfold byteOffset
    rw [BitVec.toNat_and]
    change (base + BitVec.ofNat 64 pos).toNat &&& (2 ^ 3 - 1) = pos
    rw [Nat.and_two_pow_sub_one_eq_mod, hadd]
    omega

theorem getByte_setMem_aligned (s : MachineState) {wa : Word} (hal : wa.toNat % 8 = 0)
    (v : Word) {pos : Nat} (hpos : pos < 8) (hlt : wa.toNat + pos < 2 ^ 64) :
    (s.setMem wa v).getByte (wa + BitVec.ofNat 64 pos) = extractByte v pos := by
  obtain ⟨ha, hb⟩ := alignToDword_add_lt8 hal hpos hlt
  unfold MachineState.getByte
  rw [ha, hb, getMem_setMem_eq]

private theorem getLsbD_byte_shift_nat (b : BitVec 8) (k : Nat) (j : Nat) (hj : j < 64) :
    ((b.setWidth 64 : Word) <<< (8 * k)).getLsbD j =
      if 8 * k ≤ j ∧ j < 8 * k + 8 then b.getLsbD (j - 8 * k) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h1 : j < 8 * k
  · have hnot : ¬ (8 * k ≤ j ∧ j < 8 * k + 8) := by omega
    simp [h1, hnot]
  · by_cases h2 : j < 8 * k + 8
    · have hok : 8 * k ≤ j ∧ j < 8 * k + 8 := ⟨by omega, h2⟩
      simp [h1, hok, hj, show j - 8 * k < 64 by omega]
    · have hnot : ¬ (8 * k ≤ j ∧ j < 8 * k + 8) := by omega
      have hge8 : 8 ≤ j - 8 * k := by omega
      have hb0 : b.getLsbD (j - 8 * k) = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (by
          have hpow : 2 ^ 8 ≤ 2 ^ (j - 8 * k) := Nat.pow_le_pow_right (by omega) hge8
          have hb : b.toNat < 2 ^ 8 := b.isLt
          omega)
      simp [h1, hnot, BitVec.getLsbD_setWidth, hb0]

private theorem getLsbD_zext_shl (b : BitVec 8) (c : Word) (k : Nat)
    (hc : c.toNat = 8 * k) (j : Nat) (hj : j < 64) :
    ((b.setWidth 64 : Word) <<< c).getLsbD j =
      if 8 * k ≤ j ∧ j < 8 * k + 8 then b.getLsbD (j - 8 * k) else false := by
  have hsh : ((b.setWidth 64 : Word) <<< c) = ((b.setWidth 64 : Word) <<< c.toNat) := rfl
  rw [hsh, hc]
  exact getLsbD_byte_shift_nat b k j hj

private theorem getLsbD_byte_zext0 (b : BitVec 8) (j : Nat) (hj : j < 64) :
    (b.setWidth 64 : Word).getLsbD j = if j < 8 then b.getLsbD j else false := by
  rw [BitVec.getLsbD_setWidth]
  by_cases h : j < 8
  · simp [h, hj]
  · have hb0 : b.getLsbD j = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (by
        have hpow : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : b.toNat < 2 ^ 8 := b.isLt
        omega)
    simp [h, hb0]

private theorem byte_slot_iff {k pos i : Nat} (hi : i < 8) :
    (8 * k ≤ pos * 8 + i ∧ pos * 8 + i < 8 * k + 8) ↔ k = pos := by
  omega

private theorem byte_slot0_iff {pos i : Nat} (hi : i < 8) :
    (pos * 8 + i < 8) ↔ 0 = pos := by
  omega

theorem extractByte_bytesToWordLE (bs : List (BitVec 8)) {pos : Nat} (hpos : pos < 8) :
    extractByte (bytesToWordLE bs) pos = bs[pos]?.getD 0 := by
  unfold extractByte bytesToWordLE
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD', BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  have hj : pos * 8 + i < 64 := by omega
  have h0 : (decide (pos * 8 + i < 64) && (bs[0]?.getD 0).getLsbD (pos * 8 + i)) =
      if pos * 8 + i < 8 then (bs[0]?.getD 0).getLsbD (pos * 8 + i) else false := by
    have := getLsbD_byte_zext0 (bs[0]?.getD 0) (pos * 8 + i) hj
    rwa [BitVec.getLsbD_setWidth] at this
  rw [h0,
    getLsbD_zext_shl _ (8 : Word) 1 rfl _ hj,
    getLsbD_zext_shl _ (16 : Word) 2 rfl _ hj,
    getLsbD_zext_shl _ (24 : Word) 3 rfl _ hj,
    getLsbD_zext_shl _ (32 : Word) 4 rfl _ hj,
    getLsbD_zext_shl _ (40 : Word) 5 rfl _ hj,
    getLsbD_zext_shl _ (48 : Word) 6 rfl _ hj,
    getLsbD_zext_shl _ (56 : Word) 7 rfl _ hj]
  simp only [byte_slot0_iff hi, byte_slot_iff hi]
  have hcases : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 ∨ pos = 4 ∨ pos = 5 ∨ pos = 6 ∨ pos = 7 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readBuffer_congr (s₁ s₂ : MachineState) (base n : Nat)
    (h : ∀ i < n, s₁.getByte (BitVec.ofNat 64 (base + i)) = s₂.getByte (BitVec.ofNat 64 (base + i))) :
    readBuffer s₁ base n = readBuffer s₂ base n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- Bytes written by `writeBytesAsWords` outside the touched 8-byte aligned range are preserved. -/
theorem getByte_writeBytesAsWords_out (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hlt : base.toNat + ((bs.length + 7) / 8) * 8 < 2 ^ 64)
    (a : Word) (hout : a.toNat < base.toNat ∨ base.toNat + ((bs.length + 7) / 8) * 8 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getByte a = s.getByte a := by
  suffices ∀ n (bs : List (BitVec 8)), bs.length = n →
      ∀ (s : MachineState) (base : Word),
        base.toNat % 8 = 0 →
        base.toNat + ((bs.length + 7) / 8) * 8 < 2 ^ 64 →
        (a.toNat < base.toNat ∨ base.toNat + ((bs.length + 7) / 8) * 8 ≤ a.toNat) →
        (s.writeBytesAsWords base bs).getByte a = s.getByte a from
    this bs.length bs rfl s base hal hlt hout
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hlen s base hal hlt hout
    cases bs with
    | nil => simp [writeBytesAsWords_nil]
    | cons b tl =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      have hdrop_len : ((b :: tl).drop 8).length = (b :: tl).length - 8 := by simp
      have hlt_n : ((b :: tl).drop 8).length < n := by
        simp only [hdrop_len, List.length_cons] at *; omega
      have hbase8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add]
        have h8 : (8 : Word).toNat = 8 := rfl
        simp only [List.length_cons] at hlt
        rw [h8, Nat.mod_eq_of_lt (by omega)]
      have hstep_ceil : (((b :: tl).drop 8).length + 7) / 8 * 8 + 8 =
          (((b :: tl).length + 7) / 8) * 8 := by
        simp only [List.length_cons, hdrop_len]; omega
      have hne : alignToDword a ≠ base := by
        intro heq
        have h1 : (alignToDword a).toNat = base.toNat := congrArg BitVec.toNat heq
        rw [alignToDword_toNat] at h1
        simp only [List.length_cons] at hout
        omega
      rw [ih _ hlt_n _ rfl _ (base + 8) (by omega) (by omega) (by omega)]
      exact getByte_setMem_of_align_ne s hne _

/-- Byte `i < bs.length` written by `writeBytesAsWords` reads back `bs[i]`. -/
theorem getByte_writeBytesAsWords_in (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hlt : base.toNat + ((bs.length + 7) / 8) * 8 < 2 ^ 64)
    {i : Nat} (hi : i < bs.length) :
    (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = bs[i] := by
  suffices ∀ n (bs : List (BitVec 8)), bs.length = n →
      ∀ (s : MachineState) (base : Word) (i : Nat),
        base.toNat % 8 = 0 →
        base.toNat + ((bs.length + 7) / 8) * 8 < 2 ^ 64 →
        (hi : i < bs.length) →
        (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = bs[i] from
    this bs.length bs rfl s base i hal hlt hi
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hlen s base i hal hlt hi
    cases bs with
    | nil => cases hi
    | cons b tl =>
      unfold MachineState.writeBytesAsWords
      dsimp only
      have hdrop_len : ((b :: tl).drop 8).length = (b :: tl).length - 8 := by simp
      have hlt_n : ((b :: tl).drop 8).length < n := by
        simp only [hdrop_len, List.length_cons] at *; omega
      have hbase8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add]
        have h8 : (8 : Word).toNat = 8 := rfl
        simp only [List.length_cons] at hlt
        rw [h8, Nat.mod_eq_of_lt (by omega)]
      have hstep_ceil : (((b :: tl).drop 8).length + 7) / 8 * 8 + 8 =
          (((b :: tl).length + 7) / 8) * 8 := by
        simp only [List.length_cons, hdrop_len]; omega
      by_cases hi8 : i < 8
      · have haddr : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          simp only [List.length_cons] at hlt
          have hi64 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
          rw [hi64, Nat.mod_eq_of_lt (by omega)]
        rw [getByte_writeBytesAsWords_out _ (base + 8) _ (by omega) (by omega) _ (Or.inl (by omega))]
        rw [getByte_setMem_aligned s hal _ hi8 (by simp only [List.length_cons] at hlt; omega)]
        rw [extractByte_bytesToWordLE _ hi8]
        have htake : ((b :: tl).take 8)[i]? = some (b :: tl)[i] := by
          rw [List.getElem?_take_of_lt hi8, List.getElem?_eq_getElem hi]
        rw [htake]; rfl
      · have hshift : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          apply BitVec.eq_of_toNat_eq
          have hlt_i : i < tl.length + 1 := by simpa [List.length_cons] using hi
          simp only [List.length_cons] at hlt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, hbase8, BitVec.toNat_ofNat]
          have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
          have h3 : (i - 8) % 2 ^ 64 = i - 8 := Nat.mod_eq_of_lt (by omega)
          rw [h1, h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hshift]
        have hi' : i - 8 < ((b :: tl).drop 8).length := by simp only [hdrop_len]; omega
        rw [ih _ hlt_n _ rfl _ (base + 8) (i - 8) (by omega) (by omega) hi']
        rw [List.getElem_drop]
        congr 1; omega

theorem add_word_const (b : Word) (x y : Nat) :
    (b + BitVec.ofNat 64 x) + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_assoc]

/-- `writeHash` writes the 4 little-endian 64-bit limbs of `answer` at `dst + 0, +8, +16, +24`. -/
theorem getMem_writeHash_word (s : MachineState) (answer : BitVec 256)
    (hlt : (s.getReg a2).toNat + 32 < 2 ^ 64) :
    (writeHash s answer).getMem (s.getReg a2) = answer.extractLsb' 0 64 ∧
    (writeHash s answer).getMem (s.getReg a2 + 8#64) = answer.extractLsb' 64 64 ∧
    (writeHash s answer).getMem (s.getReg a2 + 16#64) = answer.extractLsb' 128 64 ∧
    (writeHash s answer).getMem (s.getReg a2 + 24#64) = answer.extractLsb' 192 64 := by
  have hne : ∀ k₁ k₂ : Nat, k₁ < 32 → k₂ < 32 → k₁ ≠ k₂ →
      s.getReg a2 + BitVec.ofNat 64 k₁ ≠ s.getReg a2 + BitVec.ofNat 64 k₂ := by
    intro k₁ k₂ hk1 hk2 hne heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    have hk1' : k₁ % 2 ^ 64 = k₁ := Nat.mod_eq_of_lt (by omega)
    have hk2' : k₂ % 2 ^ 64 = k₂ := Nat.mod_eq_of_lt (by omega)
    rw [hk1', hk2', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    omega
  have ha0 : s.getReg a2 + 0#64 = s.getReg a2 := BitVec.add_zero _
  have h024 : s.getReg a2 ≠ s.getReg a2 + 24#64 := fun h => hne 0 24 (by omega) (by omega) (by omega) (by rw [ha0]; exact h)
  have h016 : s.getReg a2 ≠ s.getReg a2 + 16#64 := fun h => hne 0 16 (by omega) (by omega) (by omega) (by rw [ha0]; exact h)
  have h08 : s.getReg a2 ≠ s.getReg a2 + 8#64 := fun h => hne 0 8 (by omega) (by omega) (by omega) (by rw [ha0]; exact h)
  have ha1 : s.getReg a2 + 8 + 8 = s.getReg a2 + 16#64 := add_word_const (s.getReg a2) 8 8
  have ha2 : s.getReg a2 + 8 + 8 + 8 = s.getReg a2 + 24#64 := by
    rw [ha1]; exact add_word_const (s.getReg a2) 16 8
  have ha8 : s.getReg a2 + 8 = s.getReg a2 + 8#64 := rfl
  unfold writeHash
  simp only [getMem_setPC, writeWords_cons, writeWords_nil]
  rw [ha2, ha1, ha8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getMem_setMem_ne h024, getMem_setMem_ne h016, getMem_setMem_ne h08, getMem_setMem_eq]
  · rw [getMem_setMem_ne (hne 8 24 (by omega) (by omega) (by omega)),
      getMem_setMem_ne (hne 8 16 (by omega) (by omega) (by omega)),
      getMem_setMem_eq]
  · rw [getMem_setMem_ne (hne 16 24 (by omega) (by omega) (by omega)),
      getMem_setMem_eq]
  · rw [getMem_setMem_eq]

theorem getMem_writeHash_frame (s : MachineState) (answer : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg a2) (h1 : a ≠ s.getReg a2 + 8#64)
    (h2 : a ≠ s.getReg a2 + 16#64) (h3 : a ≠ s.getReg a2 + 24#64) :
    (writeHash s answer).getMem a = s.getMem a := by
  have ha1 : s.getReg a2 + 8 + 8 = s.getReg a2 + 16#64 := add_word_const _ 8 8
  have ha2 : s.getReg a2 + 8 + 8 + 8 = s.getReg a2 + 24#64 := by
    rw [ha1]; exact add_word_const _ 16 8
  have ha8 : s.getReg a2 + 8 = s.getReg a2 + 8#64 := rfl
  unfold writeHash
  simp only [getMem_setPC, writeWords_cons, writeWords_nil]
  rw [ha2, ha1, ha8]
  rw [getMem_setMem_ne h3, getMem_setMem_ne h2, getMem_setMem_ne h1, getMem_setMem_ne h0]

@[simp] theorem getReg_writeHash (s : MachineState) (answer : BitVec 256) (r : Reg) :
    (writeHash s answer).getReg r = s.getReg r := by
  simp [writeHash]

@[simp] theorem pc_writeHash (s : MachineState) (answer : BitVec 256) :
    (writeHash s answer).pc = s.pc + 4#64 := rfl

/-! ### Single-instruction `Steps` lemmas -/

section SingleStep

theorem step_addi {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_add {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.ADD rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_sub {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.SUB rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_andi {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ANDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 &&& signExtend12 imm)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_ori {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ORI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ||| signExtend12 imm)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_xori {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.XORI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ^^^ signExtend12 imm)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_slli {image : Image} {s : MachineState} {rd rs1 : Reg} {sh : BitVec 6}
    (hf : fetch image s = some (.base (.SLLI rd rs1 sh))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_srli {image : Image} {s : MachineState} {rd rs1 : Reg} {sh : BitVec 6}
    (hf : fetch image s = some (.base (.SRLI rd rs1 sh))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 >>> sh.toNat)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_lui {image : Image} {s : MachineState} {rd : Reg} {imm : BitVec 20}
    (hf : fetch image s = some (.base (.LUI rd imm))) :
    Steps image s 1 1
      ((s.setReg rd (((imm.zeroExtend 32 : BitVec 32) <<< 12).signExtend 64)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_ld {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1
      ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]) (Steps.refl _)

theorem step_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1
      ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]) (Steps.refl _)

theorem step_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : (s.getReg rs1 + signExtend12 off).toNat + 1 ≤ MEMORY_BYTES) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hav : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    simp only [accessValid, rangeValid, Nat.mod_one, decide_true, Bool.and_true, decide_eq_true_eq]
    exact hv
  exact Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hav, execInstrBr]) (Steps.refl _)

theorem step_sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : (s.getReg rs1 + signExtend12 off).toNat + 1 ≤ MEMORY_BYTES) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hav : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    simp only [accessValid, rangeValid, Nat.mod_one, decide_true, Bool.and_true, decide_eq_true_eq]
    exact hv
  exact Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, hav, execInstrBr]) (Steps.refl _)

theorem step_beq_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BEQ rs1 rs2 off)))
    (heq : s.getReg rs1 = s.getReg rs2) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 off)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, heq]) (Steps.refl _)

theorem step_beq_not_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BEQ rs1 rs2 off)))
    (hne : s.getReg rs1 ≠ s.getReg rs2) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hne]) (Steps.refl _)

theorem step_bne_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BNE rs1 rs2 off)))
    (hne : s.getReg rs1 ≠ s.getReg rs2) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 off)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hne]) (Steps.refl _)

theorem step_bne_not_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BNE rs1 rs2 off)))
    (heq : s.getReg rs1 = s.getReg rs2) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, heq]) (Steps.refl _)

theorem step_bltu_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 off)))
    (hlt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 off)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hlt]) (Steps.refl _)

theorem step_bltu_not_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BLTU rs1 rs2 off)))
    (hge : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hge]) (Steps.refl _)

theorem step_bgeu_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU rs1 rs2 off)))
    (hge : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend13 off)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hge]) (Steps.refl _)

theorem step_bgeu_not_taken {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU rs1 rs2 off)))
    (hlt : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    Steps image s 1 1 (s.setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hlt]) (Steps.refl _)

theorem step_jal {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

theorem step_jalr {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.JALR rd rs1 off))) :
    Steps image s 1 1
      ((s.setReg rd (s.pc + 4#64)).setPC ((s.getReg rs1 + signExtend12 off) &&& ~~~1#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

end SingleStep

/-! ### Common arithmetic / sign-extension helpers -/

theorem signExtend12_neg1  : signExtend12 0xFFF#12 = (-1#64) := by decide
theorem signExtend12_zero  : signExtend12 0#12 = 0#64 := by decide
theorem signExtend12_one   : signExtend12 1#12 = 1#64 := by decide
theorem signExtend12_eight : signExtend12 8#12 = 8#64 := by decide
theorem signExtend13_20    : signExtend13 20#13 = 20#64 := by decide
theorem signExtend13_28    : signExtend13 28#13 = 28#64 := by decide
theorem signExtend13_32    : signExtend13 32#13 = 32#64 := by decide
theorem signExtend21_neg16 : signExtend21 0x1FFFF0#21 = (-16#64) := by decide
theorem signExtend21_neg24 : signExtend21 0x1FFFE8#21 = (-24#64) := by decide
theorem signExtend21_neg28 : signExtend21 0x1FFFE4#21 = (-28#64) := by decide

theorem add_sub_self_word (b : Word) (k : Word) : (b + k) + (-k) = b := by
  rw [BitVec.add_assoc]
  have h : k + (-k) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    have hk : k.toNat < 2 ^ 64 := k.isLt
    by_cases h0 : k.toNat = 0
    · simp [h0]
    · have : (2 ^ 64 - k.toNat) % 2 ^ 64 = 2 ^ 64 - k.toNat := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.add_sub_cancel' (by omega)]
      simp
  rw [h, BitVec.add_zero]

theorem mask_even_word (x : Word) (hx : x.toNat % 2 = 0) :
    (x + signExtend12 0#12) &&& ~~~1#64 = x := by
  rw [signExtend12_zero, BitVec.add_zero]
  have h0bit : x.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, hx]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD', BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (1#64).getLsbD 0 = true := rfl
    rw [h1, h0bit]; rfl
  · have h1f : (1#64).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h1f]; simp

theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64 : Word).truncate 8 = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD', BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem word_pred_ofNat {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + (-1#64) = BitVec.ofNat 64 n := by
  have hneg1 : (-1#64 : Word).toNat = 2 ^ 64 - 1 := by decide
  have hn1 : (n + 1) % 2 ^ 64 = n + 1 := Nat.mod_eq_of_lt hlt
  have hn0 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hneg1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hn1, hn0]
  omega

/-! ### `HALT` and `HASH` macros -/

theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg t0 = 1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg a0 = 0#64 then .success else .failure,
             state := s, cycles := 1, compressions := 0 } := by
  simp [Riscv.execute, hf, ht0]

def haltOk : List (BitVec 32) :=
  [addi t0 zero 1#12, addi a0 zero 0#12, ecall]

def haltFail : List (BitVec 32) :=
  [addi t0 zero 1#12, addi a0 zero 1#12, ecall]

theorem execute_haltOk {image : Image} {base : Word} {s : MachineState} (fuel : Nat)
    (hcode : CodeAt image base haltOk) (hpc : s.pc = base) :
    Riscv.execute image (fuel + 3) s =
      pure { exit := .success,
             state := ((s.setReg t0 1#64).setReg a0 0#64).setPC (base + 8#64),
             cycles := 3, compressions := 0 } := by
  have hf0 : fetch image s = some (.base (.ADDI t0 zero 1#12)) :=
    codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc)
  have h1 : Steps image s 1 1 ((s.setReg t0 1#64).setPC (base + 4#64)) :=
    (step_addi hf0).of_state_eq (by rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc])
  set s1 := (s.setReg t0 1#64).setPC (base + 4#64)
  have hf1 : fetch image s1 = some (.base (.ADDI a0 zero 0#12)) :=
    codeAt_fetch_at hcode (i := 1) (by rfl) (decode_addi ..) rfl
  have h2 : Steps image s1 1 1 (((s.setReg t0 1#64).setReg a0 0#64).setPC (base + 8#64)) :=
    (step_addi hf1).of_state_eq (by
      simp only [s1, getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
  set s2 := ((s.setReg t0 1#64).setReg a0 0#64).setPC (base + 8#64)
  have h12 := Steps.trans h1 h2
  have hfe : fetch image s2 = some (.base .ECALL) :=
    codeAt_fetch_at hcode (i := 2) (by rfl) decode_ecall rfl
  have ht0 : s2.getReg t0 = 1#64 := by
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha0 : s2.getReg a0 = 0#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  rw [show fuel + 3 = (fuel + 1) + 2 by omega, Steps.execute h12 (fuel + 1),
    execute_halt fuel hfe ht0]
  simp [ha0, Execution.charge]

theorem execute_haltFail {image : Image} {base : Word} {s : MachineState} (fuel : Nat)
    (hcode : CodeAt image base haltFail) (hpc : s.pc = base) :
    Riscv.execute image (fuel + 3) s =
      pure { exit := .failure,
             state := ((s.setReg t0 1#64).setReg a0 1#64).setPC (base + 8#64),
             cycles := 3, compressions := 0 } := by
  have hf0 : fetch image s = some (.base (.ADDI t0 zero 1#12)) :=
    codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc)
  have h1 : Steps image s 1 1 ((s.setReg t0 1#64).setPC (base + 4#64)) :=
    (step_addi hf0).of_state_eq (by rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc])
  set s1 := (s.setReg t0 1#64).setPC (base + 4#64)
  have hf1 : fetch image s1 = some (.base (.ADDI a0 zero 1#12)) :=
    codeAt_fetch_at hcode (i := 1) (by rfl) (decode_addi ..) rfl
  have h2 : Steps image s1 1 1 (((s.setReg t0 1#64).setReg a0 1#64).setPC (base + 8#64)) :=
    (step_addi hf1).of_state_eq (by
      simp only [s1, getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd])
  set s2 := ((s.setReg t0 1#64).setReg a0 1#64).setPC (base + 8#64)
  have h12 := Steps.trans h1 h2
  have hfe : fetch image s2 = some (.base .ECALL) :=
    codeAt_fetch_at hcode (i := 2) (by rfl) decode_ecall rfl
  have ht0 : s2.getReg t0 = 1#64 := by
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha0 : s2.getReg a0 = 1#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  rw [show fuel + 3 = (fuel + 1) + 2 by omega, Steps.execute h12 (fuel + 1),
    execute_halt fuel hfe ht0]
  simp [ha0, Execution.charge]

/-- Call `HASH(src = gp + srcOff, len = byteLen, dst = gp + dstOff)`. 5 instructions. -/
def hashScratch (srcOff byteLen dstOff : BitVec 12) : List (BitVec 32) :=
  [addi a0 gp srcOff, addi a1 zero byteLen, addi a2 gp dstOff, addi t0 zero 0#12, ecall]

theorem execute_hashScratch {image : Image} {base : Word} {s : MachineState} (fuel : Nat)
    {srcOff byteLen dstOff : BitVec 12}
    (hcode : CodeAt image base (hashScratch srcOff byteLen dstOff))
    (hpc : s.pc = base)
    (hsrc_al : (s.getReg gp + signExtend12 srcOff).toNat % 8 = 0)
    (hlen_pos : 0 < (signExtend12 byteLen).toNat ∧ (signExtend12 byteLen).toNat % 64 = 0)
    (hsrc_rng : (s.getReg gp + signExtend12 srcOff).toNat + (signExtend12 byteLen).toNat ≤ MEMORY_BYTES)
    (hdst_al : (s.getReg gp + signExtend12 dstOff).toNat % 8 = 0)
    (hdst_rng : (s.getReg gp + signExtend12 dstOff).toNat + 32 ≤ MEMORY_BYTES) :
    let src := s.getReg gp + signExtend12 srcOff
    let len := signExtend12 byteLen
    let dst := s.getReg gp + signExtend12 dstOff
    let s4 := ((((s.setReg a0 src).setReg a1 len).setReg a2 dst).setReg t0 0#64).setPC (base + 16#64)
    Riscv.execute image (fuel + 5) s = (do
      let ans ← HashSpec.query (hashInput s4)
      (fun r => r.charge (4 + ORACLE_QUERY_RISCV_CYCLES * (hashInput s4).blocks)
        (hashInput s4).blocks) <$> Riscv.execute image fuel (writeHash s4 ans)) := by
  intro src len dst s4
  have st0 : Steps image s 1 1 ((s.setReg a0 src).setPC (base + 4#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc))).of_state_eq (by
      rw [hpc])
  have st1 : Steps image ((s.setReg a0 src).setPC (base + 4#64)) 1 1
      (((s.setReg a0 src).setReg a1 len).setPC (base + 8#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
      simp only [getReg_zero, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC,
        add_word_const, Nat.reduceAdd, len])
  have st2 : Steps image (((s.setReg a0 src).setReg a1 len).setPC (base + 8#64)) 1 1
      ((((s.setReg a0 src).setReg a1 len).setReg a2 dst).setPC (base + 12#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
      simp only [getReg_setPC, pc_setPC', setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, dst]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide)])
  have st3 : Steps image ((((s.setReg a0 src).setReg a1 len).setReg a2 dst).setPC (base + 12#64)) 1 1 s4 :=
    (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
      simp only [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC',
        setReg_setPC, setPC_setPC, add_word_const, Nat.reduceAdd, s4])
  have hpre : Steps image s 4 4 s4 :=
    Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 st3))) (by omega) (by omega)
  have hfe : fetch image s4 = some (.base .ECALL) :=
    codeAt_fetch_at hcode (i := 4) (by rfl) decode_ecall rfl
  have ht0 : s4.getReg t0 = 0#64 := by
    simp only [s4, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have ha0 : s4.getReg a0 = src := by
    simp only [s4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have ha1 : s4.getReg a1 = len := by
    simp only [s4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_eq (by decide)]
  have ha2 : s4.getReg a2 = dst := by
    simp only [s4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have hv : hashArgumentsValid s4 = true := by
    unfold hashArgumentsValid rangeValid
    change (decide ((s4.getReg a0).toNat % 8 = 0) &&
            decide (0 < (s4.getReg a1).toNat ∧ (s4.getReg a1).toNat % 64 = 0) &&
            decide ((s4.getReg a0).toNat + (s4.getReg a1).toNat ≤ MEMORY_BYTES) &&
            decide ((s4.getReg a2).toNat % 8 = 0) &&
            decide ((s4.getReg a2).toNat + 32 ≤ MEMORY_BYTES)) = true
    rw [ha0, ha1, ha2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨hsrc_al, hlen_pos.1, hlen_pos.2⟩, hsrc_rng⟩, hdst_al⟩, hdst_rng⟩
  rw [show fuel + 5 = (fuel + 1) + 4 by omega, Steps.execute hpre (fuel + 1),
    execute_hash fuel hfe ht0 hv]
  simp only [map_bind, Functor.map_map, charge_charge, Nat.zero_add]

end ShrincsGolfCandidate.W2.Asm

#print axioms ShrincsGolfCandidate.W2.Asm.execute_haltOk
#print axioms ShrincsGolfCandidate.W2.Asm.execute_hashScratch
#print axioms ShrincsGolfCandidate.W2.Asm.getByte_writeBytesAsWords_in
