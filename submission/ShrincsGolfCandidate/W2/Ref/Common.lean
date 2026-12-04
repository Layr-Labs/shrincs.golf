import ShrincsGolfCandidate.W2.Prog.Common
import ShrincsGolfCandidate.W2.Spec.Scheme

/-!
# Wave 2 Shared Machine-to-Spec Refinement Primitives & Common Procedure Specs

Provides:
1. `step_or`, sign-extension constants, and 64-bit word packing lemmas for `Spec.addrHdr`
   and `Spec` digest unpacking (`powVal`, `hmsgPos`, `hmsgForsIdx`, `wotsDigit`, `wotsB0Zero`).
2. `BytesAt`, `Words16At`, `Words32At` memory predicates and exact `hashInput` bridges for all
   8 verification query domains (`qHmsg`, `qForsLeaf`, `qForsNode`, `qForsRoots`,
   `qDigestC`, `qChain`, `qWotsPk`, `qXmssNode`).
3. `ExecMatches` joint CPS refinement + universal cycle-ceiling framework.
4. Verified specs of `procWotsDigestUnpack`, `procWotsChain`, `procXmssClimb`, `procForsClimb`.
-/

namespace ShrincsGolfCandidate.W2.Ref
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm ShrincsGolfCandidate.W2.Prog ShrincsGolfCandidate.W2.Spec
open MachineState OracleComp

/-! ### 1. Extra single-step, bit-arithmetic, and sign-extension helpers -/

theorem step_or {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.OR rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

private theorem nat_testBit_of_lt {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private theorem nat_testBit_add_mul_pow_lt {a b k i : Nat} (hi : i < k) :
    (a + 2 ^ k * b).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
    have hsub : k - i = (k - i - 1) + 1 := by omega
    conv_lhs => rw [hsub, Nat.pow_succ']
  rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), hpow2, Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

private theorem nat_testBit_add_mul_pow_ge {a b k i : Nat} (ha : a < 2 ^ k) (hi : k ≤ i) :
    (a + 2 ^ k * b).testBit i = b.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem bitvec_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact nat_testBit_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega : 0 < 2) hi))

theorem signExtend12_val {n : Nat} (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [signExtend12, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat]
  split_ifs with h12
  · simp [h12]
  · have hmsb : (BitVec.ofNat 12 n).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp only [BitVec.getLsbD_ofNat, show (11 : Nat) < 12 by omega, decide_true, Bool.true_and]
      exact nat_testBit_of_lt (by omega)
    rw [hmsb]; symm
    have hpow : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 11 ≤ i)
    exact nat_testBit_of_lt (by omega)

theorem signExtend13_val {n : Nat} (hn : n < 4096) :
    signExtend13 (BitVec.ofNat 13 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [signExtend13, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat]
  split_ifs with h13
  · simp [h13]
  · have hmsb : (BitVec.ofNat 13 n).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp only [BitVec.getLsbD_ofNat, show (12 : Nat) < 13 by omega, decide_true, Bool.true_and]
      exact nat_testBit_of_lt (by omega)
    rw [hmsb]; symm
    have hpow : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ i)
    exact nat_testBit_of_lt (by omega)

theorem signExtend21_val {n : Nat} (hn : n < 1048576) :
    signExtend21 (BitVec.ofNat 21 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [signExtend21, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat]
  split_ifs with h21
  · simp [h21]
  · have hmsb : (BitVec.ofNat 21 n).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp only [BitVec.getLsbD_ofNat, show (20 : Nat) < 21 by omega, decide_true, Bool.true_and]
      exact nat_testBit_of_lt (by omega)
    rw [hmsb]; symm
    have hpow : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 20 ≤ i)
    exact nat_testBit_of_lt (by omega)

theorem signExtend13_neg20  : signExtend13 0x1FEC#13 = (-20#64) := by decide
theorem signExtend13_neg24  : signExtend13 0x1FE8#13 = (-24#64) := by decide
theorem signExtend13_neg48  : signExtend13 0x1FD0#13 = (-48#64) := by decide
theorem signExtend13_neg168 : signExtend13 0x1F58#13 = (-168#64) := by decide
theorem signExtend13_neg176 : signExtend13 0x1F50#13 = (-176#64) := by decide
theorem signExtend13_neg152 : signExtend13 0x1F68#13 = (-152#64) := by decide
theorem signExtend13_neg160 : signExtend13 0x1F60#13 = (-160#64) := by decide

theorem add_word_sub (b : Word) (m k : Nat) (h : k ≤ m) :
    (b + BitVec.ofNat 64 m) + (-BitVec.ofNat 64 k) = b + BitVec.ofNat 64 (m - k) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have hm := Nat.div_add_mod m (2 ^ 64)
  have hk := Nat.div_add_mod k (2 ^ 64)
  have hmk := Nat.div_add_mod (m - k) (2 ^ 64)
  by_cases hkz : k % 2 ^ 64 = 0
  · rw [hkz]; omega
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k % 2 ^ 64 < 2 ^ 64)]; omega

/-! ### 2. 64-bit word packing for `Spec.addrHdr` -/

/-- Word 0 of `addrHdr tag layer treeAddr ...`: `tag || layer<<8 || treeAddr<<16`. -/
def addrHdrW0 (tag layer : Byte) (treeAddr : BitVec 48) : Word :=
  BitVec.cast (by decide) (leCat tag (leCat layer treeAddr))

/-- Word 1 of `addrHdr ... fA fB fC fD`: `fA || fB<<16 || fC<<32 || fD<<48`. -/
def addrHdrW1 (fA fB fC fD : BitVec 16) : Word :=
  BitVec.cast (by decide) (leCat fA (leCat fB (leCat fC fD)))

theorem addrHdr_extract_w0 (tag layer : Byte) (treeAddr : BitVec 48) (fA fB fC fD : BitVec 16) :
    (addrHdr tag layer treeAddr fA fB fC fD).extractLsb' 0 64 = addrHdrW0 tag layer treeAddr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
    Nat.zero_add, hi, decide_true, Bool.true_and, ite_true]

theorem addrHdr_extract_w1 (tag layer : Byte) (treeAddr : BitVec 48) (fA fB fC fD : BitVec 16) :
    (addrHdr tag layer treeAddr fA fB fC fD).extractLsb' 64 64 = addrHdrW1 fA fB fC fD := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬ (64 + i < 64) := by omega
  simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
    hi, decide_true, Bool.true_and, hge, ite_false, Nat.add_sub_cancel_left]

theorem addrHdrW0_eq_or (tag layer : Byte) (treeAddr : BitVec 48) :
    addrHdrW0 tag layer treeAddr =
      tag.zeroExtend 64 ||| ((layer.zeroExtend 64) <<< 8) ||| ((treeAddr.zeroExtend 64) <<< 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [addrHdrW0, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    simp [h8, h16]
  · have htag : tag.getLsbD i = false := bitvec_getLsbD_of_ge tag (by omega)
    by_cases h16 : i < 16
    · have hi8 : i - 8 < 8 := by omega
      have hi8_64 : i - 8 < 64 := by omega
      simp [h8, h16, htag, hi8, hi8_64]
    · have hlay : layer.getLsbD (i - 8) = false := bitvec_getLsbD_of_ge layer (by omega)
      have hi8 : ¬ i - 8 < 8 := by omega
      have hi16_64 : i - 16 < 64 := by omega
      have hsub : i - 8 - 8 = i - 16 := by omega
      simp [h8, h16, htag, hlay, hi8, hi16_64, hsub]

theorem addrHdrW1_eq_or (fA fB fC fD : BitVec 16) :
    addrHdrW1 fA fB fC fD =
      fA.zeroExtend 64 ||| ((fB.zeroExtend 64) <<< 16) |||
      ((fC.zeroExtend 64) <<< 32) ||| ((fD.zeroExtend 64) <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [addrHdrW1, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have h32 : i < 32 := by omega
    have h48 : i < 48 := by omega
    simp [h16, h32, h48]
  · have hfA : fA.getLsbD i = false := bitvec_getLsbD_of_ge fA (by omega)
    by_cases h32 : i < 32
    · have h48 : i < 48 := by omega
      have hi16 : i - 16 < 16 := by omega
      have hi16_64 : i - 16 < 64 := by omega
      simp [h16, h32, h48, hfA, hi16, hi16_64]
    · have hfB : fB.getLsbD (i - 16) = false := bitvec_getLsbD_of_ge fB (by omega)
      by_cases h48 : i < 48
      · have hi16 : ¬ i - 16 < 16 := by omega
        have hi32 : i - 32 < 16 := by omega
        have hi32_64 : i - 32 < 64 := by omega
        have hsub : i - 16 - 16 = i - 32 := by omega
        simp [h16, h32, h48, hfA, hfB, hi16, hi32, hi32_64, hsub]
      · have hfC : fC.getLsbD (i - 32) = false := bitvec_getLsbD_of_ge fC (by omega)
        have hi16 : ¬ i - 16 < 16 := by omega
        have hi32 : ¬ i - 16 - 16 < 16 := by omega
        have hi48_64 : i - 48 < 64 := by omega
        have hsub : i - 16 - 16 - 16 = i - 48 := by omega
        simp [h16, h32, h48, hfA, hfB, hfC, hi16, hi32, hi48_64, hsub]

theorem addrHdrW1_zeroD_toNat (fA fB : BitVec 16) (step : Nat) (hstep : step < 2 ^ 16) :
    (addrHdrW1 fA fB (BitVec.ofNat 16 step) 0#16).toNat =
      fA.toNat + fB.toNat * 2 ^ 16 + step * 2 ^ 32 := by
  have heq : addrHdrW1 fA fB (BitVec.ofNat 16 step) 0#16 =
      BitVec.ofNat 64 (fA.toNat + fB.toNat * 2 ^ 16 + step * 2 ^ 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addrHdrW1, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and]
    have hmul : fA.toNat + fB.toNat * 2 ^ 16 + step * 2 ^ 32 =
        fA.toNat + 2 ^ 16 * (fB.toNat + 2 ^ 16 * step) := by ring
    rw [hmul]
    by_cases h16 : i < 16
    · rw [if_pos h16, nat_testBit_add_mul_pow_lt h16, BitVec.getLsbD]
    · rw [if_neg h16, nat_testBit_add_mul_pow_ge fA.isLt (by omega)]
      by_cases h32 : i < 32
      · have hi16 : i - 16 < 16 := by omega
        rw [if_pos hi16, nat_testBit_add_mul_pow_lt hi16, BitVec.getLsbD]
      · have hi16 : ¬ i - 16 < 16 := by omega
        rw [if_neg hi16, nat_testBit_add_mul_pow_ge fB.isLt (by omega)]
        have hsub : i - 16 - 16 = i - 32 := by omega
        rw [hsub]
        by_cases h48 : i < 48
        · have hi32 : i - 32 < 16 := by omega
          rw [if_pos hi32]; simp [hi32]
        · have hi32 : ¬ i - 32 < 16 := by omega
          rw [if_neg hi32]
          simp only [Nat.zero_testBit, Bool.and_false]
          symm
          have hpow : 2 ^ 16 ≤ 2 ^ (i - 32) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ i - 32)
          exact nat_testBit_of_lt (by omega)
  rw [heq, BitVec.toNat_ofNat]
  have hA := fA.isLt; have hB := fB.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem addrHdrW1_step_add (fA fB : BitVec 16) (step : Nat) (hstep : step + 1 < 2 ^ 16) :
    addrHdrW1 fA fB (BitVec.ofNat 16 step) 0#16 + ((1#64 : Word) <<< 32) =
      addrHdrW1 fA fB (BitVec.ofNat 16 (step + 1)) 0#16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, addrHdrW1_zeroD_toNat fA fB step (by omega),
    addrHdrW1_zeroD_toNat fA fB (step + 1) hstep]
  have hsh : ((1#64 : Word) <<< 32).toNat = 2 ^ 32 := by decide
  rw [hsh]
  have hA := fA.isLt; have hB := fB.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  ring

/-! ### 3. Memory Predicates (`BytesAt`, `Words16At`, `Words32At`) and `Query` Bridges -/

/-- Exact byte-by-byte representation of `x : Bytes m` at `[addr .. addr + m)`. -/
def BytesAt (s : MachineState) (addr : Word) {m : Nat} (x : Bytes m) : Prop :=
  ∀ i < m, s.getByte (addr + BitVec.ofNat 64 i) = x.extractLsb' (8 * i) 8

/-- Aligned 2-word (16-byte) little-endian representation of `x : Bytes 16`. -/
def Words16At (s : MachineState) (addr : Word) (x : Bytes 16) : Prop :=
  s.getMem addr = x.extractLsb' 0 64 ∧
  s.getMem (addr + 8#64) = x.extractLsb' 64 64

/-- Aligned 4-word (32-byte) little-endian representation of `x : BitVec 256`. -/
def Words32At (s : MachineState) (addr : Word) (x : BitVec 256) : Prop :=
  s.getMem addr = x.extractLsb' 0 64 ∧
  s.getMem (addr + 8#64) = x.extractLsb' 64 64 ∧
  s.getMem (addr + 16#64) = x.extractLsb' 128 64 ∧
  s.getMem (addr + 24#64) = x.extractLsb' 192 64

theorem words32At_of_writeHash (s : MachineState) (ans : BitVec 256)
    (hrng : (s.getReg a2).toNat + 32 ≤ MEMORY_BYTES) :
    Words32At (writeHash s ans) (s.getReg a2) ans := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact getMem_writeHash_word s ans (by omega)

theorem words16At_of_writeHash (s : MachineState) (ans : BitVec 256)
    (hrng : (s.getReg a2).toNat + 32 ≤ MEMORY_BYTES) :
    Words16At (writeHash s ans) (s.getReg a2) (trunc128 ans) := by
  have ⟨h0, h1, _, _⟩ := words32At_of_writeHash s ans hrng
  constructor
  · rw [h0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [trunc128, hi]
  · rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [trunc128, hi]

theorem bytesAt_slice {s : MachineState} {addr : Word} {m : Nat} {x : Bytes m}
    (h : BytesAt s addr x) (off len : Nat) (hlen : off + len ≤ m) :
    BytesAt s (addr + BitVec.ofNat 64 off) (x.extractLsb' (8 * off) (8 * len)) := by
  intro i hi
  rw [add_word_const, h (off + i) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  have h1 : 8 * i + b < 8 * len := by omega
  have h2 : 8 * off + (8 * i + b) = 8 * (off + i) + b := by omega
  simp [h1, h2]

theorem bytesAt_of_writeBytesAsWords {s : MachineState} {base : Word} {m : Nat}
    (hal : base.toNat % 8 = 0) (hrng : base.toNat + m ≤ MEMORY_BYTES)
    (x : Bytes m) :
    BytesAt (writeBytesAsWords s base (ShrincsGolf.bytes x)) base x := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro i hi
  have hlen : (ShrincsGolf.bytes x).length = m := by simp [ShrincsGolf.bytes]
  have hlt : base.toNat + (((ShrincsGolf.bytes x).length + 7) / 8) * 8 < 2 ^ 64 := by
    rw [hlen]; omega
  have hget := getByte_writeBytesAsWords_in s base (ShrincsGolf.bytes x) hal hlt
    (i := i) (by rw [hlen]; exact hi)
  rw [hget]
  simp [ShrincsGolf.bytes]

theorem words16At_of_bytesAt {s : MachineState} {addr : Word} {x : Bytes 16}
    (hal : addr.toNat % 8 = 0) (hrng : addr.toNat + 16 ≤ MEMORY_BYTES)
    (h : BytesAt s addr x) :
    Words16At s addr x := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hword : ∀ k < 2, s.getMem (addr + BitVec.ofNat 64 (8 * k)) = x.extractLsb' (64 * k) 64 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hb8 : b / 8 < 8 := by omega
    have hmod : b % 8 < 8 := Nat.mod_lt b (by omega)
    have hget := h (8 * k + b / 8) (by omega)
    have h8k : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hsum_lt : addr.toNat + 8 * k < 2 ^ 64 := by omega
    have hadd_to : (addr + BitVec.ofNat 64 (8 * k)).toNat = addr.toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h8k, Nat.mod_eq_of_lt hsum_lt]
    have hal' : (addr + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [hadd_to]; omega
    have hbyte : s.getByte (addr + BitVec.ofNat 64 (8 * k + b / 8)) =
        extractByte (s.getMem (addr + BitVec.ofNat 64 (8 * k))) (b / 8) := by
      have h1 : addr + BitVec.ofNat 64 (8 * k + b / 8) =
          (addr + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 (b / 8) := by
        rw [add_word_const]
      rw [h1]
      unfold MachineState.getByte
      obtain ⟨ha1, ha2⟩ := aligned_add (addr + BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 (b / 8)) hal'
      rw [ha1, ha2, byteOffset_eq]
      have hto : (BitVec.ofNat 64 (b / 8)).toNat = b / 8 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal0 : alignToDword (BitVec.ofNat 64 (b / 8)) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have h0 : (0#64 : Word).toNat = 0 := rfl
        rw [alignToDword_toNat, hto, h0]; omega
      rw [hal0, BitVec.add_zero, hto, Nat.mod_eq_of_lt hb8]
    rw [hbyte] at hget
    have hbit := congrArg (fun bv : BitVec 8 => bv.getLsbD (b % 8)) hget
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hmod,
      decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb'] at hbit
    have hidx1 : (b / 8) * 8 + b % 8 = b := by omega
    have hidx2 : 8 * (8 * k + b / 8) + b % 8 = 64 * k + b := by omega
    rw [hidx1, hidx2] at hbit
    rw [BitVec.getLsbD_extractLsb']
    simpa [hb] using hbit
  exact ⟨by simpa using hword 0 (by omega), by simpa using hword 1 (by omega)⟩

theorem bytesAt_of_words16At {s : MachineState} {addr : Word} {x : Bytes 16}
    (hal : addr.toNat % 8 = 0) (hrng : addr.toNat + 16 ≤ MEMORY_BYTES)
    (h : Words16At s addr x) :
    BytesAt s addr x := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro i hi
  have hk : i / 8 < 2 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt i (by omega)
  have haddr : addr + BitVec.ofNat 64 i =
      (addr + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
    rw [add_word_const]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have h8k : (8 * (i / 8)) % 2 ^ 64 = 8 * (i / 8) := Nat.mod_eq_of_lt (by omega)
  have hsum_lt : addr.toNat + 8 * (i / 8) < 2 ^ 64 := by omega
  have hadd_to : (addr + BitVec.ofNat 64 (8 * (i / 8))).toNat = addr.toNat + 8 * (i / 8) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h8k, Nat.mod_eq_of_lt hsum_lt]
  have hal' : (addr + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by rw [hadd_to]; omega
  rw [haddr]
  unfold MachineState.getByte
  obtain ⟨ha1, ha2⟩ := aligned_add (addr + BitVec.ofNat 64 (8 * (i / 8))) (BitVec.ofNat 64 (i % 8)) hal'
  rw [ha1, ha2, byteOffset_eq]
  have hto : (BitVec.ofNat 64 (i % 8)).toNat = i % 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal0 : alignToDword (BitVec.ofNat 64 (i % 8)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h0 : (0#64 : Word).toNat = 0 := rfl
    rw [alignToDword_toNat, hto, h0]; omega
  rw [hal0, BitVec.add_zero, hto, Nat.mod_eq_of_lt hm]
  have hmem : s.getMem (addr + BitVec.ofNat 64 (8 * (i / 8))) = x.extractLsb' (64 * (i / 8)) 64 := by
    have : i / 8 = 0 ∨ i / 8 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; simpa using h.1
    · rw [h1]; simpa using h.2
  rw [hmem]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hb, decide_true,
    Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  have hlt : (i % 8) * 8 + b < 64 := by omega
  have hidx : 64 * (i / 8) + ((i % 8) * 8 + b) = 8 * i + b := by omega
  simp [hlt, hidx]

private theorem nat_mod_mul_split (x a b : Nat) :
    x % (a * b) = x % a + (x / a % b) * a := by
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have h3 : x = (a * b) * (x / a / b) + (x % a + (x / a % b) * a) := by
    calc x = a * (x / a) + x % a := h1.symm
      _ = a * (b * (x / a / b) + x / a % b) + x % a := by rw [h2]
      _ = (a * b) * (x / a / b) + (x % a + (x / a % b) * a) := by ring
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp only [Nat.mul_zero, Nat.mod_zero]; rw [Nat.mul_comm, Nat.add_comm]; exact h1.symm
    · have hlt : x % a + (x / a % b) * a < a * b := by
        have hma : x % a < a := Nat.mod_lt x (Nat.pos_of_ne_zero ha)
        have hmb : x / a % b + 1 ≤ b := Nat.mod_lt (x / a) (Nat.pos_of_ne_zero hb)
        calc x % a + (x / a % b) * a < a + (x / a % b) * a := Nat.add_lt_add_right hma _
          _ = (x / a % b + 1) * a := by ring
          _ ≤ b * a := Nat.mul_le_mul_right a hmb
          _ = a * b := Nat.mul_comm b a
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem readBuffer_eq_of_bytesAt {s : MachineState} {addr : Word} {m : Nat} {x : Bytes m}
    (_hrng : addr.toNat + m ≤ MEMORY_BYTES) (h : BytesAt s addr x) :
    readBuffer s addr.toNat m = x := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsum : (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (addr.toNat + i))).toNat * 2 ^ (8 * i)) =
      x.toNat := by
    have hkey : ∀ k ≤ m,
        (∑ i ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (addr.toNat + i))).toNat * 2 ^ (8 * i)) =
        x.toNat % 2 ^ (8 * k) := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.mod_one]
      | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          have haddr : BitVec.ofNat 64 (addr.toNat + k) = addr + BitVec.ofNat 64 k := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add]
          rw [haddr, h k (by omega)]
          have hto : (x.extractLsb' (8 * k) 8).toNat = (x.toNat / 2 ^ (8 * k)) % 2 ^ 8 := by
            simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
          rw [hto]
          have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 2 ^ 8 := by
            rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
          rw [hpow, nat_mod_mul_split]
    rw [hkey m (le_refl m), Nat.mod_eq_of_lt x.isLt]
  unfold readBuffer
  rw [hsum]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem readWords_getElem (s : MachineState) (base : Word) :
    ∀ (m j : Nat) (hj : j < m),
      (s.readWords base m)[j]'(by rw [readWords_length]; exact hj) =
        s.getMem (base + BitVec.ofNat 64 (8 * j))
  | 0, _, hj => by omega
  | m + 1, j, hj => by
      have hsucc := readWords_succ_last s base m
      have hget : (s.readWords base (m + 1))[j]'(by rw [readWords_length]; exact hj) =
          (s.readWords base m ++ [s.getMem (base + BitVec.ofNat 64 (8 * m))])[j]'(by
            rw [List.length_append, readWords_length, List.length_singleton]; exact hj) := by
        simp only [hsucc]
      rw [hget]
      by_cases hjm : j < m
      · rw [List.getElem_append_left (by rw [readWords_length]; exact hjm)]
        exact readWords_getElem s base m j hjm
      · have hjeq : j = m := by omega
        subst hjeq
        rw [List.getElem_append_right (by rw [readWords_length])]
        simp [readWords_length]

theorem getLsbD_ofNat_wordsToNat (ws : List Word) (i : Nat) (hi : i < 64 * ws.length) :
    (BitVec.ofNat (64 * ws.length) (wordsToNat ws)).getLsbD i =
      (ws[i / 64]'(by omega)).getLsbD (i % 64) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
      simp only [List.length_cons] at hi ⊢
      simp only [wordsToNat, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h64 : i < 64
      · have hdiv : i / 64 = 0 := Nat.div_eq_of_lt h64
        have hmod : i % 64 = i := Nat.mod_eq_of_lt h64
        simp only [hdiv, hmod, List.getElem_cons_zero]
        rw [nat_testBit_add_mul_pow_lt h64, BitVec.getLsbD]
      · have hdiv : i / 64 = (i - 64) / 64 + 1 := by
          have := Nat.div_eq_sub_div (by omega : 0 < 64) (by omega : 64 ≤ i); omega
        have hmod : i % 64 = (i - 64) % 64 := by
          have := Nat.mod_eq_sub_mod (by omega : 64 ≤ i); omega
        have hlt : i - 64 < 64 * rest.length := by omega
        rw [nat_testBit_add_mul_pow_ge w.isLt (by omega)]
        have ih' := ih (i - 64) hlt
        simp only [BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and] at ih'
        rw [ih']
        simp only [hdiv, hmod, List.getElem_cons_succ]

/-- General aligned multi-block `hashInput` builder from memory words at `ADDR_HASH_IN`. -/
theorem hashInput_eq_of_words {s : MachineState} {n : Nat} {payload : BitVec (8 * (64 * (n + 1)))}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = BitVec.ofNat 64 (64 * (n + 1)))
    (hn : 64 * (n + 1) < 2 ^ 64)
    (hwords : ∀ j < 8 * (n + 1),
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j)) = payload.extractLsb' (64 * j) 64) :
    hashInput s = ⟨n, payload⟩ := by
  have h10al : (s.getReg a0).toNat % 8 = 0 := by rw [h10]; decide
  have hin := hashInput_eq_words s n h11 hn h10al
  rw [hin, h10]
  unfold queryOfWords
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  dsimp only at hi
  have hlen : (s.readWords (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1))).length = 8 * (n + 1) :=
    readWords_length ..
  have hi' : i < 64 * (s.readWords (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1))).length := by
    rw [hlen]; omega
  have hbit := getLsbD_ofNat_wordsToNat (s.readWords (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1))) i hi'
  have hbit' : (BitVec.ofNat (8 * (64 * (n + 1)))
      (wordsToNat (s.readWords (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1))))).getLsbD i =
      ((s.readWords (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1)))[i / 64]'(by rw [hlen]; omega)).getLsbD (i % 64) := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi', Bool.true_and] at hbit
    exact hbit
  rw [hbit', readWords_getElem s (BitVec.ofNat 64 ADDR_HASH_IN) (8 * (n + 1)) (i / 64) (by omega)]
  have haddr : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 64)) =
      BitVec.ofNat 64 (ADDR_HASH_IN + 8 * (i / 64)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  rw [haddr, hwords (i / 64) (by omega)]
  simp only [BitVec.getLsbD_extractLsb', show i % 64 < 64 from Nat.mod_lt i (by omega),
    decide_true, Bool.true_and]
  have hidx : 64 * (i / 64) + i % 64 = i := by omega
  rw [hidx]

/-- General multi-block `hashInput` builder from byte-level `BytesAt` at `ADDR_HASH_IN`. -/
theorem hashInput_eq_of_bytesAt {s : MachineState} {n : Nat} {payload : Bytes (64 * (n + 1))}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = BitVec.ofNat 64 (64 * (n + 1)))
    (hrng : ADDR_HASH_IN + 64 * (n + 1) ≤ MEMORY_BYTES)
    (hbytes : BytesAt s (BitVec.ofNat 64 ADDR_HASH_IN) payload) :
    hashInput s = ⟨n, payload⟩ := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hn_lt : 64 * (n + 1) < 2 ^ 64 := by omega
  have hN : (s.getReg a1).toNat / 64 - 1 = n := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]; omega
  unfold hashInput
  change (⟨(s.getReg a1).toNat / 64 - 1,
    readBuffer s (s.getReg a0).toNat (64 * ((s.getReg a1).toNat / 64 - 1 + 1))⟩ : Query) = ⟨n, payload⟩
  generalize (s.getReg a1).toNat / 64 - 1 = N at hN ⊢
  subst hN
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [h10]
  have hto : (BitVec.ofNat 64 ADDR_HASH_IN).toNat = ADDR_HASH_IN := by decide
  rw [← hto]
  exact readBuffer_eq_of_bytesAt (by rw [hto]; exact hrng) hbytes

private theorem getLsbD_eq_of_idx {w : Nat} (x : BitVec w) {a b : Nat} (h : a = b) :
    x.getLsbD a = x.getLsbD b := by rw [h]

/-- 1-block `qChain` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qChain {s : MachineState} {layer : Byte} {treeIdx : BitVec 48}
    {leafIdx chainIdx step : BitVec 16} {node : Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CHAIN layer treeIdx)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 leafIdx chainIdx step 0#16)
    (hnode : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) node)
    (hz4 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) = 0#64)
    (hz5 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) = 0#64)
    (hz6 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64)
    (hz7 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64) :
    hashInput s = qChain layer treeIdx leafIdx chainIdx step node := by
  apply hashInput_eq_of_words (n := 0) h10 h11 (by decide)
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
      show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]; try rfl
  · rw [hnode.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 128 + i < 128 by omega, show 128 + i - 128 = i by omega, show i < 128 by omega]
  · have h3 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 3) = BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 := by decide
    rw [h3, hnode.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hz4]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 256 + i < 128 by omega, show ¬ 256 + i - 128 < 128 by omega]
  · rw [hz5]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 320 + i < 128 by omega, show ¬ 320 + i - 128 < 128 by omega]
  · rw [hz6]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 384 + i < 128 by omega, show ¬ 384 + i - 128 < 128 by omega]
  · rw [hz7]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 448 + i < 128 by omega, show ¬ 448 + i - 128 < 128 by omega]

/-- 1-block `qXmssNode` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qXmssNode {s : MachineState} {layer : Byte} {treeIdx : BitVec 48}
    {height nodeIdx : BitVec 16} {left right : Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_XMSS_NODE layer treeIdx)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 height nodeIdx 0#16 0#16)
    (hleft : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) left)
    (hright : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) right)
    (hz6 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64)
    (hz7 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64) :
    hashInput s = qXmssNode layer treeIdx height nodeIdx left right := by
  apply hashInput_eq_of_words (n := 0) h10 h11 (by decide)
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
      show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]; try rfl
  · rw [hleft.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 128 + i < 128 by omega, show 128 + i - 128 = i by omega, show i < 128 by omega]
  · have h3 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 3) = BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 := by decide
    rw [h3, hleft.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hright.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 256 + i < 128 by omega, show ¬ 256 + i - 128 < 128 by omega,
      show 256 + i - 128 - 128 = i by omega, show i < 128 by omega]
  · have h5 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 5) = BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 := by decide
    rw [h5, hright.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 320 + i < 128 by omega, show ¬ 320 + i - 128 < 128 by omega,
      show 320 + i - 128 - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hz6]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 384 + i < 128 by omega, show ¬ 384 + i - 128 < 128 by omega,
      show ¬ 384 + i - 128 - 128 < 128 by omega]
  · rw [hz7]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 448 + i < 128 by omega, show ¬ 448 + i - 128 < 128 by omega,
      show ¬ 448 + i - 128 - 128 < 128 by omega]

/-- 1-block `qForsNode` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qForsNode {s : MachineState} {pos : BitVec 48}
    {forsTree height nodeIdx : BitVec 16} {left right : Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_FORS_NODE 0#8 pos)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 forsTree height nodeIdx 0#16)
    (hleft : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) left)
    (hright : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) right)
    (hz6 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64)
    (hz7 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64) :
    hashInput s = qForsNode pos forsTree height nodeIdx left right := by
  apply hashInput_eq_of_words (n := 0) h10 h11 (by decide)
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
      show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]; try rfl
  · rw [hleft.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 128 + i < 128 by omega, show 128 + i - 128 = i by omega, show i < 128 by omega]
  · have h3 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 3) = BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 := by decide
    rw [h3, hleft.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hright.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 256 + i < 128 by omega, show ¬ 256 + i - 128 < 128 by omega,
      show 256 + i - 128 - 128 = i by omega, show i < 128 by omega]
  · have h5 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 5) = BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 := by decide
    rw [h5, hright.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 320 + i < 128 by omega, show ¬ 320 + i - 128 < 128 by omega,
      show 320 + i - 128 - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hz6]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 384 + i < 128 by omega, show ¬ 384 + i - 128 < 128 by omega,
      show ¬ 384 + i - 128 - 128 < 128 by omega]
  · rw [hz7]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 448 + i < 128 by omega, show ¬ 448 + i - 128 < 128 by omega,
      show ¬ 448 + i - 128 - 128 < 128 by omega]

/-- 1-block `qForsLeaf` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qForsLeaf {s : MachineState} {pos : BitVec 48}
    {forsTree leafIdx : BitVec 16} {skVal : Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_FORS_LEAF 0#8 pos)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 forsTree leafIdx 0#16 0#16)
    (hsk : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) skVal)
    (hz4 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) = 0#64)
    (hz5 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) = 0#64)
    (hz6 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64)
    (hz7 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64) :
    hashInput s = qForsLeaf pos forsTree leafIdx skVal := by
  apply hashInput_eq_of_words (n := 0) h10 h11 (by decide)
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
      show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]; try rfl
  · rw [hsk.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 128 + i < 128 by omega, show 128 + i - 128 = i by omega, show i < 128 by omega]
  · have h3 : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * 3) = BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 := by decide
    rw [h3, hsk.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega, show 64 + i < 128 by omega]
  · rw [hz4]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 256 + i < 128 by omega, show ¬ 256 + i - 128 < 128 by omega]
  · rw [hz5]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 320 + i < 128 by omega, show ¬ 320 + i - 128 < 128 by omega]
  · rw [hz6]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 384 + i < 128 by omega, show ¬ 384 + i - 128 < 128 by omega]
  · rw [hz7]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ 448 + i < 128 by omega, show ¬ 448 + i - 128 < 128 by omega]

/-- 3-block `qForsRoots` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qForsRoots {s : MachineState} {pos : BitVec 48} {roots : Fin 8 → Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 192#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_FORS_ROOTS 0#8 pos)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = 0#64)
    (hroots : ∀ t : Fin 8, Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * t.val)) (roots t))
    (hzeros : ∀ k < 6, s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 144 + 8 * k)) = 0#64) :
    hashInput s = qForsRoots pos roots := by
  apply hashInput_eq_of_words (n := 2) h10 h11 (by decide)
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · by_cases hj1 : j = 1
    · subst hj1; rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [addrHdr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
        show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left, BitVec.getLsbD_zero]
      split_ifs <;> simp
    · by_cases hjr : j < 18
      · let t : Fin 8 := ⟨(j - 2) / 2, by omega⟩
        have htval : t.val = (j - 2) / 2 := rfl
        have htr := hroots t
        by_cases hev : (j - 2) % 2 = 0
        · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
              BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * t.val) := by
            congr 1; omega
          rw [haddr, htr.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            getLsbD_leCatVec, hi, decide_true, Bool.true_and,
            show ¬ 64 * j + i < 128 by omega, ite_false,
            show 64 * j + i - 128 < 1024 by omega, ite_true, dite_true, Nat.zero_add]
          have hfin : t = ⟨(64 * j + i - 128) / 128, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmod : (64 * j + i - 128) % 128 = i := by omega
          rw [hmod, hfin]
        · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
              BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * t.val) + 8#64 := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN, htval]; omega
          rw [haddr, htr.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            getLsbD_leCatVec, hi, decide_true, Bool.true_and,
            show ¬ 64 * j + i < 128 by omega, ite_false,
            show 64 * j + i - 128 < 1024 by omega, ite_true, dite_true]
          have hfin : t = ⟨(64 * j + i - 128) / 128, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmod : (64 * j + i - 128) % 128 = 64 + i := by omega
          rw [hmod, hfin]
      · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
            BitVec.ofNat 64 (ADDR_HASH_IN + 144 + 8 * (j - 18)) := by congr 1; omega
        rw [haddr, hzeros (j - 18) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi, show ¬ 64 * j + i < 128 by omega, show ¬ 64 * j + i - 128 < 1024 by omega]

/-- 6-block `qWotsPk` query match from aligned words in `HASH_IN`. -/
theorem hashInput_qWotsPk {s : MachineState} {layer : Byte} {treeIdx : BitVec 48}
    {leafIdx : BitVec 16} {pks : Fin 20 → Bytes 16}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 384#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_WOTSPK layer treeIdx)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 leafIdx 0#16 0#16 0#16)
    (hpks : ∀ c : Fin 20, Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val)) (pks c))
    (hzeros : ∀ k < 6, s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 336 + 8 * k)) = 0#64) :
    hashInput s = qWotsPk layer treeIdx leafIdx pks := by
  apply hashInput_eq_of_words (n := 5) h10 h11 (by decide)
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [Nat.mul_zero, Nat.add_zero, hw0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [addrHdr, addrHdrW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ite_true]; try rfl
  · by_cases hj1 : j = 1
    · subst hj1; rw [Nat.mul_one, hw1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [addrHdr, addrHdrW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
        Nat.mul_one, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ite_true,
        show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]; try rfl
    · by_cases hjp : j < 42
      · let c : Fin 20 := ⟨(j - 2) / 2, by omega⟩
        have hcval : c.val = (j - 2) / 2 := rfl
        have hcr := hpks c
        by_cases hev : (j - 2) % 2 = 0
        · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
              BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) := by
            congr 1; omega
          rw [haddr, hcr.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            getLsbD_leCatVec, hi, decide_true, Bool.true_and,
            show ¬ 64 * j + i < 128 by omega, ite_false,
            show 64 * j + i - 128 < 2560 by omega, ite_true, dite_true, Nat.zero_add]
          have hfin : c = ⟨(64 * j + i - 128) / 128, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmod : (64 * j + i - 128) % 128 = i := by omega
          rw [hmod, hfin]
        · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
              BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) + 8#64 := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN, hcval]; omega
          rw [haddr, hcr.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat,
            getLsbD_leCatVec, hi, decide_true, Bool.true_and,
            show ¬ 64 * j + i < 128 by omega, ite_false,
            show 64 * j + i - 128 < 2560 by omega, ite_true, dite_true]
          have hfin : c = ⟨(64 * j + i - 128) / 128, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmod : (64 * j + i - 128) % 128 = 64 + i := by omega
          rw [hmod, hfin]
      · have haddr : BitVec.ofNat 64 (ADDR_HASH_IN + 8 * j) =
            BitVec.ofNat 64 (ADDR_HASH_IN + 336 + 8 * (j - 42)) := by congr 1; omega
        rw [haddr, hzeros (j - 42) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi, show ¬ 64 * j + i < 128 by omega, show ¬ 64 * j + i - 128 < 2560 by omega]

/-- 1-block `qHmsg` query match from byte-level fields in `HASH_IN`
(`0x02 || 0[7] || RC[20] || 0[4] || msg[32]`, in-range `powCtr < 2^26`, `R < 2^134`). -/
theorem hashInput_qHmsg {s : MachineState} {powCtr : Bytes 4} {msg : Message} {r : Bytes 17}
    (hc : powCtr.toNat < 2 ^ 26) (hr : r.toNat < 2 ^ 134)
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hb0 : s.getByte (BitVec.ofNat 64 ADDR_HASH_IN) = TAG_HMSG)
    (hz1 : ∀ i, 1 ≤ i → i < 8 → s.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) = 0#8)
    (hw : BytesAt s (BitVec.ofNat 64 ADDR_HASH_IN + 8#64) (rcEncode powCtr r))
    (hz2 : ∀ i, 28 ≤ i → i < 32 → s.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) = 0#8)
    (hm : BytesAt s (BitVec.ofNat 64 ADDR_HASH_IN + 32#64) msg) :
    hashInput s = qHmsg powCtr msg r := by
  rw [qHmsg_eq_wire msg hc hr]
  apply hashInput_eq_of_bytesAt (n := 0) h10 h11 (by decide)
  intro i hi
  by_cases h0 : i = 0
  · subst h0; simp only [BitVec.add_zero, hb0]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, Nat.mul_zero,
      Nat.zero_add, hb, decide_true, Bool.true_and, show b < 64 by omega, ite_true]
  · by_cases h8 : i < 8
    · rw [hz1 i (by omega) h8]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
        decide_true, Bool.true_and, show 8 * i + b < 64 by omega, ite_true,
        show ¬ 8 * i + b < 8 by omega, ite_false, BitVec.getLsbD_zero]
    · by_cases h28 : i < 28
      · have haddr : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
            (BitVec.ofNat 64 ADDR_HASH_IN + 8#64) + BitVec.ofNat 64 (i - 8) := by
          rw [add_word_const]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [haddr, hw (i - 8) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
          decide_true, Bool.true_and, show ¬ 8 * i + b < 64 by omega, ite_false,
          show 8 * i + b - 64 < 160 by omega, ite_true]
        exact getLsbD_eq_of_idx (rcEncode powCtr r) (by omega)
      · by_cases h32 : i < 32
        · rw [hz2 i (by omega) h32]; apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
            decide_true, Bool.true_and, show ¬ 8 * i + b < 64 by omega, ite_false,
            show ¬ 8 * i + b - 64 < 160 by omega, show 8 * i + b - 64 - 160 < 32 by omega,
            ite_true, BitVec.getLsbD_zero]
        · have haddr : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
              (BitVec.ofNat 64 ADDR_HASH_IN + 32#64) + BitVec.ofNat 64 (i - 32) := by
            rw [add_word_const]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [haddr, hm (i - 32) (by omega)]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
            decide_true, Bool.true_and, show ¬ 8 * i + b < 64 by omega, ite_false,
            show ¬ 8 * i + b - 64 < 160 by omega, show ¬ 8 * i + b - 64 - 160 < 32 by omega]
          exact getLsbD_eq_of_idx msg (by omega)

/-- 1-block `qDigestC` query match from header words, `msgRoot`, `wotsCtr`, and zero tail. -/
theorem hashInput_qDigestC {s : MachineState} {layer : Byte} {treeIdx : BitVec 48}
    {leafIdx : BitVec 16} {msgRoot : Bytes 16} {wotsCtr : Bytes 3}
    (h10 : s.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN)
    (h11 : s.getReg a1 = 64#64)
    (hw0 : s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_DIGESTC layer treeIdx)
    (hw1 : s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 leafIdx 0#16 0#16 0#16)
    (hmsg : Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) msgRoot)
    (hctr : BytesAt s (BitVec.ofNat 64 ADDR_HASH_IN + 32#64) wotsCtr)
    (hz : ∀ i, 35 ≤ i → i < 64 → s.getByte (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i) = 0#8) :
    hashInput s = qDigestC layer treeIdx leafIdx msgRoot wotsCtr := by
  have hhdrW : Words16At s (BitVec.ofNat 64 ADDR_HASH_IN)
      (addrHdr TAG_DIGESTC layer treeIdx leafIdx 0#16 0#16 0#16) := by
    constructor
    · rw [hw0, addrHdr_extract_w0]
    · have h8 : BitVec.ofNat 64 ADDR_HASH_IN + 8#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      rw [h8, hw1, addrHdr_extract_w1]
  have hhdrB := bytesAt_of_words16At (by decide) (by decide) hhdrW
  have hmsgB := bytesAt_of_words16At (by decide) (by decide) hmsg
  apply hashInput_eq_of_bytesAt (n := 0) h10 h11 (by decide)
  intro i hi
  by_cases h16 : i < 16
  · rw [hhdrB i h16]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show 8 * i + b < 128 by omega]
  · by_cases h32 : i < 32
    · have haddr : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
          BitVec.ofNat 64 (ADDR_HASH_IN + 16) + BitVec.ofNat 64 (i - 16) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]; omega
      rw [haddr, hmsgB (i - 16) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
        decide_true, Bool.true_and, show ¬ 8 * i + b < 128 by omega, ite_false,
        show 8 * i + b - 128 < 128 by omega, ite_true]
      exact getLsbD_eq_of_idx msgRoot (by omega)
    · by_cases h35 : i < 35
      · have haddr : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
            (BitVec.ofNat 64 ADDR_HASH_IN + 32#64) + BitVec.ofNat 64 (i - 32) := by
          rw [add_word_const]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [haddr, hctr (i - 32) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, getLsbD_leCat, hb,
          decide_true, Bool.true_and, show ¬ 8 * i + b < 128 by omega, ite_false,
          show ¬ 8 * i + b - 128 < 128 by omega, show 8 * i + b - 128 - 128 < 24 by omega, ite_true]
        exact getLsbD_eq_of_idx wotsCtr (by omega)
      · rw [hz i (by omega) hi]; apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [hb, show ¬ 8 * i + b < 128 by omega, show ¬ 8 * i + b - 128 < 128 by omega,
          show ¬ 8 * i + b - 128 - 128 < 24 by omega]

/-! ### 4. Joint CPS Refinement & Cycle-Ceiling Framework (`ExecMatches`) -/

/-- Joint machine-to-spec refinement and universal cycle-ceiling predicate:
1. Projecting `(exit, compressions)` from `Riscv.execute image fuel s` equals `spec`
   as `OracleComp HashSpec` (exact query order, inputs, and repeats).
2. For every oracle `H : Hash`, total machine cycles are bounded by `maxCyc`. -/
def ExecMatches (image : Image) (fuel : Nat) (s : MachineState)
    (spec : OracleComp HashSpec (Exit × Nat)) (maxCyc : Nat) : Prop :=
  ((fun e : Execution => (e.exit, e.compressions)) <$> Riscv.execute image fuel s = spec) ∧
  (∀ H : Hash, (evalWithAnswerFn H (Riscv.execute image fuel s)).cycles ≤ maxCyc)

theorem ExecMatches.mono_cycles {image : Image} {fuel : Nat} {s : MachineState}
    {spec : OracleComp HashSpec (Exit × Nat)} {c₁ c₂ : Nat}
    (h : ExecMatches image fuel s spec c₁) (hle : c₁ ≤ c₂) :
    ExecMatches image fuel s spec c₂ :=
  ⟨h.1, fun H => le_trans (h.2 H) hle⟩

theorem ExecMatches.of_spec_eq {image : Image} {fuel : Nat} {s : MachineState}
    {spec₁ spec₂ : OracleComp HashSpec (Exit × Nat)} {c : Nat}
    (h : ExecMatches image fuel s spec₁ c) (heq : spec₁ = spec₂) :
    ExecMatches image fuel s spec₂ c := by
  subst heq; exact h

theorem ExecMatches.of_steps {image : Image} {fuel k c maxCyc : Nat} {s t : MachineState}
    {spec : OracleComp HashSpec (Exit × Nat)}
    (hfuel : k ≤ fuel) (hsteps : Steps image s k c t)
    (hrest : ExecMatches image (fuel - k) t spec maxCyc) :
    ExecMatches image fuel s spec (c + maxCyc) := by
  have hf : fuel = (fuel - k) + k := by omega
  constructor
  · rw [hf, Steps.execute hsteps (fuel - k), Functor.map_map]
    have hcomp : (fun a : Execution => ((a.charge c 0).exit, (a.charge c 0).compressions)) =
        fun e : Execution => (e.exit, e.compressions) := by
      funext e; simp [Execution.charge]
    change (fun a : Execution => ((a.charge c 0).exit, (a.charge c 0).compressions)) <$>
      Riscv.execute image (fuel - k) t = spec
    rw [hcomp]; exact hrest.1
  · intro H
    rw [hf, Steps.execute hsteps (fuel - k), evalWithAnswerFn_map]
    simp only [Execution.charge]
    have := hrest.2 H
    omega

theorem ExecMatches.of_haltOk {image : Image} {base : Word} {s : MachineState} {fuel : Nat}
    (hfuel : 3 ≤ fuel) (hcode : CodeAt image base haltOk) (hpc : s.pc = base) :
    ExecMatches image fuel s (pure (.success, 0)) 3 := by
  unfold ExecMatches
  have hf : fuel = (fuel - 3) + 3 := by omega
  rw [hf, execute_haltOk (fuel - 3) hcode hpc]
  constructor
  · simp
  · intro H; simp

theorem ExecMatches.of_haltFail {image : Image} {base : Word} {s : MachineState} {fuel : Nat}
    (hfuel : 3 ≤ fuel) (hcode : CodeAt image base haltFail) (hpc : s.pc = base) :
    ExecMatches image fuel s (pure (.failure, 0)) 3 := by
  unfold ExecMatches
  have hf : fuel = (fuel - 3) + 3 := by omega
  rw [hf, execute_haltFail (fuel - 3) hcode hpc]
  constructor
  · simp
  · intro H; simp

theorem ExecMatches.of_hashScratch {image : Image} {base : Word} {s : MachineState}
    {fuel maxCyc : Nat} {srcOff byteLen dstOff : BitVec 12} {q : Query}
    {cont : BitVec 256 → OracleComp HashSpec (Exit × Nat)}
    (hfuel : 5 ≤ fuel)
    (hcode : CodeAt image base (hashScratch srcOff byteLen dstOff))
    (hpc : s.pc = base)
    (hsrc_al : (s.getReg gp + signExtend12 srcOff).toNat % 8 = 0)
    (hlen_pos : 0 < (signExtend12 byteLen).toNat ∧ (signExtend12 byteLen).toNat % 64 = 0)
    (hsrc_rng : (s.getReg gp + signExtend12 srcOff).toNat + (signExtend12 byteLen).toNat ≤ MEMORY_BYTES)
    (hdst_al : (s.getReg gp + signExtend12 dstOff).toNat % 8 = 0)
    (hdst_rng : (s.getReg gp + signExtend12 dstOff).toNat + 32 ≤ MEMORY_BYTES)
    (hq : hashInput (((((s.setReg a0 (s.getReg gp + signExtend12 srcOff)).setReg a1 (signExtend12 byteLen)).setReg a2 (s.getReg gp + signExtend12 dstOff)).setReg t0 0#64).setPC (base + 16#64)) = q)
    (hrest : ∀ ans : BitVec 256,
      ExecMatches image (fuel - 5)
        (writeHash (((((s.setReg a0 (s.getReg gp + signExtend12 srcOff)).setReg a1 (signExtend12 byteLen)).setReg a2 (s.getReg gp + signExtend12 dstOff)).setReg t0 0#64).setPC (base + 16#64)) ans)
        (cont ans) maxCyc) :
    ExecMatches image fuel s
      (HashSpec.query q >>= fun ans => (fun p => (p.1, q.blocks + p.2)) <$> cont ans)
      (4 + ORACLE_QUERY_RISCV_CYCLES * q.blocks + maxCyc) := by
  unfold ExecMatches
  have hf : fuel = (fuel - 5) + 5 := by omega
  rw [hf, execute_hashScratch (fuel - 5) hcode hpc hsrc_al hlen_pos hsrc_rng hdst_al hdst_rng]
  rw [hq]
  constructor
  · rw [map_bind]
    refine bind_congr fun ans => ?_
    rw [Functor.map_map, ← (hrest ans).1, Functor.map_map]
    congr 1
  · intro H
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map]
    simp only [Execution.charge]
    have := (hrest (evalWithAnswerFn H (HashSpec.query q))).2 H
    omega

/-! ### 5. Reusable Micro-Block Lemmas (`copy16_gp`, `copy_bytes_loop`, `unpack_digits_loop`) -/

/-- Copy 16 bytes (2 aligned 64-bit words) between two `gp`-relative slots using scratch `r`. -/
theorem steps_copy16_gp {image : Image} {base : Word} {r : Reg}
    {srcOff srcOff8 dstOff dstOff8 : BitVec 12}
    (hr : r ≠ zero ∧ r ≠ gp)
    (hcode : CodeAt image base [ld r gp srcOff, sd gp r dstOff, ld r gp srcOff8, sd gp r dstOff8])
    (s : MachineState) (hpc : s.pc = base) (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff).toNat % 8 = 0 ∧
           (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff).toNat + 8 ≤ MEMORY_BYTES)
    (hs1 : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff8).toNat % 8 = 0 ∧
           (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff8).toNat + 8 ≤ MEMORY_BYTES)
    (hd0 : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff).toNat % 8 = 0 ∧
           (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff).toNat + 8 ≤ MEMORY_BYTES)
    (hd1 : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff8).toNat % 8 = 0 ∧
           (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff8).toNat + 8 ≤ MEMORY_BYTES)
    (hdisj : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff ≠
             BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff8)
    (hdne : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff ≠
            BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff8) :
    let aS0 := BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff
    let aS1 := BitVec.ofNat 64 SCRATCH_BASE + signExtend12 srcOff8
    let aD0 := BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff
    let aD1 := BitVec.ofNat 64 SCRATCH_BASE + signExtend12 dstOff8
    ∃ s', Steps image s 4 4 s' ∧
      s'.pc = base + 16#64 ∧
      (∀ rx, rx ≠ r → s'.getReg rx = s.getReg rx) ∧
      s'.getMem aD0 = s.getMem aS0 ∧
      s'.getMem aD1 = s.getMem aS1 ∧
      (∀ wa, wa ≠ aD0 → wa ≠ aD1 → s'.getMem wa = s.getMem wa) := by
  intro aS0 aS1 aD0 aD1
  let v0 := s.getMem aS0
  let v1 := s.getMem aS1
  have st0 : Steps image s 1 1 ((s.setReg r v0).setPC (base + 4#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_ld ..) (by simpa using hpc))
      (by rw [hgp]; unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs0.2, hs0.1⟩)).of_state_eq
      (by rw [hgp, hpc])
  have st1 : Steps image ((s.setReg r v0).setPC (base + 4#64)) 1 1
      (((s.setReg r v0).setMem aD0 v0).setPC (base + 8#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sd ..) rfl)
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr.2, hgp]
          unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hd0.2, hd0.1⟩)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr.2, hgp, getReg_setPC,
            getReg_setReg_eq hr.1, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  have st2 : Steps image (((s.setReg r v0).setMem aD0 v0).setPC (base + 8#64)) 1 1
      ((((s.setReg r v0).setMem aD0 v0).setReg r v1).setPC (base + 12#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_ld ..) rfl)
      (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr.2, hgp]
          unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs1.2, hs1.1⟩)).of_state_eq
      (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ hr.2, hgp,
            getMem_setPC, getMem_setMem_ne (Ne.symm hdisj), getMem_setReg,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s4 := (((((s.setReg r v0).setMem aD0 v0).setReg r v1).setMem aD1 v1).setPC (base + 16#64))
  have st3 : Steps image ((((s.setReg r v0).setMem aD0 v0).setReg r v1).setPC (base + 12#64)) 1 1 s4 :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_sd ..) rfl)
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr.2, getReg_setMem,
            getReg_setReg_ne _ _ _ _ hr.2, hgp]
          unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hd1.2, hd1.1⟩)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr.2, getReg_setMem,
            getReg_setReg_ne _ _ _ _ hr.2, hgp, getReg_setPC, getReg_setReg_eq hr.1,
            pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  refine ⟨s4, Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 st3))) (by omega) (by omega),
    rfl, ?_, ?_, ?_, ?_⟩
  · intro rx hrx
    simp only [s4, getReg_setPC, getReg_setMem]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm hrx), getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm hrx)]
  · simp only [s4, getMem_setPC]
    rw [getMem_setMem_ne hdne, getMem_setReg, getMem_setMem_eq]
  · simp only [s4, getMem_setPC, getMem_setMem_eq, v1]
  · intro wa h0 h1
    simp only [s4, getMem_setPC]
    rw [getMem_setMem_ne h1, getMem_setReg, getMem_setMem_ne h0, getMem_setReg]

/-- Inlined unaligned byte-copy loop (`6` insns) shared by `procXmssClimb` and `procForsClimb`. -/
def copyBytesLoopCode : List (BitVec 32) :=
  [ lbu  a4 t3 0#12,
    sb   t5 a4 0#12,
    addi t3 t3 1#12,
    addi t5 t5 1#12,
    addi t6 t6 0xFFF#12,
    bne  t6 zero 0x1FEC#13 ]

theorem steps_copy_bytes_loop {image : Image} {base : Word}
    (hcode : CodeAt image base copyBytesLoopCode) :
    ∀ (cnt : Nat) (_hpos : 0 < cnt) (s : MachineState),
      s.pc = base →
      s.getReg t6 = BitVec.ofNat 64 cnt →
      (s.getReg t3).toNat + cnt ≤ MEMORY_BYTES →
      (s.getReg t5).toNat + cnt ≤ MEMORY_BYTES →
      ((s.getReg t5).toNat + cnt ≤ (s.getReg t3).toNat ∨
       (s.getReg t3).toNat + cnt ≤ (s.getReg t5).toNat) →
      ∃ s', Steps image s (6 * cnt) (6 * cnt) s' ∧
        s'.pc = base + 24#64 ∧
        s'.getReg t3 = s.getReg t3 + BitVec.ofNat 64 cnt ∧
        s'.getReg t5 = s.getReg t5 + BitVec.ofNat 64 cnt ∧
        s'.getReg t6 = 0#64 ∧
        (∀ r, r ≠ a4 → r ≠ t3 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
        (∀ i < cnt, s'.getByte (s.getReg t5 + BitVec.ofNat 64 i) =
                    s.getByte (s.getReg t3 + BitVec.ofNat 64 i)) ∧
        (∀ addr : Word,
          (addr.toNat < (s.getReg t5).toNat ∨ (s.getReg t5).toNat + cnt ≤ addr.toNat) →
          s'.getByte addr = s.getByte addr) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro cnt
  induction cnt with
  | zero => intro hpos; omega
  | succ m ih =>
      intro _ s hpc hcnt hsrc hdst hdisj
      let src := s.getReg t3
      let dst := s.getReg t5
      let byte := s.getByte src
      have hsrc' : src.toNat + (m + 1) ≤ MEMORY_BYTES := hsrc
      have hdst' : dst.toNat + (m + 1) ≤ MEMORY_BYTES := hdst
      have hdisj' : dst.toNat + (m + 1) ≤ src.toNat ∨ src.toNat + (m + 1) ≤ dst.toNat := hdisj
      have st0 : Steps image s 1 1 ((s.setReg a4 (byte.zeroExtend 64)).setPC (base + 4#64)) :=
        (step_lbu (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_lbu ..) (by simpa using hpc))
          (by rw [signExtend12_zero, BitVec.add_zero]; omega)).of_state_eq
          (by rw [signExtend12_zero, BitVec.add_zero, hpc])
      have st1 : Steps image ((s.setReg a4 (byte.zeroExtend 64)).setPC (base + 4#64)) 1 1
          (((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setPC (base + 8#64)) :=
        (Asm.step_sb (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sb ..) rfl)
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero]; omega)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero,
                getReg_setPC, getReg_setReg_eq (by decide), trunc8_zext64,
                pc_setPC', setByte_setPC, setPC_setPC, add_word_const])
      have st2 : Steps image (((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setPC (base + 8#64)) 1 1
          ((((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setReg t3 (src + 1#64)).setPC (base + 12#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_one,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have st3 : Steps image ((((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setReg t3 (src + 1#64)).setPC (base + 12#64)) 1 1
          (((((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setReg t3 (src + 1#64)).setReg t5 (dst + 1#64)).setPC (base + 16#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setByte,
                getReg_setReg_ne _ _ _ _ (by decide), signExtend12_one,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hpred : s.getReg t6 + (-1#64) = BitVec.ofNat 64 m := by
        rw [hcnt]; exact word_pred_ofNat (by omega)
      let sBase := (((((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setReg t3 (src + 1#64)).setReg t5 (dst + 1#64)).setReg t6 (BitVec.ofNat 64 m))
      have st4 : Steps image (((((s.setReg a4 (byte.zeroExtend 64)).setByte dst byte).setReg t3 (src + 1#64)).setReg t5 (dst + 1#64)).setPC (base + 16#64)) 1 1
          (sBase.setPC (base + 20#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_neg1, hpred,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hsBase_t3 : sBase.getReg t3 = src + 1#64 := by
        simp only [sBase]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_eq (by decide)]
      have hsBase_t5 : sBase.getReg t5 = dst + 1#64 := by
        simp only [sBase]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hsBase_t6 : sBase.getReg t6 = BitVec.ofNat 64 m := by
        simp only [sBase]; rw [getReg_setReg_eq (by decide)]
      have hsBase_other : ∀ r, r ≠ a4 → r ≠ t3 → r ≠ t5 → r ≠ t6 → sBase.getReg r = s.getReg r := by
        intro r ha4 ht3 ht5 ht6
        simp only [sBase]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6), getReg_setReg_ne _ _ _ _ (Ne.symm ht5),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht3), getReg_setByte, getReg_setReg_ne _ _ _ _ (Ne.symm ha4)]
      have hsBase_byte_eq : sBase.getByte dst = byte := by simp [sBase]
      have hsBase_byte_ne : ∀ addr, addr ≠ dst → sBase.getByte addr = s.getByte addr := by
        intro addr hne; simp only [sBase, getByte_setReg]; rw [getByte_setByte_ne _ hne, getByte_setReg]
      have hf5 : fetch image (sBase.setPC (base + 20#64)) = some (.base (.BNE t6 zero 0x1FEC#13)) :=
        codeAt_fetch_at hcode (i := 5) (by rfl) (decode_bne _ _ _ (by decide)) rfl
      cases m with
      | zero =>
          have st5 : Steps image (sBase.setPC (base + 20#64)) 1 1 (sBase.setPC (base + 24#64)) :=
            (step_bne_not_taken hf5 (by rw [getReg_setPC, hsBase_t6, getReg_zero])).of_state_eq
              (by rw [pc_setPC', setPC_setPC, add_word_const])
          refine ⟨sBase.setPC (base + 24#64),
            Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 st5))))) (by omega) (by omega),
            rfl, hsBase_t3, hsBase_t5, hsBase_t6, hsBase_other, ?_, ?_⟩
          · intro i hi; have hi0 : i = 0 := by omega
            subst hi0; simp only [BitVec.add_zero, getByte_setPC]; exact hsBase_byte_eq
          · intro addr hout; simp only [getByte_setPC]
            change addr.toNat < dst.toNat ∨ dst.toNat + 1 ≤ addr.toNat at hout
            exact hsBase_byte_ne addr (by intro heq; subst heq; omega)
      | succ m' =>
          have hne0 : (sBase.setPC (base + 20#64)).getReg t6 ≠ (sBase.setPC (base + 20#64)).getReg zero := by
            rw [getReg_setPC, hsBase_t6, getReg_zero]
            intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht
            rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
          have st5 : Steps image (sBase.setPC (base + 20#64)) 1 1 (sBase.setPC base) :=
            (step_bne_taken hf5 hne0).of_state_eq
              (by rw [pc_setPC', setPC_setPC, signExtend13_neg20, add_word_sub base 20 20 (by omega),
                    Nat.sub_self, BitVec.add_zero])
          have hbody : Steps image s 6 6 (sBase.setPC base) :=
            Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 st5)))))
              (by omega) (by omega)
          have ht3_toNat : ((sBase.setPC base).getReg t3).toNat = src.toNat + 1 := by
            rw [getReg_setPC, hsBase_t3, BitVec.toNat_add]
            have h1 : (1#64 : Word).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have ht5_toNat : ((sBase.setPC base).getReg t5).toNat = dst.toNat + 1 := by
            rw [getReg_setPC, hsBase_t5, BitVec.toNat_add]
            have h1 : (1#64 : Word).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨s', htail, hpc', ht3', ht5', ht6', hreg', hbytes', hframe'⟩ :=
            ih (by omega) (sBase.setPC base) rfl hsBase_t6 (by omega) (by omega) (by omega)
          refine ⟨s', Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega), hpc', ?_, ?_, ht6', ?_, ?_, ?_⟩
          · rw [ht3', getReg_setPC, hsBase_t3, add_word_const]; exact congrArg (src + ·) (congrArg (BitVec.ofNat 64) (by omega))
          · rw [ht5', getReg_setPC, hsBase_t5, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
          · intro r ha4 ht3 ht5 ht6; rw [hreg' r ha4 ht3 ht5 ht6, getReg_setPC, hsBase_other r ha4 ht3 ht5 ht6]
          · intro i hi
            cases i with
            | zero =>
                simp only [BitVec.add_zero]
                rw [hframe' dst (Or.inl (by omega)), getByte_setPC, hsBase_byte_eq]
            | succ j =>
                have hstep_d : dst + BitVec.ofNat 64 (j + 1) = (sBase.setPC base).getReg t5 + BitVec.ofNat 64 j := by
                  rw [getReg_setPC, hsBase_t5, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
                have hstep_s : src + BitVec.ofNat 64 (j + 1) = (sBase.setPC base).getReg t3 + BitVec.ofNat 64 j := by
                  rw [getReg_setPC, hsBase_t3, add_word_const]; exact congrArg (src + ·) (congrArg (BitVec.ofNat 64) (by omega))
                rw [hstep_d, hstep_s, hbytes' j (by omega), getByte_setPC]
                apply hsBase_byte_ne
                intro heq
                have ht := congrArg BitVec.toNat heq
                have hj1 : (j + 1) % 2 ^ 64 = j + 1 := Nat.mod_eq_of_lt (by omega)
                rw [← hstep_s, BitVec.toNat_add, BitVec.toNat_ofNat, hj1, Nat.mod_eq_of_lt (by omega)] at ht
                omega
          · intro addr hout
            change addr.toNat < dst.toNat ∨ dst.toNat + (m' + 1 + 1) ≤ addr.toNat at hout
            rw [hframe' addr (by omega), getByte_setPC]
            exact hsBase_byte_ne addr (by intro heq; subst heq; omega)

/-- 7-instruction 6-bit digit unpack loop shared twice in `procWotsDigestUnpack`. -/
def unpackDigitsLoopCode (wreg : Reg) : List (BitVec 32) :=
  [ andi t5 wreg 63#12,
    sb   t3 t5 0#12,
    add  t2 t2 t5,
    srli wreg wreg 6#6,
    addi t3 t3 1#12,
    addi t4 t4 0xFFF#12,
    bne  t4 zero 0x1FE8#13 ]

/-- Sum of `cnt` consecutive 6-bit slices extracted from word `w`. -/
def sum6Slices (w : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => sum6Slices w k + (w.extractLsb' (6 * k) 6).toNat

private theorem sum6Slices_shift (w : Word) (k : Nat) (hk : 6 * (k + 1) ≤ 64) :
    sum6Slices w (k + 1) = (w.extractLsb' 0 6).toNat + sum6Slices (w >>> 6) k := by
  induction k with
  | zero => simp [sum6Slices]
  | succ m ih =>
      rw [sum6Slices, ih (by omega), sum6Slices]
      have hslice : (w >>> 6).extractLsb' (6 * m) 6 = w.extractLsb' (6 * (m + 1)) 6 := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
        exact getLsbD_eq_of_idx w (by omega)
      rw [hslice]; omega

private theorem and_63_eq_extract6 (w : Word) :
    w &&& 63#64 = (w.extractLsb' 0 6).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · have h63 : (63#64 : Word).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, h63]
  · have h63 : (63#64 : Word).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      have hpow : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)
      exact nat_testBit_of_lt (by omega)
    simp [h6, h63]

private theorem trunc8_zext64_6 (x : BitVec 6) :
    (x.zeroExtend 64).truncate 8 = x.zeroExtend 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

theorem steps_unpack_digits_loop {image : Image} {base : Word} {wreg : Reg}
    (hwreg : wreg ≠ zero ∧ wreg ≠ t2 ∧ wreg ≠ t3 ∧ wreg ≠ t4 ∧ wreg ≠ t5)
    (hcode : CodeAt image base (unpackDigitsLoopCode wreg)) :
    ∀ (cnt : Nat) (_hpos : 0 < cnt) (_hlim : 6 * cnt ≤ 64) (s : MachineState) (acc : Nat),
      s.pc = base →
      s.getReg t4 = BitVec.ofNat 64 cnt →
      s.getReg t2 = BitVec.ofNat 64 acc →
      acc + 63 * cnt < 2 ^ 64 →
      (s.getReg t3).toNat + cnt ≤ MEMORY_BYTES →
      ∃ s', Steps image s (7 * cnt) (7 * cnt) s' ∧
        s'.pc = base + 28#64 ∧
        s'.getReg t3 = s.getReg t3 + BitVec.ofNat 64 cnt ∧
        s'.getReg t4 = 0#64 ∧
        s'.getReg t2 = BitVec.ofNat 64 (acc + sum6Slices (s.getReg wreg) cnt) ∧
        (∀ r, r ≠ wreg → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
        (∀ i < cnt, s'.getByte (s.getReg t3 + BitVec.ofNat 64 i) =
                    ((s.getReg wreg).extractLsb' (6 * i) 6).zeroExtend 8) ∧
        (∀ addr : Word,
          (addr.toNat < (s.getReg t3).toNat ∨ (s.getReg t3).toNat + cnt ≤ addr.toNat) →
          s'.getByte addr = s.getByte addr) := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro cnt
  induction cnt with
  | zero => intro hpos; omega
  | succ m ih =>
      intro _ hlim s acc hpc hcnt hacc hacc_lt hdst
      let w := s.getReg wreg
      let dst := s.getReg t3
      let d0 : BitVec 6 := w.extractLsb' 0 6
      have hdst' : dst.toNat + (m + 1) ≤ MEMORY_BYTES := hdst
      have hse63 : signExtend12 63#12 = 63#64 := signExtend12_val (by omega)
      have st0 : Steps image s 1 1 ((s.setReg t5 (d0.zeroExtend 64)).setPC (base + 4#64)) :=
        (step_andi (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_andi ..) (by simpa using hpc))).of_state_eq
          (by rw [hse63, and_63_eq_extract6, hpc])
      have st1 : Steps image ((s.setReg t5 (d0.zeroExtend 64)).setPC (base + 4#64)) 1 1
          (((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setPC (base + 8#64)) :=
        (Asm.step_sb (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sb ..) rfl)
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero]; omega)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_zero, BitVec.add_zero,
                getReg_setPC, getReg_setReg_eq (by decide), trunc8_zext64_6,
                pc_setPC', setByte_setPC, setPC_setPC, add_word_const])
      have hsum1 : s.getReg t2 + d0.zeroExtend 64 = BitVec.ofNat 64 (acc + d0.toNat) := by
        rw [hacc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
        have hd0_lt : d0.toNat < 64 := d0.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have st2 : Steps image (((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setPC (base + 8#64)) 1 1
          ((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setPC (base + 12#64)) :=
        (step_add (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_add ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setPC, getReg_setByte, getReg_setReg_eq (by decide), hsum1,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hsh6 : (6#6 : BitVec 6).toNat = 6 := rfl
      have st3 : Steps image ((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setPC (base + 12#64)) 1 1
          (((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setReg wreg (w >>> 6)).setPC (base + 16#64)) :=
        (step_srli (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_srli ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hwreg.2.1), getReg_setByte,
                getReg_setReg_ne _ _ _ _ (Ne.symm hwreg.2.2.2.2), hsh6,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have st4 : Steps image (((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setReg wreg (w >>> 6)).setPC (base + 16#64)) 1 1
          ((((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setReg wreg (w >>> 6)).setReg t3 (dst + 1#64)).setPC (base + 20#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hwreg.2.2.1, getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_one,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hpred : s.getReg t4 + (-1#64) = BitVec.ofNat 64 m := by
        rw [hcnt]; exact word_pred_ofNat (by omega)
      let sBase := ((((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setReg wreg (w >>> 6)).setReg t3 (dst + 1#64)).setReg t4 (BitVec.ofNat 64 m))
      have st5 : Steps image ((((((s.setReg t5 (d0.zeroExtend 64)).setByte dst (d0.zeroExtend 8)).setReg t2 (BitVec.ofNat 64 (acc + d0.toNat))).setReg wreg (w >>> 6)).setReg t3 (dst + 1#64)).setPC (base + 20#64)) 1 1
          (sBase.setPC (base + 24#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ hwreg.2.2.2.1,
                getReg_setReg_ne _ _ _ _ (by decide), getReg_setByte, getReg_setReg_ne _ _ _ _ (by decide),
                signExtend12_neg1, hpred, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hsBase_t2 : sBase.getReg t2 = BitVec.ofNat 64 (acc + d0.toNat) := by
        simp only [sBase]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ hwreg.2.1, getReg_setReg_eq (by decide)]
      have hsBase_wreg : sBase.getReg wreg = w >>> 6 := by
        simp only [sBase]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hwreg.2.2.2.1), getReg_setReg_ne _ _ _ _ (Ne.symm hwreg.2.2.1),
          getReg_setReg_eq hwreg.1]
      have hsBase_t3 : sBase.getReg t3 = dst + 1#64 := by
        simp only [sBase]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hsBase_t4 : sBase.getReg t4 = BitVec.ofNat 64 m := by
        simp only [sBase]; rw [getReg_setReg_eq (by decide)]
      have hsBase_other : ∀ r, r ≠ wreg → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → sBase.getReg r = s.getReg r := by
        intro r hwr ht2 ht3 ht4 ht5
        simp only [sBase]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht4), getReg_setReg_ne _ _ _ _ (Ne.symm ht3),
          getReg_setReg_ne _ _ _ _ (Ne.symm hwr), getReg_setReg_ne _ _ _ _ (Ne.symm ht2),
          getReg_setByte, getReg_setReg_ne _ _ _ _ (Ne.symm ht5)]
      have hsBase_byte_eq : sBase.getByte dst = d0.zeroExtend 8 := by simp [sBase]
      have hsBase_byte_ne : ∀ addr, addr ≠ dst → sBase.getByte addr = s.getByte addr := by
        intro addr hne; simp only [sBase, getByte_setReg]; rw [getByte_setByte_ne _ hne, getByte_setReg]
      have hf6 : fetch image (sBase.setPC (base + 24#64)) = some (.base (.BNE t4 zero 0x1FE8#13)) :=
        codeAt_fetch_at hcode (i := 6) (by rfl) (decode_bne _ _ _ (by decide)) rfl
      cases m with
      | zero =>
          have st6 : Steps image (sBase.setPC (base + 24#64)) 1 1 (sBase.setPC (base + 28#64)) :=
            (step_bne_not_taken hf6 (by rw [getReg_setPC, hsBase_t4, getReg_zero])).of_state_eq
              (by rw [pc_setPC', setPC_setPC, add_word_const])
          refine ⟨sBase.setPC (base + 28#64),
            Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6))))))
              (by omega) (by omega),
            rfl, hsBase_t3, hsBase_t4, ?_, hsBase_other, ?_, ?_⟩
          · simp only [getReg_setPC, hsBase_t2, sum6Slices, Nat.zero_add, Nat.mul_zero, d0, w]
          · intro i hi; have hi0 : i = 0 := by omega
            subst hi0; simp only [BitVec.add_zero, Nat.mul_zero, getByte_setPC]; exact hsBase_byte_eq
          · intro addr hout; simp only [getByte_setPC]
            change addr.toNat < dst.toNat ∨ dst.toNat + 1 ≤ addr.toNat at hout
            exact hsBase_byte_ne addr (by intro heq; subst heq; omega)
      | succ m' =>
          have hne0 : (sBase.setPC (base + 24#64)).getReg t4 ≠ (sBase.setPC (base + 24#64)).getReg zero := by
            rw [getReg_setPC, hsBase_t4, getReg_zero]
            intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht
            rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
          have st6 : Steps image (sBase.setPC (base + 24#64)) 1 1 (sBase.setPC base) :=
            (step_bne_taken hf6 hne0).of_state_eq
              (by rw [pc_setPC', setPC_setPC, signExtend13_neg24, add_word_sub base 24 24 (by omega),
                    Nat.sub_self, BitVec.add_zero])
          have hbody : Steps image s 7 7 (sBase.setPC base) :=
            Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6))))))
              (by omega) (by omega)
          have ht3_toNat : ((sBase.setPC base).getReg t3).toNat = dst.toNat + 1 := by
            rw [getReg_setPC, hsBase_t3, BitVec.toNat_add]
            have h1 : (1#64 : Word).toNat = 1 := rfl
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have hd0_lt : d0.toNat ≤ 63 := by have := d0.isLt; omega
          obtain ⟨s', htail, hpc', ht3', ht4', ht2', hreg', hbytes', hframe'⟩ :=
            ih (by omega) (by omega) (sBase.setPC base) (acc + d0.toNat) rfl hsBase_t4 hsBase_t2
              (by omega) (by omega)
          refine ⟨s', Steps.of_eq (Steps.trans hbody htail) (by omega) (by omega), hpc', ?_, ht4', ?_, ?_, ?_, ?_⟩
          · rw [ht3', getReg_setPC, hsBase_t3, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
          · rw [ht2', getReg_setPC, hsBase_wreg, sum6Slices_shift w (m' + 1) hlim]
            exact congrArg (BitVec.ofNat 64) (by dsimp [d0]; omega)
          · intro r hwr ht2 ht3 ht4 ht5
            rw [hreg' r hwr ht2 ht3 ht4 ht5, getReg_setPC, hsBase_other r hwr ht2 ht3 ht4 ht5]
          · intro i hi
            cases i with
            | zero =>
                simp only [BitVec.add_zero, Nat.mul_zero]
                rw [hframe' dst (Or.inl (by omega)), getByte_setPC, hsBase_byte_eq]
            | succ j =>
                have hstep_d : dst + BitVec.ofNat 64 (j + 1) = (sBase.setPC base).getReg t3 + BitVec.ofNat 64 j := by
                  rw [getReg_setPC, hsBase_t3, add_word_const]; exact congrArg (dst + ·) (congrArg (BitVec.ofNat 64) (by omega))
                rw [hstep_d, hbytes' j (by omega), getReg_setPC, hsBase_wreg]
                apply congrArg (BitVec.zeroExtend 8)
                apply BitVec.eq_of_getLsbD_eq; intro b hb
                simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
                exact getLsbD_eq_of_idx w (by omega)
          · intro addr hout
            change addr.toNat < dst.toNat ∨ dst.toNat + (m' + 1 + 1) ≤ addr.toNat at hout
            rw [hframe' addr (by omega), getByte_setPC]
            exact hsBase_byte_ne addr (by intro heq; subst heq; omega)

/-! ### 6. Verified Spec of `procWotsDigestUnpack` -/

private theorem wotsB0Zero_iff_or_zero (d : BitVec 256) :
    wotsB0Zero d = true ↔
      ((d.extractLsb' 0 64) >>> 60 ||| (d.extractLsb' 64 64) >>> 60) = 0#64 := by
  have hlo : (d.extractLsb' 0 64) >>> 60 = (wotsB0Lo d).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', wotsB0Lo,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h4 : i < 4
    · simp [h4, show 60 + i < 64 by omega]
    · simp [h4, show ¬ 60 + i < 64 by omega]
  have hhi : (d.extractLsb' 64 64) >>> 60 = (wotsB0Hi d).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', wotsB0Hi,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h4 : i < 4
    · simp only [h4, decide_true, Bool.true_and, show 60 + i < 64 by omega]
      exact getLsbD_eq_of_idx d (by omega)
    · simp [h4, show ¬ 60 + i < 64 by omega]
  rw [hlo, hhi]
  simp only [wotsB0Zero, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; decide
  · intro hor
    constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun x : Word => x.getLsbD i) hor
      simp only [BitVec.getLsbD_or, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        show i < 64 by omega, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      cases h1 : (wotsB0Lo d).getLsbD i <;> cases h2 : (wotsB0Hi d).getLsbD i <;> simp_all)

private theorem wotsDigitSum_eq_sum6Slices (d : BitVec 256) :
    wotsDigitSum d = sum6Slices (d.extractLsb' 0 64) 10 + sum6Slices (d.extractLsb' 64 64) 10 := by
  have hdig : ∀ i : Fin 20, wotsDigit d i =
      if i.val < 10 then (d.extractLsb' 0 64).extractLsb' (6 * i.val) 6
      else (d.extractLsb' 64 64).extractLsb' (6 * (i.val - 10)) 6 := by
    intro i; unfold wotsDigit
    split_ifs with h10
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [hb, show 6 * i.val + b < 64 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        show 6 * (i.val - 10) + b < 64 by omega]
      exact getLsbD_eq_of_idx d (by omega)
  unfold wotsDigitSum
  unfold List.finRange
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, hdig,
    Fin.val_zero, Fin.val_succ, sum6Slices, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ite_true, ite_false]
  omega

theorem procWotsDigestUnpack_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procWotsDigestUnpack)
    (s : MachineState) (d : BitVec 256)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hd : Words32At s (BitVec.ofNat 64 ADDR_HASH_OUT) d)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ k s', k ≤ 154 ∧ Steps image s k k s' ∧
      s'.pc = s.getReg ra ∧
      s'.getReg a0 = (if wotsDigestGood d then 1#64 else 0#64) ∧
      (∀ r, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 →
        s'.getReg r = s.getReg r) ∧
      (wotsDigestGood d = true →
        ∀ i : Fin 20, s'.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)) =
          (wotsDigit d i).zeroExtend 8) ∧
      (∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat < ADDR_WOTS_DIGITS ∨ ADDR_WOTS_DIGITS + 24 ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) := by
  let w0 := d.extractLsb' 0 64
  let w1 := d.extractLsb' 64 64
  have haddr0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
  have haddr1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
  have haddrDig : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x400#12 = BitVec.ofNat 64 ADDR_WOTS_DIGITS := by decide
  have hsh60 : (60#6 : BitVec 6).toNat = 60 := rfl
  have st0 : Steps image s 1 1 ((s.setReg t0 w0).setPC (base + 4#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_ld ..) (by simpa using hpc))
      (by rw [hgp, haddr0]; decide)).of_state_eq
      (by rw [hgp, haddr0, hd.1, hpc])
  have st1 : Steps image ((s.setReg t0 w0).setPC (base + 4#64)) 1 1
      (((s.setReg t0 w0).setReg t1 w1).setPC (base + 8#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_ld ..) rfl)
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr1]; decide)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr1,
            getMem_setPC, getMem_setReg, hd.2.1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have st2 : Steps image (((s.setReg t0 w0).setReg t1 w1).setPC (base + 8#64)) 1 1
      ((((s.setReg t0 w0).setReg t1 w1).setReg t2 (w0 >>> 60)).setPC (base + 12#64)) :=
    (step_srli (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_srli ..) rfl)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hsh60,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have st3 : Steps image ((((s.setReg t0 w0).setReg t1 w1).setReg t2 (w0 >>> 60)).setPC (base + 12#64)) 1 1
      (((((s.setReg t0 w0).setReg t1 w1).setReg t2 (w0 >>> 60)).setReg t3 (w1 >>> 60)).setPC (base + 16#64)) :=
    (step_srli (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_srli ..) rfl)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hsh60,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s5Base := (((((s.setReg t0 w0).setReg t1 w1).setReg t2 (w0 >>> 60)).setReg t3 (w1 >>> 60)).setReg t2 (w0 >>> 60 ||| w1 >>> 60))
  have st4 : Steps image (((((s.setReg t0 w0).setReg t1 w1).setReg t2 (w0 >>> 60)).setReg t3 (w1 >>> 60)).setPC (base + 16#64)) 1 1
      (s5Base.setPC (base + 20#64)) :=
    (step_or (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_or ..) rfl)).of_state_eq
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide),
            getReg_setPC, getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hpre5 : Steps image s 5 5 (s5Base.setPC (base + 20#64)) :=
    Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 st4)))) (by omega) (by omega)
  have hf5 : fetch image (s5Base.setPC (base + 20#64)) = some (.base (.BNE t2 zero 92#13)) :=
    codeAt_fetch_at hcode (i := 5) (by rfl) (decode_bne _ _ _ (by decide)) rfl
  have hs5_t2 : (s5Base.setPC (base + 20#64)).getReg t2 = (w0 >>> 60 ||| w1 >>> 60) := by
    simp only [s5Base, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have hs5_other : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → s5Base.getReg r = s.getReg r := by
    intro r h0 h1 h2 h3; simp only [s5Base]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm h2), getReg_setReg_ne _ _ _ _ (Ne.symm h3),
      getReg_setReg_ne _ _ _ _ (Ne.symm h2), getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      getReg_setReg_ne _ _ _ _ (Ne.symm h0)]
  have hs5_mem : ∀ wa, s5Base.getMem wa = s.getMem wa := fun wa => by simp [s5Base]
  -- Helper for tail at insn 28..29 (fail: return 0)
  have hfailTail : ∀ (u : MachineState), u.pc = base + 112#64 → (u.getReg ra).toNat % 2 = 0 →
      ∃ u', Steps image u 2 2 u' ∧ u'.pc = u.getReg ra ∧ u'.getReg a0 = 0#64 ∧
        (∀ r, r ≠ a0 → u'.getReg r = u.getReg r) ∧ (∀ wa, u'.getMem wa = u.getMem wa) := by
    intro u hupc hura
    have h28 : Steps image u 1 1 ((u.setReg a0 0#64).setPC (base + 116#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 28) (by rfl) (decode_addi ..) (by simpa using hupc))).of_state_eq
        (by rw [getReg_zero, signExtend12_zero, BitVec.zero_add, hupc, add_word_const])
    have h29 : Steps image ((u.setReg a0 0#64).setPC (base + 116#64)) 1 1 ((u.setReg a0 0#64).setPC (u.getReg ra)) :=
      (step_jalr (codeAt_fetch_at hcode (i := 29) (by rfl) (decode_jalr ..) rfl)).of_state_eq
        (by rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
              mask_even_word _ hura, setPC_setPC])
    exact ⟨(u.setReg a0 0#64).setPC (u.getReg ra), Steps.of_eq (Steps.trans h28 h29) (by omega) (by omega),
      rfl, by rw [getReg_setPC, getReg_setReg_eq (by decide)],
      fun r hr => by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr)], fun wa => by simp⟩
  by_cases hb0 : wotsB0Zero d = true
  · have hor0 : (w0 >>> 60 ||| w1 >>> 60) = 0#64 := (wotsB0Zero_iff_or_zero d).mp hb0
    have st5 : Steps image (s5Base.setPC (base + 20#64)) 1 1 (s5Base.setPC (base + 24#64)) :=
      (step_bne_not_taken hf5 (by rw [hs5_t2, hor0, getReg_zero])).of_state_eq
        (by rw [pc_setPC', setPC_setPC, add_word_const])
    have hse10 : signExtend12 10#12 = 10#64 := signExtend12_val (by omega)
    have st6 : Steps image (s5Base.setPC (base + 24#64)) 1 1 ((s5Base.setReg t2 0#64).setPC (base + 28#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_addi ..) rfl)).of_state_eq
        (by rw [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have st7 : Steps image ((s5Base.setReg t2 0#64).setPC (base + 28#64)) 1 1
        (((s5Base.setReg t2 0#64).setReg t3 (BitVec.ofNat 64 ADDR_WOTS_DIGITS)).setPC (base + 32#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_addi ..) rfl)).of_state_eq
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
              hs5_other gp (by decide) (by decide) (by decide) (by decide), hgp, haddrDig,
              pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    let s9 := ((((s5Base.setReg t2 0#64).setReg t3 (BitVec.ofNat 64 ADDR_WOTS_DIGITS)).setReg t4 10#64).setPC (base + 36#64))
    have st8 : Steps image (((s5Base.setReg t2 0#64).setReg t3 (BitVec.ofNat 64 ADDR_WOTS_DIGITS)).setPC (base + 32#64)) 1 1 s9 :=
      (step_addi (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_addi ..) rfl)).of_state_eq
        (by rw [getReg_zero, hse10, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have hpre9 : Steps image s 9 9 s9 :=
      Steps.of_eq (Steps.trans hpre5 (Steps.trans st5 (Steps.trans st6 (Steps.trans st7 st8)))) (by omega) (by omega)
    -- Loop 1 (insns 9..15, wreg = t0, cnt = 10)
    have hcodeL1 : CodeAt image (base + 36#64) (unpackDigitsLoopCode t0) := by
      have h := codeAt_slice (pre := procWotsDigestUnpack.take 9) (mid := unpackDigitsLoopCode t0)
        (post := procWotsDigestUnpack.drop 16) (by simpa [procWotsDigestUnpack, unpackDigitsLoopCode] using hcode)
      simpa [procWotsDigestUnpack] using h
    have hs9_t0 : s9.getReg t0 = w0 := by
      simp only [s9, s5Base, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs9_t1 : s9.getReg t1 = w1 := by
      simp only [s9, s5Base, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]
    have hs9_t2 : s9.getReg t2 = BitVec.ofNat 64 0 := by
      simp only [s9, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs9_t3 : s9.getReg t3 = BitVec.ofNat 64 ADDR_WOTS_DIGITS := by
      simp only [s9, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
    have hs9_t4 : s9.getReg t4 = BitVec.ofNat 64 10 := by
      simp only [s9, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    obtain ⟨s16, hL1, hpc16, ht3_16, _, ht2_16, hreg16, hbytes16, hframe16⟩ :=
      steps_unpack_digits_loop (wreg := t0) (by decide) hcodeL1 10 (by omega) (by omega) s9 0
        rfl hs9_t4 hs9_t2 (by decide) (by rw [hs9_t3]; decide)
    -- Insn 16: addi t4 zero 10
    have hpc16' : s16.pc = base + 64#64 := by rw [hpc16, add_word_const]
    have st16 : Steps image s16 1 1 ((s16.setReg t4 10#64).setPC (base + 68#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_addi ..) (by simpa using hpc16'))).of_state_eq
        (by rw [getReg_zero, hse10, BitVec.zero_add, hpc16', add_word_const])
    let s17 := (s16.setReg t4 10#64).setPC (base + 68#64)
    have hcodeL2 : CodeAt image (base + 68#64) (unpackDigitsLoopCode t1) := by
      have h := codeAt_slice (pre := procWotsDigestUnpack.take 17) (mid := unpackDigitsLoopCode t1)
        (post := procWotsDigestUnpack.drop 24) (by simpa [procWotsDigestUnpack, unpackDigitsLoopCode] using hcode)
      simpa [procWotsDigestUnpack] using h
    have hs17_t1 : s17.getReg t1 = w1 := by
      simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide),
        hreg16 t1 (by decide) (by decide) (by decide) (by decide) (by decide), hs9_t1]
    have hs17_t2 : s17.getReg t2 = BitVec.ofNat 64 (sum6Slices w0 10) := by
      simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), ht2_16, hs9_t0, Nat.zero_add]
    have hs17_t3 : s17.getReg t3 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + 10) := by
      simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), ht3_16, hs9_t3]
      apply BitVec.eq_of_toNat_eq; simp [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS]
    have hs17_t4 : s17.getReg t4 = BitVec.ofNat 64 10 := by
      simp only [s17, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    have hsum0_le : sum6Slices w0 10 ≤ 630 := by
      have hle : ∀ k, sum6Slices w0 k ≤ 63 * k := by
        intro k; induction k with
        | zero => simp [sum6Slices]
        | succ k ihk => simp only [sum6Slices]; have := (w0.extractLsb' (6 * k) 6).isLt; omega
      exact hle 10
    have hsum1_le : sum6Slices w1 10 ≤ 630 := by
      have hle : ∀ k, sum6Slices w1 k ≤ 63 * k := by
        intro k; induction k with
        | zero => simp [sum6Slices]
        | succ k ihk => simp only [sum6Slices]; have := (w1.extractLsb' (6 * k) 6).isLt; omega
      exact hle 10
    obtain ⟨s24, hL2, hpc24, _, _, ht2_24, hreg24, hbytes24, hframe24⟩ :=
      steps_unpack_digits_loop (wreg := t1) (by decide) hcodeL2 10 (by omega) (by omega) s17
        (sum6Slices w0 10) rfl hs17_t4 hs17_t2 (by omega) (by rw [hs17_t3]; decide)
    have hpc24' : s24.pc = base + 96#64 := by rw [hpc24, add_word_const]
    have hse660 : signExtend12 660#12 = 660#64 := signExtend12_val (by omega)
    have st24 : Steps image s24 1 1 ((s24.setReg t5 660#64).setPC (base + 100#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 24) (by rfl) (decode_addi ..) (by simpa using hpc24'))).of_state_eq
        (by rw [getReg_zero, hse660, BitVec.zero_add, hpc24', add_word_const])
    have hpre25 : Steps image s 151 151 ((s24.setReg t5 660#64).setPC (base + 100#64)) :=
      Steps.of_eq (Steps.trans hpre9 (Steps.trans hL1 (Steps.trans st16 (Steps.trans hL2 st24)))) (by omega) (by omega)
    have hs24_other : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s24.getReg r = s.getReg r := by
      intro r h0 h1 h2 h3 h4 h5
      rw [hreg24 r h1 h2 h3 h4 h5]; simp only [s17, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm h4), hreg16 r h0 h2 h3 h4 h5]
      simp only [s9, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm h4), getReg_setReg_ne _ _ _ _ (Ne.symm h3),
        getReg_setReg_ne _ _ _ _ (Ne.symm h2), hs5_other r h0 h1 h2 h3]
    have hs24_mem_frame : ∀ wa : Word, wa.toNat % 8 = 0 →
        (wa.toNat < ADDR_WOTS_DIGITS ∨ ADDR_WOTS_DIGITS + 24 ≤ wa.toNat) → s24.getMem wa = s.getMem wa := by
      intro wa hwa_al hout
      have hbyte_eq : ∀ b < 8, s24.getByte (alignToDword wa + BitVec.ofNat 64 b) =
          s.getByte (alignToDword wa + BitVec.ofNat 64 b) := by
        intro b hb
        have hwa_eq : alignToDword wa = wa := by
          apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
        have hpos_b : (alignToDword wa + BitVec.ofNat 64 b).toNat = wa.toNat + b := by
          rw [hwa_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have : wa.toNat < 2 ^ 64 := wa.isLt
          rw [Nat.mod_eq_of_lt (by omega)]
        have hout2 : (alignToDword wa + BitVec.ofNat 64 b).toNat < (s17.getReg t3).toNat ∨
            (s17.getReg t3).toNat + 10 ≤ (alignToDword wa + BitVec.ofNat 64 b).toNat := by
          rw [hpos_b, hs17_t3]; simp only [BitVec.toNat_ofNat, ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS] at hout ⊢
          omega
        have hout1 : (alignToDword wa + BitVec.ofNat 64 b).toNat < (s9.getReg t3).toNat ∨
            (s9.getReg t3).toNat + 10 ≤ (alignToDword wa + BitVec.ofNat 64 b).toNat := by
          rw [hpos_b, hs9_t3]; simp only [BitVec.toNat_ofNat, ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS] at hout ⊢
          omega
        rw [hframe24 _ hout2]; simp only [s17, getByte_setPC, getByte_setReg]
        rw [hframe16 _ hout1]; simp only [s9, s5Base, getByte_setPC, getByte_setReg]
      apply BitVec.eq_of_getLsbD_eq; intro bit hbit
      have hb8 : bit / 8 < 8 := by omega
      have hmod8 : bit % 8 < 8 := Nat.mod_lt bit (by omega)
      have hwa_eq : alignToDword wa = wa := by
        apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
      have hgb := hbyte_eq (bit / 8) hb8
      rw [hwa_eq] at hgb
      have hget : ∀ (st : MachineState), st.getByte (wa + BitVec.ofNat 64 (bit / 8)) =
          extractByte (st.getMem wa) (bit / 8) := by
        intro st; unfold MachineState.getByte
        obtain ⟨ha1, ha2⟩ := aligned_add wa (BitVec.ofNat 64 (bit / 8)) hwa_al
        rw [ha1, ha2, byteOffset_eq]
        have hto : (BitVec.ofNat 64 (bit / 8)).toNat = bit / 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hal0 : alignToDword (BitVec.ofNat 64 (bit / 8)) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          have h0 : (0#64 : Word).toNat = 0 := rfl
          rw [alignToDword_toNat, hto, h0]; omega
        rw [hal0, BitVec.add_zero, hto, Nat.mod_eq_of_lt hb8]
      rw [hget s24, hget s] at hgb
      have hbit_eq := congrArg (fun bv : BitVec 8 => bv.getLsbD (bit % 8)) hgb
      simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hmod8,
        decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight] at hbit_eq
      have hidx : (bit / 8) * 8 + bit % 8 = bit := by omega
      rwa [hidx] at hbit_eq
    -- Branch at insn 25: bne t2 t5 12#13
    have hf25 : fetch image ((s24.setReg t5 660#64).setPC (base + 100#64)) = some (.base (.BNE t2 t5 12#13)) :=
      codeAt_fetch_at hcode (i := 25) (by rfl) (decode_bne _ _ _ (by decide)) rfl
    have hsum_val : ((s24.setReg t5 660#64).setPC (base + 100#64)).getReg t2 = BitVec.ofNat 64 (wotsDigitSum d) := by
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ht2_24, hs17_t1, wotsDigitSum_eq_sum6Slices]
    have ht5_val : ((s24.setReg t5 660#64).setPC (base + 100#64)).getReg t5 = 660#64 := by
      rw [getReg_setPC, getReg_setReg_eq (by decide)]
    have hsum_iff : BitVec.ofNat 64 (wotsDigitSum d) = 660#64 ↔ wotsDigitSum d = WOTS_TARGET_SUM := by
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at ht
        have hlt : wotsDigitSum d < 2 ^ 64 := by
          rw [wotsDigitSum_eq_sum6Slices]
          have h0 : sum6Slices (d.extractLsb' 0 64) 10 ≤ 630 := hsum0_le
          have h1 : sum6Slices (d.extractLsb' 64 64) 10 ≤ 630 := hsum1_le
          omega
        rw [Nat.mod_eq_of_lt hlt] at ht; exact ht
      · intro h; rw [h]; rfl
    by_cases hsum : wotsDigitSum d = WOTS_TARGET_SUM
    · have hgood : wotsDigestGood d = true := by
        simp [wotsDigestGood, hb0, hsum]
      have st25 : Steps image ((s24.setReg t5 660#64).setPC (base + 100#64)) 1 1
          ((s24.setReg t5 660#64).setPC (base + 104#64)) :=
        (step_bne_not_taken hf25 (by rw [hsum_val, ht5_val, hsum_iff.mpr hsum])).of_state_eq
          (by rw [pc_setPC', setPC_setPC, add_word_const])
      have st26 : Steps image ((s24.setReg t5 660#64).setPC (base + 104#64)) 1 1
          (((s24.setReg t5 660#64).setReg a0 1#64).setPC (base + 108#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 26) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hra24 : (s24.getReg ra).toNat % 2 = 0 := by
        rw [hs24_other ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hra
      have st27 : Steps image (((s24.setReg t5 660#64).setReg a0 1#64).setPC (base + 108#64)) 1 1
          (((s24.setReg t5 660#64).setReg a0 1#64).setPC (s.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 27) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide),
                hs24_other ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                mask_even_word _ hra, setPC_setPC])
      refine ⟨154, ((s24.setReg t5 660#64).setReg a0 1#64).setPC (s.getReg ra), by omega,
        Steps.of_eq (Steps.trans hpre25 (Steps.trans st25 (Steps.trans st26 st27))) (by omega) (by omega),
        rfl, ?_, ?_, ?_, ?_⟩
      · rw [getReg_setPC, getReg_setReg_eq (by decide), hgood]; rfl
      · intro r ha0 h0 h1 h2 h3 h4 h5
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm ha0), getReg_setReg_ne _ _ _ _ (Ne.symm h5),
          hs24_other r h0 h1 h2 h3 h4 h5]
      · intro _ i
        simp only [getByte_setPC, getByte_setReg]
        by_cases hi10 : i.val < 10
        · have haddr : BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val) = s9.getReg t3 + BitVec.ofNat 64 i.val := by
            rw [hs9_t3]; apply BitVec.eq_of_toNat_eq
            simp [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS]
          have hout2 : (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)).toNat < (s17.getReg t3).toNat := by
            rw [hs17_t3]; simp only [BitVec.toNat_ofNat, ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS]; omega
          rw [hframe24 _ (Or.inl hout2)]; simp only [s17, getByte_setPC, getByte_setReg]
          rw [haddr, hbytes16 i.val hi10, hs9_t0]
          congr 1; unfold wotsDigit; rw [if_pos hi10]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          dsimp only [w0]
          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
            show 6 * i.val + b < 64 by omega, Nat.zero_add]
        · have haddr : BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val) =
              s17.getReg t3 + BitVec.ofNat 64 (i.val - 10) := by
            rw [hs17_t3]; apply BitVec.eq_of_toNat_eq
            simp [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS]; omega
          rw [haddr, hbytes24 (i.val - 10) (by omega), hs17_t1]
          congr 1; unfold wotsDigit; rw [if_neg hi10]
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          dsimp only [w1]
          simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
            show 6 * (i.val - 10) + b < 64 by omega]
          exact getLsbD_eq_of_idx d (by omega)
      · intro wa hwa hout; simp only [getMem_setPC, getMem_setReg]; exact hs24_mem_frame wa hwa hout
    · have hbad : wotsDigestGood d = false := by
        simp [wotsDigestGood, hb0, hsum]
      have hne_sum : ((s24.setReg t5 660#64).setPC (base + 100#64)).getReg t2 ≠
          ((s24.setReg t5 660#64).setPC (base + 100#64)).getReg t5 := by
        rw [hsum_val, ht5_val]; intro heq; exact hsum (hsum_iff.mp heq)
      have hse12 : signExtend13 12#13 = 12#64 := signExtend13_val (by omega)
      have st25 : Steps image ((s24.setReg t5 660#64).setPC (base + 100#64)) 1 1
          ((s24.setReg t5 660#64).setPC (base + 112#64)) :=
        (step_bne_taken hf25 hne_sum).of_state_eq
          (by rw [pc_setPC', setPC_setPC, hse12, add_word_const])
      have hra25 : (((s24.setReg t5 660#64).setPC (base + 112#64)).getReg ra).toNat % 2 = 0 := by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          hs24_other ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hra
      obtain ⟨s', hft, hpc', ha0', hreg', hmem'⟩ := hfailTail _ rfl hra25
      refine ⟨154, s', by omega, Steps.of_eq (Steps.trans hpre25 (Steps.trans st25 hft)) (by omega) (by omega),
        ?_, ?_, ?_, ?_, ?_⟩
      case refine_4 => intro hg; rw [hbad] at hg; cases hg
      · rw [hpc', getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          hs24_other ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [ha0', hbad]; rfl
      · intro r ha0 h0 h1 h2 h3 h4 h5
        rw [hreg' r ha0, getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm h5),
          hs24_other r h0 h1 h2 h3 h4 h5]
      · intro wa hwa hout; rw [hmem' wa]; simp only [getMem_setPC, getMem_setReg]; exact hs24_mem_frame wa hwa hout
  · have hbad : wotsDigestGood d = false := by simp [wotsDigestGood, hb0]
    have hne0 : (s5Base.setPC (base + 20#64)).getReg t2 ≠ (s5Base.setPC (base + 20#64)).getReg zero := by
      rw [hs5_t2, getReg_zero]; intro heq; exact hb0 ((wotsB0Zero_iff_or_zero d).mpr heq)
    have hse92 : signExtend13 92#13 = 92#64 := signExtend13_val (by omega)
    have st5 : Steps image (s5Base.setPC (base + 20#64)) 1 1 (s5Base.setPC (base + 112#64)) :=
      (step_bne_taken hf5 hne0).of_state_eq
        (by rw [pc_setPC', setPC_setPC, hse92, add_word_const])
    have hra5 : ((s5Base.setPC (base + 112#64)).getReg ra).toNat % 2 = 0 := by
      rw [getReg_setPC, hs5_other ra (by decide) (by decide) (by decide) (by decide)]; exact hra
    obtain ⟨s', hft, hpc', ha0', hreg', hmem'⟩ := hfailTail _ rfl hra5
    refine ⟨8, s', by omega, Steps.of_eq (Steps.trans hpre5 (Steps.trans st5 hft)) (by omega) (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    case refine_4 => intro hg; rw [hbad] at hg; cases hg
    · rw [hpc', getReg_setPC, hs5_other ra (by decide) (by decide) (by decide) (by decide)]
    · rw [ha0', hbad]; rfl
    · intro r ha0 h0 h1 h2 h3 _ _
      rw [hreg' r ha0, getReg_setPC, hs5_other r h0 h1 h2 h3]
    · intro wa _ _; rw [hmem' wa, getMem_setPC, hs5_mem wa]

/-! ### 7. Verified CPS Spec of `procWotsChain` -/

/-- Post-condition of `procWotsChain`: returns to `ra`, updates `CUR_NODE` to `y`, preserves
`gp`, `sp`, `ra`, `s0..s11`, `a3..a7`, `t5..t6`, and preserves all memory outside `[HASH_IN..CUR_NODE+16)`. -/
def PostWotsChain (s s' : MachineState) (y : Bytes 16) : Prop :=
  s'.pc = s.getReg ra ∧
  (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 →
    s'.getReg r = s.getReg r) ∧
  Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) y ∧
  (∀ wa : Word,
    (wa.toNat < ADDR_HASH_IN ∨ ADDR_CUR_NODE + 16 ≤ wa.toNat) →
    s'.getMem wa = s.getMem wa)

/-- Frame preservation for `writeHash` targeting `ADDR_HASH_OUT` (`0x2180..0x21A0`). -/
theorem getMem_writeHash_hashOut_frame {s : MachineState} {ans : BitVec 256} {wa : Word}
    (ha2 : s.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT)
    (hout : wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) :
    (writeHash s ans).getMem wa = s.getMem wa := by
  have hne : ∀ k : Nat, k < 4 → wa ≠ BitVec.ofNat 64 ADDR_HASH_OUT + BitVec.ofNat 64 (8 * k) := by
    intro k hk heq
    have ht := congrArg BitVec.toNat heq
    have h1 : (BitVec.ofNat 64 ADDR_HASH_OUT + BitVec.ofNat 64 (8 * k)).toNat = ADDR_HASH_OUT + 8 * k := by
      have hA : ADDR_HASH_OUT = 0x2180 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at ht; omega
  have h0 : wa ≠ s.getReg a2 := by rw [ha2]; simpa using hne 0 (by omega)
  have h1 : wa ≠ s.getReg a2 + 8#64 := by rw [ha2]; exact hne 1 (by omega)
  have h2 : wa ≠ s.getReg a2 + 16#64 := by rw [ha2]; exact hne 2 (by omega)
  have h3 : wa ≠ s.getReg a2 + 24#64 := by rw [ha2]; exact hne 3 (by omega)
  exact getMem_writeHash_frame s ans wa h0 h1 h2 h3

theorem getMem_writeHash_digest_frame {s : MachineState} {ans : BitVec 256} {wa : Word}
    (ha2 : s.getReg a2 = BitVec.ofNat 64 ADDR_DIGEST)
    (hout : wa.toNat < ADDR_DIGEST ∨ ADDR_DIGEST + 32 ≤ wa.toNat) :
    (writeHash s ans).getMem wa = s.getMem wa := by
  have hne : ∀ k : Nat, k < 4 → wa ≠ BitVec.ofNat 64 ADDR_DIGEST + BitVec.ofNat 64 (8 * k) := by
    intro k hk heq
    have ht := congrArg BitVec.toNat heq
    have h1 : (BitVec.ofNat 64 ADDR_DIGEST + BitVec.ofNat 64 (8 * k)).toNat = ADDR_DIGEST + 8 * k := by
      have hA : ADDR_DIGEST = 0x21C0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at ht; omega
  have h0 : wa ≠ s.getReg a2 := by rw [ha2]; simpa using hne 0 (by omega)
  have h1 : wa ≠ s.getReg a2 + 8#64 := by rw [ha2]; exact hne 1 (by omega)
  have h2 : wa ≠ s.getReg a2 + 16#64 := by rw [ha2]; exact hne 2 (by omega)
  have h3 : wa ≠ s.getReg a2 + 24#64 := by rw [ha2]; exact hne 3 (by omega)
  exact getMem_writeHash_frame s ans wa h0 h1 h2 h3

theorem getMem_writeHash_curNode_frame {s : MachineState} {ans : BitVec 256} {wa : Word}
    (ha2 : s.getReg a2 = BitVec.ofNat 64 ADDR_CUR_NODE)
    (hout : wa.toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ wa.toNat) :
    (writeHash s ans).getMem wa = s.getMem wa := by
  have hne : ∀ k : Nat, k < 4 → wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE + BitVec.ofNat 64 (8 * k) := by
    intro k hk heq
    have ht := congrArg BitVec.toNat heq
    have h1 : (BitVec.ofNat 64 ADDR_CUR_NODE + BitVec.ofNat 64 (8 * k)).toNat = ADDR_CUR_NODE + 8 * k := by
      have hA : ADDR_CUR_NODE = 0x21A0 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at ht; omega
  have h0 : wa ≠ s.getReg a2 := by rw [ha2]; simpa using hne 0 (by omega)
  have h1 : wa ≠ s.getReg a2 + 8#64 := by rw [ha2]; exact hne 1 (by omega)
  have h2 : wa ≠ s.getReg a2 + 16#64 := by rw [ha2]; exact hne 2 (by omega)
  have h3 : wa ≠ s.getReg a2 + 24#64 := by rw [ha2]; exact hne 3 (by omega)
  exact getMem_writeHash_frame s ans wa h0 h1 h2 h3

private theorem exec_procWotsChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base procWotsChain)
    (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat)
    (_hleaf : leafIdx < 2 ^ 16) (_hchain : chainIdx < 2 ^ 16)
    (s0 : MachineState) (hra : (s0.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat)) (maxRestCyc : Nat) :
    ∀ (m : Nat) (curStep : Nat) (curNode : Bytes 16) (fuel : Nat) (s : MachineState),
      curStep + (m + 1) < 2 ^ 16 →
      5 + 13 * (m + 1) ≤ fuel →
      s.pc = base + 56#64 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg t1 = BitVec.ofNat 64 (m + 1) →
      s.getReg t2 = addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) 0#16 →
      s.getReg t3 = ((1#64 : Word) <<< 32) →
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 →
        s.getReg r = s0.getReg r) →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) →
      Words16At s (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) curNode →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      (∀ wa : Word, (wa.toNat < ADDR_HASH_IN ∨ ADDR_CUR_NODE + 16 ≤ wa.toNat) →
        s.getMem wa = s0.getMem wa) →
      (∀ s' y fuel', fuel - (5 + 13 * (m + 1)) ≤ fuel' → PostWotsChain s0 s' y →
        ExecMatches image fuel' s' (cont y) maxRestCyc) →
      ExecMatches image fuel s
        (wotsChain layer treeIdx leafIdx chainIdx curStep (m + 1) curNode >>= fun y =>
          (fun p => (p.1, (m + 1) + p.2)) <$> cont y)
        (5 + 142 * (m + 1) + maxRestCyc) := by
  intro m
  induction m with
  | zero =>
      intro curStep curNode fuel s hstep hfuel hpc hgp ht1 ht2 ht3 hregs hw0 hnode hz4 hz5 hz6 hz7 hmem hcont
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      -- insn 14: sd gp t2 8#12
      let s15 := (s.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) (s.getReg t2)).setPC (base + 60#64)
      have st14 : Steps image s 1 1 s15 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_sd ..) (by simpa using hpc))
          (by rw [hgp, haddr8]; decide)).of_state_eq
          (by rw [hgp, haddr8, hpc, add_word_const])
      -- insns 15..19: hashScratch 0#12 64#12 0x180#12
      have hcodeH : CodeAt image (base + 60#64) (hashScratch 0#12 64#12 0x180#12) := by
        have h := codeAt_slice (pre := procWotsChain.take 15) (mid := hashScratch 0#12 64#12 0x180#12)
          (post := procWotsChain.drop 20) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain] using h
      have hs15_gp : s15.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s15, getReg_setPC, getReg_setMem, hgp]
      -- Simplify Spec target: wotsChain ... curStep 1 curNode = hashChain ... curStep curNode
      have hspec_eq :
          (wotsChain layer treeIdx leafIdx chainIdx curStep 1 curNode >>= fun y =>
            (fun p => (p.1, 1 + p.2)) <$> cont y) =
          ((HashSpec.query (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode) : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks + p.2)) <$>
              cont (trunc128 ans)) := by
        simp only [wotsChain, hashChain, blocks_qChain, bind_pure, bind_map_left]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks = 1 :=
        blocks_qChain ..
      refine ((ExecMatches.of_steps (by omega : 1 ≤ fuel) st14
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks + (12 + maxRestCyc))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s15.setReg a0 (s15.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s15.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 60#64 + 16#64)) =
          qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode := by
        apply hashInput_qChain
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs15_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hw0]
        · simp only [s15, getMem_setPC, getMem_setReg, getMem_setMem_eq, ht2]
        · constructor
          · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hnode.1]
          · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hnode.2]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz4]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz5]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz6]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH rfl
        (by rw [hs15_gp]; decide) (by decide) (by rw [hs15_gp]; decide)
        (by rw [hs15_gp]; decide) (by rw [hs15_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s15.setReg a0 (s15.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s15.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 60#64 + 16#64)
      set s20 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs15_gp]; decide
      have hs20_pc : s20.pc = base + 80#64 := by
        simp only [s20, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs20_gp : s20.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s20, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs15_gp]
      have hs20_out : Words16At s20 (BitVec.ofNat 64 ADDR_HASH_OUT) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide)
        rwa [hsH4_a2] at h
      -- insns 20..23: copy HASH_OUT -> HASH_IN+16
      have hcodeC1 : CodeAt image (base + 80#64) [ld t4 gp 0x180#12, sd gp t4 16#12, ld t4 gp 0x188#12, sd gp t4 24#12] := by
        have h := codeAt_slice (pre := procWotsChain.take 20)
          (mid := [ld t4 gp 0x180#12, sd gp t4 16#12, ld t4 gp 0x188#12, sd gp t4 24#12])
          (post := procWotsChain.drop 24) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain, hashScratch] using h
      obtain ⟨s24, hC1, hpc24, hreg24, hm24_0, hm24_1, hmem24⟩ :=
        steps_copy16_gp (r := t4) (by decide) hcodeC1 s20 hs20_pc hs20_gp
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hpc24' : s24.pc = base + 96#64 := by rw [hpc24, add_word_const]
      have hs24_t1 : s24.getReg t1 = 1#64 := by
        rw [hreg24 t1 (by decide)]; simp only [s20, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide)]
        simp only [s15, getReg_setPC, getReg_setMem, ht1]
      -- insns 24..26: add t2 t2 t3; addi t1 t1 -1; bne t1 zero -48 (not taken!)
      have st24 : Steps image s24 1 1 ((s24.setReg t2 (s24.getReg t2 + s24.getReg t3)).setPC (base + 100#64)) :=
        (step_add (codeAt_fetch_at hcode (i := 24) (by rfl) (decode_add ..) (by simpa using hpc24'))).of_state_eq
          (by rw [hpc24', add_word_const])
      have hpred0 : s24.getReg t1 + (-1#64) = 0#64 := by rw [hs24_t1]; decide
      have st25 : Steps image ((s24.setReg t2 (s24.getReg t2 + s24.getReg t3)).setPC (base + 100#64)) 1 1
          (((s24.setReg t2 (s24.getReg t2 + s24.getReg t3)).setReg t1 0#64).setPC (base + 104#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 25) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_neg1, hpred0,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s27 := (((s24.setReg t2 (s24.getReg t2 + s24.getReg t3)).setReg t1 0#64).setPC (base + 108#64))
      have st26 : Steps image (((s24.setReg t2 (s24.getReg t2 + s24.getReg t3)).setReg t1 0#64).setPC (base + 104#64)) 1 1 s27 :=
        (step_bne_not_taken (codeAt_fetch_at hcode (i := 26) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by rw [getReg_setPC, getReg_setReg_eq (by decide), getReg_zero])).of_state_eq
          (by rw [pc_setPC', setPC_setPC, add_word_const])
      -- insns 27..30: copy HASH_IN+16 -> CUR_NODE
      have hcodeC2 : CodeAt image (base + 108#64) [ld t4 gp 16#12, sd gp t4 0x1A0#12, ld t4 gp 24#12, sd gp t4 0x1A8#12] := by
        have h := codeAt_slice (pre := procWotsChain.take 27)
          (mid := [ld t4 gp 16#12, sd gp t4 0x1A0#12, ld t4 gp 24#12, sd gp t4 0x1A8#12])
          (post := procWotsChain.drop 31) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain, hashScratch] using h
      have hs27_gp : s27.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s27, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hreg24 gp (by decide), hs20_gp]
      obtain ⟨s31, hC2, hpc31, hreg31, hm31_0, hm31_1, hmem31⟩ :=
        steps_copy16_gp (r := t4) (by decide) hcodeC2 s27 rfl hs27_gp
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hpc31' : s31.pc = base + 124#64 := by rw [hpc31, add_word_const]
      have hs31_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 →
          s31.getReg r = s0.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4'
        rw [hreg31 r ht4']; simp only [s27, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hreg24 r ht4']; simp only [s20, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
        simp only [s15, getReg_setPC, getReg_setMem]
        exact hregs r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4'
      have st31 : Steps image s31 1 1 (s31.setPC (s0.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 31) (by rfl) (decode_jalr ..) (by simpa using hpc31'))).of_state_eq
          (by rw [setReg_zero, hs31_other ra (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), mask_even_word _ hra])
      have htailSteps : Steps image s20 12 12 (s31.setPC (s0.getReg ra)) :=
        Steps.of_eq (Steps.trans hC1 (Steps.trans st24 (Steps.trans st25 (Steps.trans st26 (Steps.trans hC2 st31)))))
          (by omega) (by omega)
      refine ExecMatches.of_steps (by omega : 12 ≤ fuel - 1 - 5) htailSteps
        (hcont (s31.setPC (s0.getReg ra)) (trunc128 ans) (fuel - 1 - 5 - 12) (by omega) ?_)
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4'
        rw [getReg_setPC]; exact hs31_other r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4'
      · constructor
        · have hA0 : BitVec.ofNat 64 ADDR_CUR_NODE = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          rw [getMem_setPC, hA0, hm31_0]; simp only [s27, getMem_setPC, getMem_setReg]
          rw [hm24_0, hS0, hs20_out.1]
        · have hA1 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          rw [getMem_setPC, hA1, hm31_1]; simp only [s27, getMem_setPC, getMem_setReg]
          rw [hm24_1, hS1, hs20_out.2]
      · intro wa hout
        have hneC0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by
          intro h; subst h; simp only [ADDR_HASH_IN, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_CUR_NODE] at hout; revert hout; decide
        have hneC1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by
          intro h; subst h; simp only [ADDR_HASH_IN, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_CUR_NODE] at hout; revert hout; decide
        have hneI0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
          intro h; subst h; simp only [ADDR_HASH_IN, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_CUR_NODE] at hout; revert hout; decide
        have hneI1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
          intro h; subst h; simp only [ADDR_HASH_IN, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_CUR_NODE] at hout; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by
          intro h; subst h; simp only [ADDR_HASH_IN, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_CUR_NODE] at hout; revert hout; decide
        have houtO : wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE] at hout ⊢; omega
        rw [getMem_setPC, hmem31 wa hneC0 hneC1]
        simp only [s27, getMem_setPC, getMem_setReg]
        rw [hmem24 wa hneI0 hneI1]
        simp only [s20]
        rw [getMem_writeHash_hashOut_frame hsH4_a2 houtO]
        simp only [sH4, s15, getMem_setPC, getMem_setReg]
        rw [getMem_setMem_ne hne8, hmem wa hout]
  | succ m' ih =>
      intro curStep curNode fuel s hstep hfuel hpc hgp ht1 ht2 ht3 hregs hw0 hnode hz4 hz5 hz6 hz7 hmem hcont
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      let s15 := (s.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) (s.getReg t2)).setPC (base + 60#64)
      have st14 : Steps image s 1 1 s15 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_sd ..) (by simpa using hpc))
          (by rw [hgp, haddr8]; decide)).of_state_eq
          (by rw [hgp, haddr8, hpc, add_word_const])
      have hcodeH : CodeAt image (base + 60#64) (hashScratch 0#12 64#12 0x180#12) := by
        have h := codeAt_slice (pre := procWotsChain.take 15) (mid := hashScratch 0#12 64#12 0x180#12)
          (post := procWotsChain.drop 20) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain] using h
      have hs15_gp : s15.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s15, getReg_setPC, getReg_setMem, hgp]
      have hspec_eq :
          (wotsChain layer treeIdx leafIdx chainIdx curStep (m' + 1 + 1) curNode >>= fun y =>
            (fun p => (p.1, (m' + 1 + 1) + p.2)) <$> cont y) =
          ((HashSpec.query (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode) : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks + p.2)) <$>
              (wotsChain layer treeIdx leafIdx chainIdx (curStep + 1) (m' + 1) (trunc128 ans) >>= fun y =>
                (fun p => (p.1, (m' + 1) + p.2)) <$> cont y)) := by
        conv_lhs => rw [wotsChain]
        simp only [hashChain, blocks_qChain, bind_assoc, bind_map_left, map_bind, Functor.map_map]
        refine bind_congr fun ans => ?_
        refine bind_congr fun y => ?_
        congr 1; funext p; ext <;> [rfl; omega]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks = 1 :=
        blocks_qChain ..
      refine ((ExecMatches.of_steps (by omega : 1 ≤ fuel) st14
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * (qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode).blocks + (7 + (5 + 142 * (m' + 1) + maxRestCyc)))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s15.setReg a0 (s15.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s15.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 60#64 + 16#64)) =
          qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 curStep) curNode := by
        apply hashInput_qChain
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs15_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hw0]
        · simp only [s15, getMem_setPC, getMem_setReg, getMem_setMem_eq, ht2]
        · constructor
          · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hnode.1]
          · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hnode.2]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz4]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz5]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz6]
        · simp only [s15, getMem_setPC, getMem_setReg]; rw [getMem_setMem_ne (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH rfl
        (by rw [hs15_gp]; decide) (by decide) (by rw [hs15_gp]; decide)
        (by rw [hs15_gp]; decide) (by rw [hs15_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s15.setReg a0 (s15.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s15.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 60#64 + 16#64)
      set s20 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs15_gp]; decide
      have hs20_pc : s20.pc = base + 80#64 := by
        simp only [s20, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs20_gp : s20.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s20, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs15_gp]
      have hs20_out : Words16At s20 (BitVec.ofNat 64 ADDR_HASH_OUT) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide)
        rwa [hsH4_a2] at h
      have hcodeC1 : CodeAt image (base + 80#64) [ld t4 gp 0x180#12, sd gp t4 16#12, ld t4 gp 0x188#12, sd gp t4 24#12] := by
        have h := codeAt_slice (pre := procWotsChain.take 20)
          (mid := [ld t4 gp 0x180#12, sd gp t4 16#12, ld t4 gp 0x188#12, sd gp t4 24#12])
          (post := procWotsChain.drop 24) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain, hashScratch] using h
      obtain ⟨s24, hC1, hpc24, hreg24, hm24_0, hm24_1, hmem24⟩ :=
        steps_copy16_gp (r := t4) (by decide) hcodeC1 s20 hs20_pc hs20_gp
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hpc24' : s24.pc = base + 96#64 := by rw [hpc24, add_word_const]
      have hs24_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t4 → s24.getReg r = s.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht4'
        rw [hreg24 r ht4']; simp only [s20, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
        simp only [s15, getReg_setPC, getReg_setMem]
      have ht2_next : s24.getReg t2 + s24.getReg t3 =
          addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16 := by
        rw [hs24_keep t2 (by decide) (by decide) (by decide) (by decide) (by decide),
          hs24_keep t3 (by decide) (by decide) (by decide) (by decide) (by decide), ht2, ht3]
        exact addrHdrW1_step_add (addr16 leafIdx) (addr16 chainIdx) curStep (by omega)
      have hpred : s24.getReg t1 + (-1#64) = BitVec.ofNat 64 (m' + 1) := by
        rw [hs24_keep t1 (by decide) (by decide) (by decide) (by decide) (by decide), ht1]
        exact word_pred_ofNat (by omega)
      have st24 : Steps image s24 1 1 ((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setPC (base + 100#64)) :=
        (step_add (codeAt_fetch_at hcode (i := 24) (by rfl) (decode_add ..) (by simpa using hpc24'))).of_state_eq
          (by rw [ht2_next, hpc24', add_word_const])
      have st25 : Steps image ((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setPC (base + 100#64)) 1 1
          (((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 104#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 25) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), signExtend12_neg1, hpred,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let sNext := (((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 56#64))
      have hne0 : (((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 104#64)).getReg t1 ≠
          (((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 104#64)).getReg zero := by
        rw [getReg_setPC, getReg_setReg_eq (by decide), getReg_zero]
        intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      have st26 : Steps image (((s24.setReg t2 (addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 (curStep + 1)) 0#16)).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 104#64)) 1 1 sNext :=
        (step_bne_taken (codeAt_fetch_at hcode (i := 26) (by rfl) (decode_bne _ _ _ (by decide)) rfl) hne0).of_state_eq
          (by rw [pc_setPC', setPC_setPC, signExtend13_neg48, add_word_sub base 104 48 (by omega)])
      have hloopStep : Steps image s20 7 7 sNext :=
        Steps.of_eq (Steps.trans hC1 (Steps.trans st24 (Steps.trans st25 st26))) (by omega) (by omega)
      have hmem_keep_in : ∀ (off : Nat), off ≠ 16 → off ≠ 24 → off ≠ 8 → off < 64 →
          sNext.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) = s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) := by
        intro off h16 h24 h8 h64
        simp only [sNext, getMem_setPC, getMem_setReg]
        have hneI0 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
          intro h; have ht := congrArg BitVec.toNat h
          have : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = ADDR_HASH_IN + 16 := by decide
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ADDR_HASH_IN SCRATCH_BASE OFF_HASH_IN; omega)] at ht; omega
        have hneI1 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
          intro h; have ht := congrArg BitVec.toNat h
          have : (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = ADDR_HASH_IN + 24 := by decide
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ADDR_HASH_IN SCRATCH_BASE OFF_HASH_IN; omega)] at ht; omega
        have houtO : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat := by
          left; simp only [BitVec.toNat_ofNat, ADDR_HASH_IN, ADDR_HASH_OUT, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne8' : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by
          intro h; have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN] at ht; omega
        rw [hmem24 _ hneI0 hneI1]
        simp only [s20]
        rw [getMem_writeHash_hashOut_frame hsH4_a2 houtO]
        simp only [sH4, s15, getMem_setPC, getMem_setReg]
        rw [getMem_setMem_ne hne8']
      refine ExecMatches.of_steps (by omega : 7 ≤ fuel - 1 - 5) hloopStep ?_
      refine ih (curStep + 1) (trunc128 ans) (fuel - 1 - 5 - 7) sNext (by omega) (by omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hs24_keep gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hs24_keep t3 (by decide) (by decide) (by decide) (by decide) (by decide), ht3]
      · intro r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4'
        simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hs24_keep r ha0 ha1 ha2 ht0' ht4', hregs r ha0 ha1 ha2 ht0' ht1' ht2' ht3' ht4']
      · simpa using (hmem_keep_in 0 (by omega) (by omega) (by omega) (by omega)).trans (by simpa using hw0)
      · constructor
        · have hI0 : BitVec.ofNat 64 (ADDR_HASH_IN + 16) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; rw [hI0, hm24_0, hS0, hs20_out.1]
        · have hI1 : BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; rw [hI1, hm24_1, hS1, hs20_out.2]
      · exact (hmem_keep_in 32 (by omega) (by omega) (by omega) (by omega)).trans hz4
      · exact (hmem_keep_in 40 (by omega) (by omega) (by omega) (by omega)).trans hz5
      · exact (hmem_keep_in 48 (by omega) (by omega) (by omega) (by omega)).trans hz6
      · exact (hmem_keep_in 56 (by omega) (by omega) (by omega) (by omega)).trans hz7
      · intro wa hout
        have hneI0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
          intro h; subst h; revert hout; decide
        have hneI1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
          intro h; subst h; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by
          intro h; subst h; revert hout; decide
        have houtO : wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE] at hout ⊢; omega
        simp only [sNext, getMem_setPC, getMem_setReg]
        rw [hmem24 wa hneI0 hneI1]
        simp only [s20]
        rw [getMem_writeHash_hashOut_frame hsH4_a2 houtO]
        simp only [sH4, s15, getMem_setPC, getMem_setReg]
        rw [getMem_setMem_ne hne8, hmem wa hout]
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost

theorem exec_procWotsChain {image : Image} {base : Word}
    (hcode : CodeAt image base procWotsChain)
    (layer : Fin 5) (treeIdx leafIdx chainIdx start steps : Nat) (x : Bytes 16)
    (hleaf : leafIdx < 2 ^ 16) (hchain : chainIdx < 2 ^ 16) (hsteps : start + steps < 2 ^ 16)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 19 + 13 * steps ≤ fuel)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 steps)
    (ha1 : s.getReg a1 = addrHdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx))
    (ha2 : s.getReg a2 = addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 start) 0#16)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) x)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ s' y fuel', fuel - (19 + 13 * steps) ≤ fuel' → PostWotsChain s s' y →
      ExecMatches image fuel' s' (cont y) maxRestCyc) :
    ExecMatches image fuel s
      (wotsChain layer treeIdx leafIdx chainIdx start steps x >>= fun y =>
        (fun p => (p.1, steps + p.2)) <$> cont y)
      (19 + 142 * steps + maxRestCyc) := by
  cases steps with
  | zero =>
      have hse124 : signExtend13 124#13 = 124#64 := signExtend13_val (by omega)
      have st0 : Steps image s 1 1 (s.setPC (base + 124#64)) :=
        (step_beq_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
          (by rw [ha0, getReg_zero])).of_state_eq (by rw [hpc, hse124])
      have st31 : Steps image (s.setPC (base + 124#64)) 1 1 (s.setPC (s.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 31) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, getReg_setPC, mask_even_word _ hra, setPC_setPC])
      have h2 : Steps image s 2 2 (s.setPC (s.getReg ra)) :=
        Steps.of_eq (Steps.trans st0 st31) (by omega) (by omega)
      have hspec : (wotsChain layer treeIdx leafIdx chainIdx start 0 x >>= fun y =>
          (fun p => (p.1, 0 + p.2)) <$> cont y) = cont x := by
        simp [wotsChain]
      refine (ExecMatches.of_steps (by omega : 2 ≤ fuel) h2
        (hcont (s.setPC (s.getReg ra)) x (fuel - 2) (by omega)
          ⟨rfl, fun _ _ _ _ _ _ _ _ _ => rfl, hcur, fun _ _ => rfl⟩)).of_spec_eq hspec.symm |>.mono_cycles (by omega)
  | succ m =>
      have hne0 : s.getReg a0 ≠ s.getReg zero := by
        rw [ha0, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      have hsh32 : (32#6 : BitVec 6).toNat = 32 := rfl
      have haddr0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN := by decide
      have haddr32 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by decide
      have haddr40 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by decide
      have haddr48 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 48#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by decide
      have haddr56 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 56#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by decide
      have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
        (step_beq_not_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc)) hne0).of_state_eq
          (by rw [hpc])
      let v0 := BitVec.ofNat 64 (m + 1)
      let v1 := addrHdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx)
      let v2 := addrHdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 start) 0#16
      have st1 : Steps image (s.setPC (base + 4#64)) 1 1 ((s.setReg t1 v0).setPC (base + 8#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, ha0, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have st2 : Steps image ((s.setReg t1 v0).setPC (base + 8#64)) 1 1
          (((s.setReg t1 v0).setMem (BitVec.ofNat 64 ADDR_HASH_IN) v1).setPC (base + 12#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr0]; decide)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr0,
                getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ha1,
                pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have st3 : Steps image (((s.setReg t1 v0).setMem (BitVec.ofNat 64 ADDR_HASH_IN) v1).setPC (base + 12#64)) 1 1
          ((((s.setReg t1 v0).setMem (BitVec.ofNat 64 ADDR_HASH_IN) v1).setReg t2 v2).setPC (base + 16#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), ha2,
                signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p4 := (((s.setReg t1 v0).setMem (BitVec.ofNat 64 ADDR_HASH_IN) v1).setReg t2 v2)
      have st4 : Steps image (p4.setPC (base + 16#64)) 1 1 ((p4.setReg t3 1#64).setPC (base + 20#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by rw [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have st5 : Steps image ((p4.setReg t3 1#64).setPC (base + 20#64)) 1 1
          (((p4.setReg t3 1#64).setReg t3 ((1#64 : Word) <<< 32)).setPC (base + 24#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setReg_eq (by decide), hsh32, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p6 := ((p4.setReg t3 1#64).setReg t3 ((1#64 : Word) <<< 32))
      have hp6_gp : p6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [p6, p4]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), hgp]
      have st6 : Steps image (p6.setPC (base + 24#64)) 1 1 ((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setPC (base + 28#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, hp6_gp, haddr32]; decide)).of_state_eq
          (by rw [getReg_setPC, hp6_gp, haddr32, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have st7 : Steps image ((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setPC (base + 28#64)) 1 1
          (((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) 0#64).setPC (base + 32#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, getReg_setMem, hp6_gp, haddr40]; decide)).of_state_eq
          (by rw [getReg_setPC, getReg_setMem, hp6_gp, haddr40, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have st8 : Steps image (((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) 0#64).setPC (base + 32#64)) 1 1
          ((((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) 0#64).setPC (base + 36#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, getReg_setMem, getReg_setMem, hp6_gp, haddr48]; decide)).of_state_eq
          (by rw [getReg_setPC, getReg_setMem, getReg_setMem, hp6_gp, haddr48, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      let s10 := ((((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) 0#64).setPC (base + 40#64)
      have st9 : Steps image ((((p6.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 40)) 0#64).setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) 0#64).setPC (base + 36#64)) 1 1 s10 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, getReg_setMem, getReg_setMem, getReg_setMem, hp6_gp, haddr56]; decide)).of_state_eq
          (by rw [getReg_setPC, getReg_setMem, getReg_setMem, getReg_setMem, hp6_gp, haddr56, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have hcodeC0 : CodeAt image (base + 40#64) [ld t4 gp 0x1A0#12, sd gp t4 16#12, ld t4 gp 0x1A8#12, sd gp t4 24#12] := by
        have h := codeAt_slice (pre := procWotsChain.take 10)
          (mid := [ld t4 gp 0x1A0#12, sd gp t4 16#12, ld t4 gp 0x1A8#12, sd gp t4 24#12])
          (post := procWotsChain.drop 14) (by simpa [procWotsChain, hashScratch] using hcode)
        simpa [procWotsChain] using h
      have hs10_gp : s10.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s10, getReg_setPC, getReg_setMem, hp6_gp]
      obtain ⟨s14, hC0, hpc14, hreg14, hm14_0, hm14_1, hmem14⟩ :=
        steps_copy16_gp (r := t4) (by decide) hcodeC0 s10 rfl hs10_gp
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hpre14 : Steps image s 14 14 s14 :=
        Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4
          (Steps.trans st5 (Steps.trans st6 (Steps.trans st7 (Steps.trans st8 (Steps.trans st9 hC0))))))))))
          (by omega) (by omega)
      refine (ExecMatches.of_steps (by omega : 14 ≤ fuel) hpre14
        (maxCyc := 5 + 142 * (m + 1) + maxRestCyc) ?_).mono_cycles (by omega)
      refine exec_procWotsChain_loop hcode layer treeIdx leafIdx chainIdx hleaf hchain s hra cont maxRestCyc
        m start x (fuel - 14) s14 hsteps (by omega) (by rw [hpc14, add_word_const])
        (by rw [hreg14 gp (by decide), hs10_gp])
        (by rw [hreg14 t1 (by decide)]; simp only [s10, p6, p4, getReg_setPC, getReg_setMem]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem, getReg_setReg_eq (by decide)])
        (by rw [hreg14 t2 (by decide)]; simp only [s10, p6, p4, getReg_setPC, getReg_setMem]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_eq (by decide)])
        (by rw [hreg14 t3 (by decide)]; simp only [s10, p6, getReg_setPC, getReg_setMem]; rw [getReg_setReg_eq (by decide)])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro r ha0' ha1' ha2' ht0' ht1' ht2' ht3' ht4'
        rw [hreg14 r ht4']; simp only [s10, p6, p4, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht3'), getReg_setReg_ne _ _ _ _ (Ne.symm ht3'),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht2'), getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm ht1')]
      · rw [hmem14 _ (by decide) (by decide)]; simp only [s10, p6, p4, getMem_setPC]
        rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_ne (by decide),
          getMem_setMem_ne (by decide), getMem_setReg, getMem_setReg, getMem_setReg, getMem_setMem_eq]
      · constructor
        · have hI0 : BitVec.ofNat 64 (ADDR_HASH_IN + 16) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by decide
          have hC0a : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
          rw [hI0, hm14_0, hC0a]; simp only [s10, p6, p4, getMem_setPC]
          rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_ne (by decide),
            getMem_setMem_ne (by decide), getMem_setReg, getMem_setReg, getMem_setReg,
            getMem_setMem_ne (by decide), getMem_setReg, hcur.1]
        · have hI1 : BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by decide
          have hC1a : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
          rw [hI1, hm14_1, hC1a]; simp only [s10, p6, p4, getMem_setPC]
          rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_ne (by decide),
            getMem_setMem_ne (by decide), getMem_setReg, getMem_setReg, getMem_setReg,
            getMem_setMem_ne (by decide), getMem_setReg, hcur.2]
      · rw [hmem14 _ (by decide) (by decide)]; simp only [s10, getMem_setPC]
        rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_eq]
      · rw [hmem14 _ (by decide) (by decide)]; simp only [s10, getMem_setPC]
        rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_eq]
      · rw [hmem14 _ (by decide) (by decide)]; simp only [s10, getMem_setPC]
        rw [getMem_setMem_ne (by decide), getMem_setMem_eq]
      · rw [hmem14 _ (by decide) (by decide)]; simp only [s10, getMem_setPC, getMem_setMem_eq]
      · intro wa hout
        have hneI0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by intro h; subst h; revert hout; decide
        have hneI1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by intro h; subst h; revert hout; decide
        have hne56 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by intro h; subst h; revert hout; decide
        have hne48 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by intro h; subst h; revert hout; decide
        have hne40 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by intro h; subst h; revert hout; decide
        have hne32 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by intro h; subst h; revert hout; decide
        have hne0' : wa ≠ BitVec.ofNat 64 ADDR_HASH_IN := by intro h; subst h; revert hout; decide
        rw [hmem14 wa hneI0 hneI1]; simp only [s10, p6, p4, getMem_setPC]
        rw [getMem_setMem_ne hne56, getMem_setMem_ne hne48, getMem_setMem_ne hne40,
          getMem_setMem_ne hne32, getMem_setReg, getMem_setReg, getMem_setReg,
          getMem_setMem_ne hne0', getMem_setReg]
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost


/-! ### 8. Byte/word frame helpers and shared climb building blocks -/

theorem getByte_eq_of_getMem_lt {s1 s2 : MachineState} {B : Nat} {a : Word}
    (ha : a.toNat < B)
    (hmem : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < B → s1.getMem wa = s2.getMem wa) :
    s1.getByte a = s2.getByte a := by
  unfold MachineState.getByte
  have hal : (alignToDword a).toNat % 8 = 0 := by rw [alignToDword_toNat]; omega
  have hlt : (alignToDword a).toNat < B := by rw [alignToDword_toNat]; omega
  rw [hmem (alignToDword a) hal hlt]

theorem getMem_eq_of_getByte_eq {s1 s2 : MachineState} {wa : Word}
    (hal : wa.toNat % 8 = 0) (_hrng : wa.toNat + 8 ≤ MEMORY_BYTES)
    (hbytes : ∀ k < 8, s1.getByte (wa + BitVec.ofNat 64 k) = s2.getByte (wa + BitVec.ofNat 64 k)) :
    s1.getMem wa = s2.getMem wa := by
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hb8 : b / 8 < 8 := by omega
  have hmod : b % 8 < 8 := Nat.mod_lt b (by omega)
  have hget := hbytes (b / 8) hb8
  have hbyte : ∀ s : MachineState, s.getByte (wa + BitVec.ofNat 64 (b / 8)) =
      extractByte (s.getMem wa) (b / 8) := by
    intro s
    unfold MachineState.getByte
    obtain ⟨ha1, ha2⟩ := aligned_add wa (BitVec.ofNat 64 (b / 8)) hal
    rw [ha1, ha2, byteOffset_eq]
    have hto : (BitVec.ofNat 64 (b / 8)).toNat = b / 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hal0 : alignToDword (BitVec.ofNat 64 (b / 8)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have h0 : (0#64 : Word).toNat = 0 := rfl
      rw [alignToDword_toNat, hto, h0]; omega
    rw [hal0, BitVec.add_zero, hto, Nat.mod_eq_of_lt hb8]
  rw [hbyte s1, hbyte s2] at hget
  have hbit := congrArg (fun bv : BitVec 8 => bv.getLsbD (b % 8)) hget
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hmod,
    decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight] at hbit
  have hidx : (b / 8) * 8 + b % 8 = b := by omega
  rwa [hidx] at hbit

private theorem and_one_eq_mod2 (n : Nat) :
    (BitVec.ofNat 64 n &&& signExtend12 1#12) = BitVec.ofNat 64 (n % 2) := by
  rw [signExtend12_one]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero =>
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      simp [Nat.testBit_zero]
  | succ j =>
      have hp : 2 ≤ 2 ^ (j + 1) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1)
        simpa using this
      have h1 : (1#64 : Word).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
        exact nat_testBit_of_lt (by omega)
      have hm : (BitVec.ofNat 64 (n % 2)).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
        exact nat_testBit_of_lt (by omega)
      simp [h1, hm]

private theorem ushiftRight_one_eq_div2 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (1#6 : BitVec 6).toNat = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#6 : BitVec 6).toNat = 1 := rfl
  rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem addr16_zeroExtend_eq {n : Nat} (hn : n < 2 ^ 16) :
    (addr16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem addrHdrW1_xmssNode_eq {height nodeIdx : Nat}
    (hh : height < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    BitVec.ofNat 64 height ||| (BitVec.ofNat 64 nodeIdx <<< (16#6 : BitVec 6).toNat) =
      addrHdrW1 (addr16 height) (addr16 nodeIdx) 0#16 0#16 := by
  have h16 : (16#6 : BitVec 6).toNat = 16 := rfl
  rw [h16, addrHdrW1_eq_or, addr16_zeroExtend_eq hh, addr16_zeroExtend_eq hn]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  rw [hz]
  have h0a : ((0#64 : Word) <<< 32) = 0#64 := rfl
  have h0b : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [h0a, h0b, BitVec.or_zero, BitVec.or_zero]

private theorem addrHdrW1_forsNode_eq {forsTree height nodeIdx : Nat}
    (ht : forsTree < 2 ^ 16) (hh : height < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    (BitVec.ofNat 64 forsTree ||| (BitVec.ofNat 64 height <<< (16#6 : BitVec 6).toNat)) |||
        (BitVec.ofNat 64 nodeIdx <<< (32#6 : BitVec 6).toNat) =
      addrHdrW1 (addr16 forsTree) (addr16 height) (addr16 nodeIdx) 0#16 := by
  have h16 : (16#6 : BitVec 6).toNat = 16 := rfl
  have h32 : (32#6 : BitVec 6).toNat = 32 := rfl
  rw [h16, h32, addrHdrW1_eq_or, addr16_zeroExtend_eq ht, addr16_zeroExtend_eq hh,
    addr16_zeroExtend_eq hn]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h0b : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h0b, BitVec.or_zero]

/-- Common 7-insn setup (insns `1..7`) shared by `procXmssClimb` and `procForsClimb`. -/
def climbSetupCode : List (BitVec 32) :=
  [ mv   t1 a0,
    sd   gp a1 0#12,
    sd   gp zero 48#12,
    sd   gp zero 56#12,
    addi t2 zero 1#12,
    mv   t3 a3,
    mv   t4 a2 ]

theorem steps_climb_setup {image : Image} {base : Word}
    (hcode : CodeAt image base climbSetupCode)
    (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE) :
    ∃ s', Steps image s 7 7 s' ∧
      s'.pc = base + 28#64 ∧
      s'.getReg t1 = s.getReg a0 ∧
      s'.getReg t2 = 1#64 ∧
      s'.getReg t3 = s.getReg a3 ∧
      s'.getReg t4 = s.getReg a2 ∧
      (∀ r, r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = s.getReg a1 ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 ∧
      (∀ wa : Word,
        wa ≠ BitVec.ofNat 64 ADDR_HASH_IN →
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) →
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) →
        s'.getMem wa = s.getMem wa) := by
  have haddr0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN := by decide
  have haddr48 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 48#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by decide
  have haddr56 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 56#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by decide
  let s1 := (s.setReg t1 (s.getReg a0)).setPC (base + 4#64)
  have st0 : Steps image s 1 1 s1 :=
    (step_addi (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc))).of_state_eq
      (by rw [signExtend12_zero, BitVec.add_zero, hpc])
  let p2 := (s.setReg t1 (s.getReg a0)).setMem (BitVec.ofNat 64 ADDR_HASH_IN) (s.getReg a1)
  let s2 := p2.setPC (base + 8#64)
  have st1 : Steps image s1 1 1 s2 :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sd ..) rfl)
      (by simp only [s1, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr0]; decide)).of_state_eq
      (by simp only [s1, s2, p2, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, haddr0,
            getReg_setReg_ne _ _ _ _ (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  have hp2_gp : p2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    simp only [p2, getReg_setMem]; rw [getReg_setReg_ne _ _ _ _ (by decide), hgp]
  let p3 := p2.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) 0#64
  let s3 := p3.setPC (base + 12#64)
  have st2 : Steps image s2 1 1 s3 :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sd ..) rfl)
      (by simp only [s2, getReg_setPC, hp2_gp, haddr48]; decide)).of_state_eq
      (by simp only [s2, s3, p3]
          rw [getReg_setPC, hp2_gp, haddr48, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  let p4 := p3.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) 0#64
  let s4 := p4.setPC (base + 16#64)
  have st3 : Steps image s3 1 1 s4 :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_sd ..) rfl)
      (by simp only [s3, p3, getReg_setPC, getReg_setMem, hp2_gp, haddr56]; decide)).of_state_eq
      (by simp only [s3, s4, p4]
          rw [getReg_setPC, getReg_setMem, hp2_gp, haddr56, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  let s5 := (p4.setReg t2 1#64).setPC (base + 20#64)
  have st4 : Steps image s4 1 1 s5 :=
    (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi ..) rfl)).of_state_eq
      (by simp only [s4, s5]
          rw [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s6 := ((p4.setReg t2 1#64).setReg t3 (s.getReg a3)).setPC (base + 24#64)
  have st5 : Steps image s5 1 1 s6 :=
    (step_addi (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq
      (by simp only [s5, s6, getReg_setPC, signExtend12_zero, BitVec.add_zero]
          rw [getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [p4, p3, p2, getReg_setMem]
          rw [getReg_setReg_ne _ _ _ _ (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s7 := (((p4.setReg t2 1#64).setReg t3 (s.getReg a3)).setReg t4 (s.getReg a2)).setPC (base + 28#64)
  have st6 : Steps image s6 1 1 s7 :=
    (step_addi (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_addi ..) rfl)).of_state_eq
      (by simp only [s6, s7, getReg_setPC, signExtend12_zero, BitVec.add_zero]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [p4, p3, p2, getReg_setMem]
          rw [getReg_setReg_ne _ _ _ _ (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  refine ⟨s7, Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2
    (Steps.trans st3 (Steps.trans st4 (Steps.trans st5 st6)))))) (by omega) (by omega),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s7, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [p4, p3, p2, getReg_setMem]; rw [getReg_setReg_eq (by decide)]
  · simp only [s7, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_eq (by decide)]
  · simp only [s7, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  · simp only [s7, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  · intro r h1 h2 h3 h4
    simp only [s7, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm h4), getReg_setReg_ne _ _ _ _ (Ne.symm h3),
      getReg_setReg_ne _ _ _ _ (Ne.symm h2)]
    simp only [p4, p3, p2, getReg_setMem]; rw [getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
  · simp only [s7, p4, p3, p2, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_eq]
  · simp only [s7, p4, p3, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne (by decide), getMem_setMem_eq]
  · simp only [s7, p4, getMem_setPC, getMem_setReg, getMem_setMem_eq]
  · intro wa h0 h48 h56
    simp only [s7, p4, p3, p2, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne h56, getMem_setMem_ne h48, getMem_setMem_ne h0, getMem_setReg]

/-- Common 8-insn sibling copy (`t3[0..16) -> AUX_NODE`, insns `8..15` of both climbs). -/
def copy16ToAuxCode : List (BitVec 32) :=
  [ addi t5 gp 0x1E0#12,
    addi t6 zero 16#12 ] ++ copyBytesLoopCode

theorem steps_copy16_to_aux {image : Image} {base : Word}
    (hcode : CodeAt image base copy16ToAuxCode)
    (s : MachineState) (sib : Bytes 16)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hsrc_lt : (s.getReg t3).toNat + 16 ≤ ADDR_AUX_NODE)
    (hsib : BytesAt s (s.getReg t3) sib) :
    ∃ s', Steps image s 98 98 s' ∧
      s'.pc = base + 32#64 ∧
      s'.getReg t3 = s.getReg t3 + 16#64 ∧
      s'.getReg t5 = BitVec.ofNat 64 (ADDR_AUX_NODE + 16) ∧
      s'.getReg t6 = 0#64 ∧
      (∀ r, r ≠ a4 → r ≠ t3 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      Words16At s' (BitVec.ofNat 64 ADDR_AUX_NODE) sib ∧
      (∀ a : Word, (a.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ a.toNat) →
        s'.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
        (wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat) →
        s'.getMem wa = s.getMem wa) := by
  have hAux : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1E0#12 = BitVec.ofNat 64 ADDR_AUX_NODE := by decide
  have h16 : signExtend12 16#12 = 16#64 := signExtend12_val (by omega)
  let s1 := (s.setReg t5 (BitVec.ofNat 64 ADDR_AUX_NODE)).setPC (base + 4#64)
  have st0 : Steps image s 1 1 s1 :=
    (step_addi (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc))).of_state_eq
      (by rw [hgp, hAux, hpc])
  let s2 := ((s.setReg t5 (BitVec.ofNat 64 ADDR_AUX_NODE)).setReg t6 16#64).setPC (base + 8#64)
  have st1 : Steps image s1 1 1 s2 :=
    (step_addi (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_addi ..) rfl)).of_state_eq
      (by simp only [s1, s2, getReg_zero, h16, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hcodeLoop : CodeAt image (base + 8#64) copyBytesLoopCode := by
    have h := codeAt_slice (pre := [addi t5 gp 0x1E0#12, addi t6 zero 16#12])
      (mid := copyBytesLoopCode) (post := []) (by simpa [copy16ToAuxCode] using hcode)
    simpa using h
  have hs2_t3 : s2.getReg t3 = s.getReg t3 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide)]
  have hs2_t5 : s2.getReg t5 = BitVec.ofNat 64 ADDR_AUX_NODE := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have hs2_t6 : s2.getReg t6 = 16#64 := by
    simp only [s2, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
  have hAUX_val : ADDR_AUX_NODE = 0x21E0 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have haux_to : (BitVec.ofNat 64 ADDR_AUX_NODE).toNat = ADDR_AUX_NODE := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s', hloop, hpc', ht3', ht5', ht6', hreg', hcopied, hframe⟩ :=
    steps_copy_bytes_loop hcodeLoop 16 (by omega) s2 rfl hs2_t6
      (by rw [hs2_t3]; omega)
      (by rw [hs2_t5, haux_to]; omega)
      (Or.inr (by rw [hs2_t3, hs2_t5, haux_to]; omega))
  have hbytesAux : BytesAt s' (BitVec.ofNat 64 ADDR_AUX_NODE) sib := by
    intro i hi
    have hc := hcopied i hi
    rw [hs2_t5, hs2_t3] at hc
    rw [hc]; simp only [s2, getByte_setPC, getByte_setReg]; exact hsib i hi
  have hframe' : ∀ a : Word, (a.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ a.toNat) →
      s'.getByte a = s.getByte a := by
    intro a ha
    have hf := hframe a (by rw [hs2_t5, haux_to]; exact ha)
    rw [hf]; simp only [s2, getByte_setPC, getByte_setReg]
  refine ⟨s', Steps.of_eq (Steps.trans st0 (Steps.trans st1 hloop)) (by omega) (by omega),
    by rw [hpc', add_word_const], by rw [ht3', hs2_t3],
    by rw [ht5', hs2_t5]; decide, ht6', ?_,
    words16At_of_bytesAt (by decide) (by decide) hbytesAux, hframe', ?_⟩
  · intro r ha4 ht3 ht5 ht6
    rw [hreg' r ha4 ht3 ht5 ht6]
    simp only [s2, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6), getReg_setReg_ne _ _ _ _ (Ne.symm ht5)]
  · intro wa hwa hrng hout
    apply getMem_eq_of_getByte_eq hwa hrng
    intro k hk
    have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hframe' (wa + BitVec.ofNat 64 k) (by rw [hto]; omega)

/-- Common 18-insn even/odd child arrangement shared by `procXmssClimb` and `procForsClimb`. -/
def climbArrangeCode : List (BitVec 32) :=
  [ bne  t5 zero 40#13,
    ld   t6 gp 0x1A0#12, sd gp t6 16#12, ld t6 gp 0x1A8#12, sd gp t6 24#12,
    ld   t6 gp 0x1E0#12, sd gp t6 32#12, ld t6 gp 0x1E8#12, sd gp t6 40#12,
    j    36#21,
    ld   t6 gp 0x1E0#12, sd gp t6 16#12, ld t6 gp 0x1E8#12, sd gp t6 24#12,
    ld   t6 gp 0x1A0#12, sd gp t6 32#12, ld t6 gp 0x1A8#12, sd gp t6 40#12 ]

theorem steps_climb_arrange {image : Image} {base : Word}
    (hcode : CodeAt image base climbArrangeCode)
    (s : MachineState) (idx : Nat) (node sib : Bytes 16)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ht5 : s.getReg t5 = BitVec.ofNat 64 (idx % 2))
    (hnode : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) node)
    (hsib : Words16At s (BitVec.ofNat 64 ADDR_AUX_NODE) sib) :
    ∃ c s', c ≤ 10 ∧ Steps image s c c s' ∧
      s'.pc = base + 72#64 ∧
      (∀ r, r ≠ t6 → s'.getReg r = s.getReg r) ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) (if idx % 2 == 0 then node else sib) ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) (if idx % 2 == 0 then sib else node) ∧
      (∀ wa : Word,
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) →
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) →
        wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
        s'.getMem wa = s.getMem wa) := by
  have hC0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
  have hC1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
  have hA0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1E0#12 = BitVec.ofNat 64 ADDR_AUX_NODE := by decide
  have hA1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1E8#12 = BitVec.ofNat 64 ADDR_AUX_NODE + 8#64 := by decide
  have hI16 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by decide
  have hI24 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by decide
  have hI32 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by decide
  have hI40 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by decide
  have hI16_8 : BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by decide
  have hI32_8 : BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by decide
  by_cases heven : idx % 2 = 0
  · have hbeq : (idx % 2 == 0) = true := beq_iff_eq.mpr heven
    have ht5z : s.getReg t5 = s.getReg zero := by rw [ht5, heven, getReg_zero]
    have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
      (step_bne_not_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_bne _ _ _ (by decide)) (by simpa using hpc)) ht5z).of_state_eq
        (by rw [hpc])
    have hcodeE1 : CodeAt image (base + 4#64) [ld t6 gp 0x1A0#12, sd gp t6 16#12, ld t6 gp 0x1A8#12, sd gp t6 24#12] := by
      have h := codeAt_slice (pre := climbArrangeCode.take 1)
        (mid := [ld t6 gp 0x1A0#12, sd gp t6 16#12, ld t6 gp 0x1A8#12, sd gp t6 24#12])
        (post := climbArrangeCode.drop 5) (by simpa [climbArrangeCode] using hcode)
      simpa [climbArrangeCode] using h
    obtain ⟨s5, hE1, hpc5, hreg5, hm5_0, hm5_1, hmem5⟩ :=
      steps_copy16_gp (r := t6) (by decide) hcodeE1 (s.setPC (base + 4#64)) rfl (by rw [getReg_setPC, hgp])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcodeE2 : CodeAt image (base + 20#64) [ld t6 gp 0x1E0#12, sd gp t6 32#12, ld t6 gp 0x1E8#12, sd gp t6 40#12] := by
      have h := codeAt_slice (pre := climbArrangeCode.take 5)
        (mid := [ld t6 gp 0x1E0#12, sd gp t6 32#12, ld t6 gp 0x1E8#12, sd gp t6 40#12])
        (post := climbArrangeCode.drop 9) (by simpa [climbArrangeCode] using hcode)
      simpa [climbArrangeCode] using h
    obtain ⟨s9, hE2, hpc9, hreg9, hm9_0, hm9_1, hmem9⟩ :=
      steps_copy16_gp (r := t6) (by decide) hcodeE2 s5 (by rw [hpc5, add_word_const])
        (by rw [hreg5 gp (by decide), getReg_setPC, hgp])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hse36 : signExtend21 36#21 = 36#64 := signExtend21_val (by omega)
    have hpc9' : s9.pc = base + 36#64 := by rw [hpc9, add_word_const]
    have st9 : Steps image s9 1 1 (s9.setPC (base + 72#64)) :=
      (step_jal (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_jal _ _ (by decide)) (by simpa using hpc9'))).of_state_eq
        (by rw [setReg_zero, hpc9', hse36, add_word_const])
    refine ⟨10, s9.setPC (base + 72#64), by omega,
      Steps.of_eq (Steps.trans st0 (Steps.trans hE1 (Steps.trans hE2 st9))) (by omega) (by omega),
      rfl, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [getReg_setPC, hreg9 r hr, hreg5 r hr, getReg_setPC]
    · rw [hbeq, if_pos rfl]; constructor
      · rw [getMem_setPC, hmem9 _ (by rw [hI32]; decide) (by rw [hI40]; decide), ← hI16, hm5_0, hC0, getMem_setPC, hnode.1]
      · rw [getMem_setPC, hI16_8, hmem9 _ (by rw [hI32]; decide) (by rw [hI40]; decide), ← hI24, hm5_1, hC1, getMem_setPC, hnode.2]
    · rw [hbeq, if_pos rfl]; constructor
      · rw [getMem_setPC, ← hI32, hm9_0, hmem5 _ (by rw [hA0, hI16]; decide) (by rw [hA0, hI24]; decide), hA0, getMem_setPC, hsib.1]
      · rw [getMem_setPC, hI32_8, ← hI40, hm9_1, hmem5 _ (by rw [hA1, hI16]; decide) (by rw [hA1, hI24]; decide), hA1, getMem_setPC, hsib.2]
    · intro wa h16 h24 h32 h40
      rw [getMem_setPC, hmem9 wa (by rwa [hI32]) (by rwa [hI40]), hmem5 wa (by rwa [hI16]) (by rwa [hI24]), getMem_setPC]
  · have hodd : idx % 2 = 1 := by omega
    have hbeq : (idx % 2 == 0) = false := beq_false_of_ne heven
    have ht5nz : s.getReg t5 ≠ s.getReg zero := by rw [ht5, hodd, getReg_zero]; decide
    have hse40 : signExtend13 40#13 = 40#64 := signExtend13_val (by omega)
    have st0 : Steps image s 1 1 (s.setPC (base + 40#64)) :=
      (step_bne_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_bne _ _ _ (by decide)) (by simpa using hpc)) ht5nz).of_state_eq
        (by rw [hpc, hse40])
    have hcodeO1 : CodeAt image (base + 40#64) [ld t6 gp 0x1E0#12, sd gp t6 16#12, ld t6 gp 0x1E8#12, sd gp t6 24#12] := by
      have h := codeAt_slice (pre := climbArrangeCode.take 10)
        (mid := [ld t6 gp 0x1E0#12, sd gp t6 16#12, ld t6 gp 0x1E8#12, sd gp t6 24#12])
        (post := climbArrangeCode.drop 14) (by simpa [climbArrangeCode] using hcode)
      simpa [climbArrangeCode] using h
    obtain ⟨s14, hO1, hpc14, hreg14, hm14_0, hm14_1, hmem14⟩ :=
      steps_copy16_gp (r := t6) (by decide) hcodeO1 (s.setPC (base + 40#64)) rfl (by rw [getReg_setPC, hgp])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcodeO2 : CodeAt image (base + 56#64) [ld t6 gp 0x1A0#12, sd gp t6 32#12, ld t6 gp 0x1A8#12, sd gp t6 40#12] := by
      have h := codeAt_slice (pre := climbArrangeCode.take 14)
        (mid := [ld t6 gp 0x1A0#12, sd gp t6 32#12, ld t6 gp 0x1A8#12, sd gp t6 40#12])
        (post := []) (by simpa [climbArrangeCode] using hcode)
      simpa [climbArrangeCode] using h
    obtain ⟨s18, hO2, hpc18, hreg18, hm18_0, hm18_1, hmem18⟩ :=
      steps_copy16_gp (r := t6) (by decide) hcodeO2 s14 (by rw [hpc14, add_word_const])
        (by rw [hreg14 gp (by decide), getReg_setPC, hgp])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨9, s18, by omega,
      Steps.of_eq (Steps.trans st0 (Steps.trans hO1 hO2)) (by omega) (by omega),
      by rw [hpc18, add_word_const], ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hreg18 r hr, hreg14 r hr, getReg_setPC]
    · rw [hbeq]; simp only [Bool.false_eq_true, ite_false]; constructor
      · rw [hmem18 _ (by rw [hI32]; decide) (by rw [hI40]; decide), ← hI16, hm14_0, hA0, getMem_setPC, hsib.1]
      · rw [hI16_8, hmem18 _ (by rw [hI32]; decide) (by rw [hI40]; decide), ← hI24, hm14_1, hA1, getMem_setPC, hsib.2]
    · rw [hbeq]; simp only [Bool.false_eq_true, ite_false]; constructor
      · rw [← hI32, hm18_0, hmem14 _ (by rw [hC0, hI16]; decide) (by rw [hC0, hI24]; decide), hC0, getMem_setPC, hnode.1]
      · rw [hI32_8, ← hI40, hm18_1, hmem14 _ (by rw [hC1, hI16]; decide) (by rw [hC1, hI24]; decide), hC1, getMem_setPC, hnode.2]
    · intro wa h16 h24 h32 h40
      rw [hmem18 wa (by rwa [hI32]) (by rwa [hI40]), hmem14 wa (by rwa [hI16]) (by rwa [hI24]), getMem_setPC]

/-! ### 9. Postcondition and verified specs for `procXmssClimb` and `procForsClimb` -/

/-- Shared postcondition for `procXmssClimb` and `procForsClimb`: preserves `gp, sp, ra, s0..s11,
`a3, a5..a7`, stores the recovered root into `CUR_NODE`, and preserves all aligned words outside
`{HASH_IN[0..64), HASH_OUT[0..32), CUR_NODE[0..16), AUX_NODE[0..16)}` (notably preserving
`DIGEST`, `FORS_ROOTS`, `WOTS_PK`, `WOTS_DIGITS`, and all input bytes `< 0x2000`). -/
def PostClimb (s s' : MachineState) (y : Bytes 16) : Prop :=
  s'.pc = s.getReg ra ∧
  (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a4 →
        r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
        s'.getReg r = s.getReg r) ∧
  Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) y ∧
  (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
    (wa.toNat < ADDR_HASH_IN ∨
     (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
     (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_CUR_NODE) ∨
     (ADDR_CUR_NODE + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_AUX_NODE) ∨
     ADDR_AUX_NODE + 16 ≤ wa.toNat) →
    s'.getMem wa = s.getMem wa)

private theorem exec_procXmssClimb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base procXmssClimb)
    (layer : Fin 5) (treeIdx : Nat)
    (s0 : MachineState) (hra : (s0.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat)) (maxRestCyc : Nat) :
    ∀ (m : Nat) (height idx : Nat) (curNode : Bytes 16)
      (auth : Fin (m + 1) → Bytes 16) (authPtr : Word) (fuel : Nat) (s : MachineState),
      height + (m + 1) < 2 ^ 16 →
      idx < 2 ^ 16 →
      authPtr.toNat + 16 * (m + 1) ≤ ADDR_HASH_IN →
      1 + 125 * (m + 1) ≤ fuel →
      s.pc = base + 32#64 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg t1 = BitVec.ofNat 64 (m + 1) →
      s.getReg t2 = BitVec.ofNat 64 height →
      s.getReg t3 = authPtr →
      s.getReg t4 = BitVec.ofNat 64 idx →
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a4 →
            r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
            s.getReg r = s0.getReg r) →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) curNode →
      (∀ j : Fin (m + 1), BytesAt s (authPtr + BitVec.ofNat 64 (16 * j.val)) (auth j)) →
      (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
        (wa.toNat < ADDR_HASH_IN ∨
         (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
         (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_CUR_NODE) ∨
         (ADDR_CUR_NODE + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_AUX_NODE) ∨
         ADDR_AUX_NODE + 16 ≤ wa.toNat) →
        s.getMem wa = s0.getMem wa) →
      (∀ s' y fuel', fuel - (1 + 125 * (m + 1)) ≤ fuel' → PostClimb s0 s' y →
        ExecMatches image fuel' s' (cont y) maxRestCyc) →
      ExecMatches image fuel s
        (xmssClimbAux layer treeIdx (m + 1) height idx curNode auth >>= fun y =>
          (fun p => (p.1, (m + 1) + p.2)) <$> cont y)
        (1 + 254 * (m + 1) + maxRestCyc) := by
  intro m
  induction m with
  | zero =>
      intro height idx curNode auth authPtr fuel s hh hidx hptr hfuel hpc hgp ht1 ht2 ht3 ht4
        hregs hw0 hz6 hz7 hcur hauth hmem hcont
      have hcodeAux : CodeAt image (base + 32#64) copy16ToAuxCode := by
        have h := codeAt_slice (pre := procXmssClimb.take 8) (mid := copy16ToAuxCode)
          (post := procXmssClimb.drop 16) (by simpa [procXmssClimb, copy16ToAuxCode, copyBytesLoopCode, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hsib0 : BytesAt s (s.getReg t3) (auth ⟨0, by omega⟩) := by
        rw [ht3]; simpa using hauth ⟨0, by omega⟩
      have hAUX_ge : ADDR_HASH_IN ≤ ADDR_AUX_NODE := by decide
      obtain ⟨s16, hAux, hpc16, ht3_16, _, _, hreg16, hsib16, _, hmem16⟩ :=
        steps_copy16_to_aux hcodeAux s (auth ⟨0, by omega⟩) hpc hgp (by rw [ht3]; omega) hsib0
      have hpc16' : s16.pc = base + 64#64 := by rw [hpc16, add_word_const]
      have hs16_gp : s16.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg16 gp (by decide) (by decide) (by decide) (by decide), hgp]
      have hs16_t4 : s16.getReg t4 = BitVec.ofNat 64 idx := by rw [hreg16 t4 (by decide) (by decide) (by decide) (by decide), ht4]
      have hs16_t2 : s16.getReg t2 = BitVec.ofNat 64 height := by rw [hreg16 t2 (by decide) (by decide) (by decide) (by decide), ht2]
      have hs16_t1 : s16.getReg t1 = 1#64 := by rw [hreg16 t1 (by decide) (by decide) (by decide) (by decide), ht1]
      -- insns 16..20: andi t5 t4 1; srli t4 t4 1; slli t6 t4 16; or t6 t2 t6; sd gp t6 8
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      let w1 := addrHdrW1 (addr16 height) (addr16 (idx / 2)) 0#16 0#16
      let s17 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setPC (base + 68#64)
      have st16 : Steps image s16 1 1 s17 :=
        (step_andi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_andi ..) (by simpa using hpc16'))).of_state_eq
          (by rw [hs16_t4, and_one_eq_mod2, hpc16', add_word_const])
      let p18 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setReg t4 (BitVec.ofNat 64 (idx / 2))
      have st17 : Steps image s17 1 1 (p18.setPC (base + 72#64)) :=
        (step_srli (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_srli ..) rfl)).of_state_eq
          (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs16_t4,
                ushiftRight_one_eq_div2 (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p19 := p18.setReg t6 ((BitVec.ofNat 64 (idx / 2)) <<< (16#6 : BitVec 6).toNat)
      have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p19.setPC (base + 76#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p18, p19]; rw [getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p20 := p19.setReg t6 w1
      have st19 : Steps image (p19.setPC (base + 76#64)) 1 1 (p20.setPC (base + 80#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p19, p20, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_t2, getReg_setReg_eq (by decide),
                addrHdrW1_xmssNode_eq (by omega) (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s21 := (p20.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) w1).setPC (base + 84#64)
      have hp20_gp : p20.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [p20, p19, p18]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_gp]
      have st20 : Steps image (p20.setPC (base + 80#64)) 1 1 s21 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 20) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, hp20_gp, haddr8]; decide)).of_state_eq
          (by rw [getReg_setPC, hp20_gp, haddr8, getReg_setPC]
              simp only [p20, s21]; rw [getReg_setReg_eq (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      -- insns 21..38: climbArrangeCode
      have hcodeArr : CodeAt image (base + 84#64) climbArrangeCode := by
        have h := codeAt_slice (pre := procXmssClimb.take 21) (mid := climbArrangeCode)
          (post := procXmssClimb.drop 39) (by simpa [procXmssClimb, climbArrangeCode, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hs21_gp : s21.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s21, getReg_setPC, getReg_setMem, hp20_gp]
      have hs21_t5 : s21.getReg t5 = BitVec.ofNat 64 (idx % 2) := by
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs21_cur : Words16At s21 (BitVec.ofNat 64 ADDR_CUR_NODE) curNode := by
        constructor
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.1]
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.2]
      have hs21_aux : Words16At s21 (BitVec.ofNat 64 ADDR_AUX_NODE) (auth ⟨0, by omega⟩) := by
        constructor
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.1
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.2
      obtain ⟨cArr, s39, hcArr, hArr, hpc39, hreg39, hleft39, hright39, hmem39⟩ :=
        steps_climb_arrange hcodeArr s21 idx curNode (auth ⟨0, by omega⟩) rfl hs21_gp hs21_t5 hs21_cur hs21_aux
      have hpre39 : Steps image s (98 + 5 + cArr) (98 + 5 + cArr) s39 :=
        Steps.of_eq (Steps.trans hAux (Steps.trans st16 (Steps.trans st17 (Steps.trans st18 (Steps.trans st19 (Steps.trans st20 hArr))))))
          (by omega) (by omega)
      -- insns 39..43: hashScratch 0 64 0x180
      have hcodeH : CodeAt image (base + 156#64) (hashScratch 0#12 64#12 0x1A0#12) := by
        have h := codeAt_slice (pre := procXmssClimb.take 39) (mid := hashScratch 0#12 64#12 0x1A0#12)
          (post := procXmssClimb.drop 44) (by simpa [procXmssClimb, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hpc39' : s39.pc = base + 156#64 := by rw [hpc39, add_word_const]
      have hs39_gp : s39.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg39 gp (by decide), hs21_gp]
      let leftNode := if idx % 2 == 0 then curNode else auth ⟨0, by omega⟩
      let rightNode := if idx % 2 == 0 then auth ⟨0, by omega⟩ else curNode
      let q := qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) leftNode rightNode
      have hspec_eq :
          (xmssClimbAux layer treeIdx 1 height idx curNode auth >>= fun y =>
            (fun p => (p.1, 1 + p.2)) <$> cont y) =
          ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, q.blocks + p.2)) <$> cont (trunc128 ans)) := by
        cases hbit : (idx % 2 == 0)
        · have hqe : q = qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) (auth ⟨0, by omega⟩) curNode := by
            simp only [q, leftNode, rightNode, hbit, Bool.false_eq_true, ite_false]
          rw [hqe]
          simp only [xmssClimbAux, hbit, Bool.false_eq_true, ite_false, blocks_qXmssNode, hashXmssNode, bind_pure, bind_map_left]
        · have hqe : q = qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) curNode (auth ⟨0, by omega⟩) := by
            simp only [q, leftNode, rightNode, hbit, ite_true]
          rw [hqe]
          simp only [xmssClimbAux, hbit, ite_true, blocks_qXmssNode, hashXmssNode, bind_pure, bind_map_left]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : q.blocks = 1 := blocks_qXmssNode ..
      refine ((ExecMatches.of_steps (by omega : 98 + 5 + cArr ≤ fuel) hpre39
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * q.blocks + (4 + maxRestCyc))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s39.setReg a0 (s39.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s39.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 156#64 + 16#64)) = q := by
        apply hashInput_qXmssNode
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs39_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hw0]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, getMem_setPC, getMem_setMem_eq]; rfl
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hleft39.1
          · simp only [getMem_setPC, getMem_setReg]; exact hleft39.2
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hright39.1
          · simp only [getMem_setPC, getMem_setReg]; exact hright39.2
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz6]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH hpc39'
        (by rw [hs39_gp]; decide) (by decide) (by rw [hs39_gp]; decide)
        (by rw [hs39_gp]; decide) (by rw [hs39_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s39.setReg a0 (s39.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s39.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 156#64 + 16#64)
      set s44 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs39_gp]; decide
      have hs44_pc : s44.pc = base + 176#64 := by
        simp only [s44, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs44_gp : s44.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s44, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs39_gp]
      have hs44_out : Words16At s44 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
      let s48 := s44
      have hC : Steps image s44 0 0 s48 := Steps.refl _
      have hpc48 : s48.pc = base + 176#64 := hs44_pc
      have hreg48 : ∀ r, r ≠ t6 → s48.getReg r = s44.getReg r := fun _ _ => rfl
      have hmem48 : ∀ wa : Word, wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 →
          wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 → s48.getMem wa = s44.getMem wa :=
        fun _ _ _ => rfl
      have hpc48' : s48.pc = base + 176#64 := hpc48
      have hs48_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t6 → s48.getReg r = s39.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht6'
        rw [hreg48 r ht6']; simp only [s44, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
      have hs48_t1 : s48.getReg t1 = 1#64 := by
        rw [hs48_keep t1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hreg39 t1 (by decide)]; simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t1]
      -- insns 48..51: addi t2 t2 1; addi t1 t1 -1; bne t1 zero -168 (not taken); ret
      let s49 := (s48.setReg t2 (s48.getReg t2 + 1#64)).setPC (base + 180#64)
      have st48 : Steps image s48 1 1 s49 :=
        (step_addi (codeAt_fetch_at hcode (i := 44) (by rfl) (decode_addi ..) (by simpa using hpc48'))).of_state_eq
          (by rw [signExtend12_one, hpc48', add_word_const])
      let s50 := ((s48.setReg t2 (s48.getReg t2 + 1#64)).setReg t1 0#64).setPC (base + 184#64)
      have st49 : Steps image s49 1 1 s50 :=
        (step_addi (codeAt_fetch_at hcode (i := 45) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by simp only [s49, s50, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs48_t1,
                signExtend12_neg1, show (1#64 : Word) + (-1#64) = 0#64 by decide,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s51 := ((s48.setReg t2 (s48.getReg t2 + 1#64)).setReg t1 0#64).setPC (base + 188#64)
      have st50 : Steps image s50 1 1 s51 :=
        (step_bne_not_taken (codeAt_fetch_at hcode (i := 46) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s50, getReg_setPC, getReg_zero]; rw [getReg_setReg_eq (by decide)])).of_state_eq
          (by simp only [s50, s51, pc_setPC', setPC_setPC, add_word_const])
      have hs51_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a4 →
            r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
            s51.getReg r = s0.getReg r := by
        intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        simp only [s51, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hs48_keep r ha0 ha1 ha2 ht0' ht6', hreg39 r ht6']
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ht6'),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht4'), getReg_setReg_ne _ _ _ _ (Ne.symm ht5'),
          hreg16 r ha4 ht3' ht5' ht6', hregs r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6']
      have st51 : Steps image s51 1 1 (s51.setPC (s0.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 47) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, hs51_other ra (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                mask_even_word _ hra])
      have htail : Steps image s44 4 4 (s51.setPC (s0.getReg ra)) :=
        Steps.of_eq (Steps.trans hC (Steps.trans st48 (Steps.trans st49 (Steps.trans st50 st51)))) (by omega) (by omega)
      refine ExecMatches.of_steps (by omega : 4 ≤ fuel - (98 + 5 + cArr) - 5) htail
        (hcont (s51.setPC (s0.getReg ra)) (trunc128 ans) (fuel - (98 + 5 + cArr) - 5 - 4) (by omega) ?_)
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        rw [getReg_setPC]; exact hs51_other r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
      · constructor
        · have hA0 : BitVec.ofNat 64 ADDR_CUR_NODE = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          simp only [s51, getMem_setPC, getMem_setReg]; exact hs44_out.1
        · have hA1 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          simp only [s51, getMem_setPC, getMem_setReg]; exact hs44_out.2
      · intro wa hwa hrng hout
        have hneC0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by intro h; subst h; revert hout; decide
        have hneC1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by intro h; subst h; revert hout; decide
        have houtO : wa.toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have houtA : wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have hne16 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by intro h; subst h; revert hout; decide
        have hne24 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by intro h; subst h; revert hout; decide
        have hne32 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by intro h; subst h; revert hout; decide
        have hne40 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by intro h; subst h; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by intro h; subst h; revert hout; decide
        simp only [s51, getMem_setPC, getMem_setReg]
        rw [hmem48 wa hneC0 hneC1]; simp only [s44]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem39 wa hne16 hne24 hne32 hne40]
        simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 wa hwa hrng houtA, hmem wa hwa hrng hout]
  | succ m' ih =>
      intro height idx curNode auth authPtr fuel s hh hidx hptr hfuel hpc hgp ht1 ht2 ht3 ht4
        hregs hw0 hz6 hz7 hcur hauth hmem hcont
      have hcodeAux : CodeAt image (base + 32#64) copy16ToAuxCode := by
        have h := codeAt_slice (pre := procXmssClimb.take 8) (mid := copy16ToAuxCode)
          (post := procXmssClimb.drop 16) (by simpa [procXmssClimb, copy16ToAuxCode, copyBytesLoopCode, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hsib0 : BytesAt s (s.getReg t3) (auth ⟨0, by omega⟩) := by
        rw [ht3]; simpa using hauth ⟨0, by omega⟩
      have hAUX_ge : ADDR_HASH_IN ≤ ADDR_AUX_NODE := by decide
      obtain ⟨s16, hAux, hpc16, ht3_16, _, _, hreg16, hsib16, hbytes16, hmem16⟩ :=
        steps_copy16_to_aux hcodeAux s (auth ⟨0, by omega⟩) hpc hgp (by rw [ht3]; omega) hsib0
      have hpc16' : s16.pc = base + 64#64 := by rw [hpc16, add_word_const]
      have hs16_gp : s16.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg16 gp (by decide) (by decide) (by decide) (by decide), hgp]
      have hs16_t4 : s16.getReg t4 = BitVec.ofNat 64 idx := by rw [hreg16 t4 (by decide) (by decide) (by decide) (by decide), ht4]
      have hs16_t2 : s16.getReg t2 = BitVec.ofNat 64 height := by rw [hreg16 t2 (by decide) (by decide) (by decide) (by decide), ht2]
      have hs16_t1 : s16.getReg t1 = BitVec.ofNat 64 (m' + 2) := by rw [hreg16 t1 (by decide) (by decide) (by decide) (by decide), ht1]
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      let w1 := addrHdrW1 (addr16 height) (addr16 (idx / 2)) 0#16 0#16
      let s17 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setPC (base + 68#64)
      have st16 : Steps image s16 1 1 s17 :=
        (step_andi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_andi ..) (by simpa using hpc16'))).of_state_eq
          (by rw [hs16_t4, and_one_eq_mod2, hpc16', add_word_const])
      let p18 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setReg t4 (BitVec.ofNat 64 (idx / 2))
      have st17 : Steps image s17 1 1 (p18.setPC (base + 72#64)) :=
        (step_srli (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_srli ..) rfl)).of_state_eq
          (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs16_t4,
                ushiftRight_one_eq_div2 (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p19 := p18.setReg t6 ((BitVec.ofNat 64 (idx / 2)) <<< (16#6 : BitVec 6).toNat)
      have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p19.setPC (base + 76#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p18, p19]; rw [getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p20 := p19.setReg t6 w1
      have st19 : Steps image (p19.setPC (base + 76#64)) 1 1 (p20.setPC (base + 80#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p19, p20, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_t2, getReg_setReg_eq (by decide),
                addrHdrW1_xmssNode_eq (by omega) (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s21 := (p20.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) w1).setPC (base + 84#64)
      have hp20_gp : p20.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [p20, p19, p18]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_gp]
      have st20 : Steps image (p20.setPC (base + 80#64)) 1 1 s21 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 20) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, hp20_gp, haddr8]; decide)).of_state_eq
          (by rw [getReg_setPC, hp20_gp, haddr8, getReg_setPC]
              simp only [p20, s21]; rw [getReg_setReg_eq (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have hcodeArr : CodeAt image (base + 84#64) climbArrangeCode := by
        have h := codeAt_slice (pre := procXmssClimb.take 21) (mid := climbArrangeCode)
          (post := procXmssClimb.drop 39) (by simpa [procXmssClimb, climbArrangeCode, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hs21_gp : s21.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s21, getReg_setPC, getReg_setMem, hp20_gp]
      have hs21_t5 : s21.getReg t5 = BitVec.ofNat 64 (idx % 2) := by
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs21_cur : Words16At s21 (BitVec.ofNat 64 ADDR_CUR_NODE) curNode := by
        constructor
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.1]
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.2]
      have hs21_aux : Words16At s21 (BitVec.ofNat 64 ADDR_AUX_NODE) (auth ⟨0, by omega⟩) := by
        constructor
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.1
        · simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.2
      obtain ⟨cArr, s39, hcArr, hArr, hpc39, hreg39, hleft39, hright39, hmem39⟩ :=
        steps_climb_arrange hcodeArr s21 idx curNode (auth ⟨0, by omega⟩) rfl hs21_gp hs21_t5 hs21_cur hs21_aux
      have hpre39 : Steps image s (98 + 5 + cArr) (98 + 5 + cArr) s39 :=
        Steps.of_eq (Steps.trans hAux (Steps.trans st16 (Steps.trans st17 (Steps.trans st18 (Steps.trans st19 (Steps.trans st20 hArr))))))
          (by omega) (by omega)
      have hcodeH : CodeAt image (base + 156#64) (hashScratch 0#12 64#12 0x1A0#12) := by
        have h := codeAt_slice (pre := procXmssClimb.take 39) (mid := hashScratch 0#12 64#12 0x1A0#12)
          (post := procXmssClimb.drop 44) (by simpa [procXmssClimb, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      have hpc39' : s39.pc = base + 156#64 := by rw [hpc39, add_word_const]
      have hs39_gp : s39.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg39 gp (by decide), hs21_gp]
      let leftNode := if idx % 2 == 0 then curNode else auth ⟨0, by omega⟩
      let rightNode := if idx % 2 == 0 then auth ⟨0, by omega⟩ else curNode
      let q := qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) leftNode rightNode
      have hspec_eq :
          (xmssClimbAux layer treeIdx (m' + 1 + 1) height idx curNode auth >>= fun y =>
            (fun p => (p.1, (m' + 1 + 1) + p.2)) <$> cont y) =
          ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, q.blocks + p.2)) <$>
              (xmssClimbAux layer treeIdx (m' + 1) (height + 1) (idx / 2) (trunc128 ans) (fun j => auth j.succ) >>= fun y =>
                (fun p => (p.1, (m' + 1) + p.2)) <$> cont y)) := by
        conv_lhs => rw [xmssClimbAux]
        cases hbit : (idx % 2 == 0)
        · have hqe : q = qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) (auth ⟨0, by omega⟩) curNode := by
            simp only [q, leftNode, rightNode, hbit, Bool.false_eq_true, ite_false]
          rw [hqe]
          simp only [Bool.false_eq_true, ite_false, blocks_qXmssNode, hashXmssNode,
            bind_assoc, bind_map_left, map_bind, Functor.map_map]
          refine bind_congr fun ans => bind_congr fun y => ?_
          congr 1; funext p; ext <;> [rfl; omega]
        · have hqe : q = qXmssNode (layerByte layer) (addr48 treeIdx) (addr16 height) (addr16 (idx / 2)) curNode (auth ⟨0, by omega⟩) := by
            simp only [q, leftNode, rightNode, hbit, ite_true]
          rw [hqe]
          simp only [ite_true, blocks_qXmssNode, hashXmssNode,
            bind_assoc, bind_map_left, map_bind, Functor.map_map]
          refine bind_congr fun ans => bind_congr fun y => ?_
          congr 1; funext p; ext <;> [rfl; omega]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : q.blocks = 1 := blocks_qXmssNode ..
      refine ((ExecMatches.of_steps (by omega : 98 + 5 + cArr ≤ fuel) hpre39
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * q.blocks + (3 + (1 + 254 * (m' + 1) + maxRestCyc)))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s39.setReg a0 (s39.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s39.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 156#64 + 16#64)) = q := by
        apply hashInput_qXmssNode
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs39_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hw0]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, getMem_setPC, getMem_setMem_eq]; rfl
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hleft39.1
          · simp only [getMem_setPC, getMem_setReg]; exact hleft39.2
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hright39.1
          · simp only [getMem_setPC, getMem_setReg]; exact hright39.2
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz6]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem39 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH hpc39'
        (by rw [hs39_gp]; decide) (by decide) (by rw [hs39_gp]; decide)
        (by rw [hs39_gp]; decide) (by rw [hs39_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s39.setReg a0 (s39.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s39.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 156#64 + 16#64)
      set s44 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs39_gp]; decide
      have hs44_pc : s44.pc = base + 176#64 := by
        simp only [s44, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs44_gp : s44.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s44, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs39_gp]
      have hs44_out : Words16At s44 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
      let s48 := s44
      have hC : Steps image s44 0 0 s48 := Steps.refl _
      have hpc48 : s48.pc = base + 176#64 := hs44_pc
      have hreg48 : ∀ r, r ≠ t6 → s48.getReg r = s44.getReg r := fun _ _ => rfl
      have hmem48 : ∀ wa : Word, wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 →
          wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 → s48.getMem wa = s44.getMem wa :=
        fun _ _ _ => rfl
      have hpc48' : s48.pc = base + 176#64 := hpc48
      have hs48_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t6 → s48.getReg r = s39.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht6'
        rw [hreg48 r ht6']; simp only [s44, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
      have hs48_t1 : s48.getReg t1 = BitVec.ofNat 64 (m' + 2) := by
        rw [hs48_keep t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg39 t1 (by decide)]
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t1]
      have hs48_t2 : s48.getReg t2 = BitVec.ofNat 64 height := by
        rw [hs48_keep t2 (by decide) (by decide) (by decide) (by decide) (by decide), hreg39 t2 (by decide)]
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t2]
      have hs48_t3 : s48.getReg t3 = authPtr + 16#64 := by
        rw [hs48_keep t3 (by decide) (by decide) (by decide) (by decide) (by decide), hreg39 t3 (by decide)]
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3_16, ht3]
      have hs48_t4 : s48.getReg t4 = BitVec.ofNat 64 (idx / 2) := by
        rw [hs48_keep t4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg39 t4 (by decide)]
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_eq (by decide)]
      have hsuccH : BitVec.ofNat 64 height + 1#64 = BitVec.ofNat 64 (height + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      have hpred : BitVec.ofNat 64 (m' + 2) + (-1#64) = BitVec.ofNat 64 (m' + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#64 : Word).toNat = 2 ^ 64 - 1 by decide,
          Nat.mod_eq_of_lt (by omega : m' + 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m' + 1 < 2 ^ 64)]
        have : m' + 2 + (2 ^ 64 - 1) = (m' + 1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnz : BitVec.ofNat 64 (m' + 1) ≠ (0#64 : Word) := by
        intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      let s49 := (s48.setReg t2 (BitVec.ofNat 64 (height + 1))).setPC (base + 180#64)
      have st48 : Steps image s48 1 1 s49 :=
        (step_addi (codeAt_fetch_at hcode (i := 44) (by rfl) (decode_addi ..) (by simpa using hpc48'))).of_state_eq
          (by rw [hs48_t2, signExtend12_one, hsuccH, hpc48', add_word_const])
      let s50 := ((s48.setReg t2 (BitVec.ofNat 64 (height + 1))).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 184#64)
      have st49 : Steps image s49 1 1 s50 :=
        (step_addi (codeAt_fetch_at hcode (i := 45) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by simp only [s49, s50, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs48_t1,
                signExtend12_neg1, hpred, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let sNext := ((s48.setReg t2 (BitVec.ofNat 64 (height + 1))).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 32#64)
      have st50 : Steps image s50 1 1 sNext :=
        (step_bne_taken (codeAt_fetch_at hcode (i := 46) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s50, getReg_setPC, getReg_zero]; rw [getReg_setReg_eq (by decide)]; exact hnz)).of_state_eq
          (by simp only [s50, sNext, pc_setPC', setPC_setPC, signExtend13_neg152]
              have hsub : base + 184#64 + (-152#64) = base + 32#64 := by
                simpa using add_word_sub base 184 152 (by omega)
              rw [hsub])
      have hloopStep : Steps image s44 3 3 sNext :=
        Steps.of_eq (Steps.trans hC (Steps.trans st48 (Steps.trans st49 st50))) (by omega) (by omega)
      have hmem_frame : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_HASH_IN ∨
           (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
           (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_CUR_NODE) ∨
           (ADDR_CUR_NODE + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_AUX_NODE) ∨
           ADDR_AUX_NODE + 16 ≤ wa.toNat) →
          sNext.getMem wa = s.getMem wa := by
        intro wa hwa hrng hout
        have hneC0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by intro h; subst h; revert hout; decide
        have hneC1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by intro h; subst h; revert hout; decide
        have houtO : wa.toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have houtA : wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have hne16 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by intro h; subst h; revert hout; decide
        have hne24 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by intro h; subst h; revert hout; decide
        have hne32 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by intro h; subst h; revert hout; decide
        have hne40 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by intro h; subst h; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by intro h; subst h; revert hout; decide
        simp only [sNext, getMem_setPC, getMem_setReg]
        rw [hmem48 wa hneC0 hneC1]; simp only [s44]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem39 wa hne16 hne24 hne32 hne40]
        simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 wa hwa hrng houtA]
      have hmem_in_keep : ∀ off : Nat, off = 0 ∨ off = 48 ∨ off = 56 →
          sNext.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) = s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) := by
        intro off hoff
        have hneC0 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by rcases hoff with rfl | rfl | rfl <;> decide
        have hneC1 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by rcases hoff with rfl | rfl | rfl <;> decide
        have houtO : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat := by rcases hoff with rfl | rfl | rfl <;> decide
        have houtA : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat := by rcases hoff with rfl | rfl | rfl <;> decide
        have hwa : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat % 8 = 0 := by rcases hoff with rfl | rfl | rfl <;> decide
        have hrng : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat + 8 ≤ MEMORY_BYTES := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne16 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne24 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne32 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne40 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne8 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by rcases hoff with rfl | rfl | rfl <;> decide
        simp only [sNext, getMem_setPC, getMem_setReg]
        rw [hmem48 _ hneC0 hneC1]; simp only [s44]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem39 _ hne16 hne24 hne32 hne40]
        simp only [s21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 _ hwa hrng houtA]
      have hptr' : (authPtr + 16#64).toNat + 16 * (m' + 1) ≤ ADDR_HASH_IN := by
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine ExecMatches.of_steps (by omega : 3 ≤ fuel - (98 + 5 + cArr) - 5) hloopStep ?_
      refine ih (height + 1) (idx / 2) (trunc128 ans) (fun j => auth j.succ) (authPtr + 16#64)
        (fuel - (98 + 5 + cArr) - 5 - 3) sNext (by omega) (by omega) hptr' (by omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hs48_keep gp (by decide) (by decide) (by decide) (by decide) (by decide), hs39_gp]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs48_t3]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs48_t4]
      · intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        simp only [sNext, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hs48_keep r ha0 ha1 ha2 ht0' ht6', hreg39 r ht6']
        simp only [s21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ht6'),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht4'), getReg_setReg_ne _ _ _ _ (Ne.symm ht5'),
          hreg16 r ha4 ht3' ht5' ht6', hregs r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6']
      · simpa using (hmem_in_keep 0 (Or.inl rfl)).trans (by simpa using hw0)
      · exact (hmem_in_keep 48 (Or.inr (Or.inl rfl))).trans hz6
      · exact (hmem_in_keep 56 (Or.inr (Or.inr rfl))).trans hz7
      · constructor
        · have hA0 : BitVec.ofNat 64 ADDR_CUR_NODE = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; exact hs44_out.1
        · have hA1 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; exact hs44_out.2
      · intro j i hi
        have haddr : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j.val) + BitVec.ofNat 64 i =
            authPtr + BitVec.ofNat 64 (16 * j.succ.val) + BitVec.ofNat 64 i := by
          have h1 : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j.val) =
              authPtr + BitVec.ofNat 64 (16 * j.succ.val) := by
            rw [add_word_const]
            exact congrArg (authPtr + ·) (congrArg (BitVec.ofNat 64) (by simp [Fin.val_succ]; omega))
          rw [h1]
        rw [haddr]
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
        have hlt : (authPtr + BitVec.ofNat 64 (16 * j.succ.val) + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          have hj : j.succ.val < m' + 2 := j.succ.isLt
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt hlt (fun wa hwa hltw => hmem_frame wa hwa (by omega) (Or.inl hltw))]
        exact hauth j.succ i hi
      · intro wa hwa hrng hout
        exact (hmem_frame wa hwa hrng hout).trans (hmem wa hwa hrng hout)
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost

theorem exec_procXmssClimb {image : Image} {base : Word}
    (hcode : CodeAt image base procXmssClimb)
    (layer : Fin 5) (treeIdx h leafIdx : Nat) (leaf : Bytes 16)
    (auth : Fin h → Bytes 16) (authPtr : Word)
    (hh : h < 2 ^ 15) (hleaf : leafIdx < 2 ^ 16)
    (hptr : authPtr.toNat + 16 * h ≤ ADDR_HASH_IN)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 9 + 125 * h ≤ fuel)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 h)
    (ha1 : s.getReg a1 = addrHdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx))
    (ha2 : s.getReg a2 = BitVec.ofNat 64 leafIdx)
    (ha3 : s.getReg a3 = authPtr)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) leaf)
    (hauth : ∀ j : Fin h, BytesAt s (authPtr + BitVec.ofNat 64 (16 * j.val)) (auth j))
    (hra : (s.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ s' y fuel', fuel - (9 + 125 * h) ≤ fuel' → PostClimb s s' y →
      ExecMatches image fuel' s' (cont y) maxRestCyc) :
    ExecMatches image fuel s
      (xmssClimb layer treeIdx h leafIdx leaf auth >>= fun y =>
        (fun p => (p.1, h + p.2)) <$> cont y)
      (9 + 254 * h + maxRestCyc) := by
  cases h with
  | zero =>
      have hse204 : signExtend13 188#13 = 188#64 := signExtend13_val (by omega)
      have st0 : Steps image s 1 1 (s.setPC (base + 188#64)) :=
        (step_beq_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
          (by rw [ha0, getReg_zero])).of_state_eq (by rw [hpc, hse204])
      have st51 : Steps image (s.setPC (base + 188#64)) 1 1 (s.setPC (s.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 47) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, getReg_setPC, mask_even_word _ hra, setPC_setPC])
      have h2 : Steps image s 2 2 (s.setPC (s.getReg ra)) :=
        Steps.of_eq (Steps.trans st0 st51) (by omega) (by omega)
      have hspec : (xmssClimb layer treeIdx 0 leafIdx leaf auth >>= fun y =>
          (fun p => (p.1, 0 + p.2)) <$> cont y) = cont leaf := by
        simp [xmssClimb, xmssClimbAux]
      refine ((ExecMatches.of_steps (by omega : 2 ≤ fuel) h2
        (hcont (s.setPC (s.getReg ra)) leaf (fuel - 2) (by omega)
          ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hcur, fun _ _ _ _ => rfl⟩)).of_spec_eq hspec.symm).mono_cycles (by omega)
  | succ m =>
      have hne0 : s.getReg a0 ≠ s.getReg zero := by
        rw [ha0, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
        (step_beq_not_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc)) hne0).of_state_eq
          (by rw [hpc])
      have hcodeSet : CodeAt image (base + 4#64) climbSetupCode := by
        have h := codeAt_slice (pre := procXmssClimb.take 1) (mid := climbSetupCode)
          (post := procXmssClimb.drop 8) (by simpa [procXmssClimb, climbSetupCode, hashScratch] using hcode)
        simpa [procXmssClimb] using h
      obtain ⟨s8, hSet, hpc8, ht1_8, ht2_8, ht3_8, ht4_8, hreg8, hw0_8, hz6_8, hz7_8, hmem8⟩ :=
        steps_climb_setup hcodeSet (s.setPC (base + 4#64)) rfl (by rw [getReg_setPC, hgp])
      have hpre8 : Steps image s 8 8 s8 := Steps.of_eq (Steps.trans st0 hSet) (by omega) (by omega)
      refine (ExecMatches.of_steps (by omega : 8 ≤ fuel) hpre8
        (maxCyc := 1 + 254 * (m + 1) + maxRestCyc) ?_).mono_cycles (by omega)
      refine exec_procXmssClimb_loop hcode layer treeIdx s hra cont maxRestCyc
        m 1 leafIdx leaf auth authPtr (fuel - 8) s8 (by omega) hleaf hptr (by omega)
        (by rw [hpc8, add_word_const]) (by rw [hreg8 gp (by decide) (by decide) (by decide) (by decide), getReg_setPC, hgp])
        (by rw [ht1_8, getReg_setPC, ha0]) ht2_8 (by rw [ht3_8, getReg_setPC, ha3]) (by rw [ht4_8, getReg_setPC, ha2])
        ?_ (by rw [hw0_8, getReg_setPC, ha1]) hz6_8 hz7_8 ?_ ?_ ?_ ?_
      · intro r _ _ _ _ _ ht1' ht2' ht3' ht4' _ _
        rw [hreg8 r ht1' ht2' ht3' ht4', getReg_setPC]
      · constructor
        · rw [hmem8 _ (by decide) (by decide) (by decide), getMem_setPC, hcur.1]
        · rw [hmem8 _ (by decide) (by decide) (by decide), getMem_setPC, hcur.2]
      · intro j i hi
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        have hlt : (authPtr + BitVec.ofNat 64 (16 * j.val) + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          have hj := j.isLt
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt (s1 := s8) (s2 := s) hlt (fun wa _ hltw => by
          rw [hmem8 wa (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega)
            (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega)
            (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega),
            getMem_setPC])]
        exact hauth j i hi
      · intro wa _ _ hout
        have h0 : wa ≠ BitVec.ofNat 64 ADDR_HASH_IN := by intro h; subst h; revert hout; decide
        have h48 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by intro h; subst h; revert hout; decide
        have h56 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by intro h; subst h; revert hout; decide
        rw [hmem8 wa h0 h48 h56, getMem_setPC]
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost

private theorem exec_procForsClimb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base procForsClimb)
    (pos : BitVec 44) (forsTree : Fin 8)
    (s0 : MachineState) (hra : (s0.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat)) (maxRestCyc : Nat) :
    ∀ (m : Nat) (height idx : Nat) (curNode : Bytes 16)
      (auth : Fin (m + 1) → Bytes 16) (authPtr : Word) (fuel : Nat) (s : MachineState),
      height + (m + 1) < 2 ^ 16 →
      idx < 2 ^ 16 →
      authPtr.toNat + 16 * (m + 1) ≤ ADDR_HASH_IN →
      1 + 127 * (m + 1) ≤ fuel →
      s.pc = base + 32#64 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg a5 = BitVec.ofNat 64 forsTree.val →
      s.getReg t1 = BitVec.ofNat 64 (m + 1) →
      s.getReg t2 = BitVec.ofNat 64 height →
      s.getReg t3 = authPtr →
      s.getReg t4 = BitVec.ofNat 64 idx →
      (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a4 →
            r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
            s.getReg r = s0.getReg r) →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_FORS_NODE 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) curNode →
      (∀ j : Fin (m + 1), BytesAt s (authPtr + BitVec.ofNat 64 (16 * j.val)) (auth j)) →
      (∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
        (wa.toNat < ADDR_HASH_IN ∨
         (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
         (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_CUR_NODE) ∨
         (ADDR_CUR_NODE + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_AUX_NODE) ∨
         ADDR_AUX_NODE + 16 ≤ wa.toNat) →
        s.getMem wa = s0.getMem wa) →
      (∀ s' y fuel', fuel - (1 + 127 * (m + 1)) ≤ fuel' → PostClimb s0 s' y →
        ExecMatches image fuel' s' (cont y) maxRestCyc) →
      ExecMatches image fuel s
        (forsClimbAux pos forsTree (m + 1) height idx curNode auth >>= fun y =>
          (fun p => (p.1, (m + 1) + p.2)) <$> cont y)
        (1 + 256 * (m + 1) + maxRestCyc) := by
  intro m
  induction m with
  | zero =>
      intro height idx curNode auth authPtr fuel s hh hidx hptr hfuel hpc hgp ha5 ht1 ht2 ht3 ht4
        hregs hw0 hz6 hz7 hcur hauth hmem hcont
      have hcodeAux : CodeAt image (base + 32#64) copy16ToAuxCode := by
        have h := codeAt_slice (pre := procForsClimb.take 8) (mid := copy16ToAuxCode)
          (post := procForsClimb.drop 16) (by simpa [procForsClimb, copy16ToAuxCode, copyBytesLoopCode, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hsib0 : BytesAt s (s.getReg t3) (auth ⟨0, by omega⟩) := by
        rw [ht3]; simpa using hauth ⟨0, by omega⟩
      have hAUX_ge : ADDR_HASH_IN ≤ ADDR_AUX_NODE := by decide
      obtain ⟨s16, hAux, hpc16, _, _, _, hreg16, hsib16, _, hmem16⟩ :=
        steps_copy16_to_aux hcodeAux s (auth ⟨0, by omega⟩) hpc hgp (by rw [ht3]; omega) hsib0
      have hpc16' : s16.pc = base + 64#64 := by rw [hpc16, add_word_const]
      have hs16_gp : s16.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg16 gp (by decide) (by decide) (by decide) (by decide), hgp]
      have hs16_a5 : s16.getReg a5 = BitVec.ofNat 64 forsTree.val := by rw [hreg16 a5 (by decide) (by decide) (by decide) (by decide), ha5]
      have hs16_t4 : s16.getReg t4 = BitVec.ofNat 64 idx := by rw [hreg16 t4 (by decide) (by decide) (by decide) (by decide), ht4]
      have hs16_t2 : s16.getReg t2 = BitVec.ofNat 64 height := by rw [hreg16 t2 (by decide) (by decide) (by decide) (by decide), ht2]
      have hs16_t1 : s16.getReg t1 = 1#64 := by rw [hreg16 t1 (by decide) (by decide) (by decide) (by decide), ht1]
      -- insns 16..22: andi t5 t4 1; srli t4 t4 1; slli t6 t2 16; or t6 a5 t6; slli a4 t4 32; or t6 t6 a4; sd gp t6 8
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      let w1 := addrHdrW1 (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) 0#16
      let s17 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setPC (base + 68#64)
      have st16 : Steps image s16 1 1 s17 :=
        (step_andi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_andi ..) (by simpa using hpc16'))).of_state_eq
          (by rw [hs16_t4, and_one_eq_mod2, hpc16', add_word_const])
      let p18 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setReg t4 (BitVec.ofNat 64 (idx / 2))
      have st17 : Steps image s17 1 1 (p18.setPC (base + 72#64)) :=
        (step_srli (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_srli ..) rfl)).of_state_eq
          (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs16_t4,
                ushiftRight_one_eq_div2 (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vH := (BitVec.ofNat 64 height) <<< (16#6 : BitVec 6).toNat
      let p19 := p18.setReg t6 vH
      have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p19.setPC (base + 76#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p18, p19]; rw [getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_t2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vTH := BitVec.ofNat 64 forsTree.val ||| vH
      let p20 := p19.setReg t6 vTH
      have st19 : Steps image (p19.setPC (base + 76#64)) 1 1 (p20.setPC (base + 80#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p19, p20, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_a5, getReg_setReg_eq (by decide),
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vN := (BitVec.ofNat 64 (idx / 2)) <<< (32#6 : BitVec 6).toNat
      let p21 := p20.setReg a4 vN
      have st20 : Steps image (p20.setPC (base + 80#64)) 1 1 (p21.setPC (base + 84#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 20) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p20, p21, p19, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p22 := p21.setReg t6 w1
      have st21 : Steps image (p21.setPC (base + 84#64)) 1 1 (p22.setPC (base + 88#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 21) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p21, p22, p20]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), getReg_setReg_eq (by decide)]
              have hft : forsTree.val < 2 ^ 16 := Nat.lt_trans forsTree.isLt (by decide)
              rw [show vTH ||| vN = w1 from addrHdrW1_forsNode_eq hft (by omega) (by omega),
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s23 := (p22.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) w1).setPC (base + 92#64)
      have hp22_gp : p22.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [p22, p21, p20, p19, p18]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_gp]
      have st22 : Steps image (p22.setPC (base + 88#64)) 1 1 s23 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 22) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, hp22_gp, haddr8]; decide)).of_state_eq
          (by rw [getReg_setPC, hp22_gp, haddr8, getReg_setPC]
              simp only [p22, s23]; rw [getReg_setReg_eq (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have hcodeArr : CodeAt image (base + 92#64) climbArrangeCode := by
        have h := codeAt_slice (pre := procForsClimb.take 23) (mid := climbArrangeCode)
          (post := procForsClimb.drop 41) (by simpa [procForsClimb, climbArrangeCode, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hs23_gp : s23.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s23, getReg_setPC, getReg_setMem, hp22_gp]
      have hs23_t5 : s23.getReg t5 = BitVec.ofNat 64 (idx % 2) := by
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs23_cur : Words16At s23 (BitVec.ofNat 64 ADDR_CUR_NODE) curNode := by
        constructor
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.1]
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.2]
      have hs23_aux : Words16At s23 (BitVec.ofNat 64 ADDR_AUX_NODE) (auth ⟨0, by omega⟩) := by
        constructor
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.1
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.2
      obtain ⟨cArr, s41, hcArr, hArr, hpc41, hreg41, hleft41, hright41, hmem41⟩ :=
        steps_climb_arrange hcodeArr s23 idx curNode (auth ⟨0, by omega⟩) rfl hs23_gp hs23_t5 hs23_cur hs23_aux
      have hpre41 : Steps image s (98 + 7 + cArr) (98 + 7 + cArr) s41 :=
        Steps.of_eq (Steps.trans hAux (Steps.trans st16 (Steps.trans st17 (Steps.trans st18
          (Steps.trans st19 (Steps.trans st20 (Steps.trans st21 (Steps.trans st22 hArr))))))))
          (by omega) (by omega)
      have hcodeH : CodeAt image (base + 164#64) (hashScratch 0#12 64#12 0x1A0#12) := by
        have h := codeAt_slice (pre := procForsClimb.take 41) (mid := hashScratch 0#12 64#12 0x1A0#12)
          (post := procForsClimb.drop 46) (by simpa [procForsClimb, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hpc41' : s41.pc = base + 164#64 := by rw [hpc41, add_word_const]
      have hs41_gp : s41.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg41 gp (by decide), hs23_gp]
      let leftNode := if idx % 2 == 0 then curNode else auth ⟨0, by omega⟩
      let rightNode := if idx % 2 == 0 then auth ⟨0, by omega⟩ else curNode
      let q := qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) leftNode rightNode
      have hspec_eq :
          (forsClimbAux pos forsTree 1 height idx curNode auth >>= fun y =>
            (fun p => (p.1, 1 + p.2)) <$> cont y) =
          ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, q.blocks + p.2)) <$> cont (trunc128 ans)) := by
        cases hbit : (idx % 2 == 0)
        · have hqe : q = qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) (auth ⟨0, by omega⟩) curNode := by
            simp only [q, leftNode, rightNode, hbit, Bool.false_eq_true, ite_false]
          rw [hqe]
          simp only [forsClimbAux, hbit, Bool.false_eq_true, ite_false, blocks_qForsNode, hashForsNode, bind_pure, bind_map_left]
        · have hqe : q = qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) curNode (auth ⟨0, by omega⟩) := by
            simp only [q, leftNode, rightNode, hbit, ite_true]
          rw [hqe]
          simp only [forsClimbAux, hbit, ite_true, blocks_qForsNode, hashForsNode, bind_pure, bind_map_left]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : q.blocks = 1 := blocks_qForsNode ..
      refine ((ExecMatches.of_steps (by omega : 98 + 7 + cArr ≤ fuel) hpre41
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * q.blocks + (4 + maxRestCyc))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s41.setReg a0 (s41.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s41.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 164#64 + 16#64)) = q := by
        apply hashInput_qForsNode
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs41_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hw0]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, getMem_setPC, getMem_setMem_eq]; rfl
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hleft41.1
          · simp only [getMem_setPC, getMem_setReg]; exact hleft41.2
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hright41.1
          · simp only [getMem_setPC, getMem_setReg]; exact hright41.2
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz6]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH hpc41'
        (by rw [hs41_gp]; decide) (by decide) (by rw [hs41_gp]; decide)
        (by rw [hs41_gp]; decide) (by rw [hs41_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s41.setReg a0 (s41.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s41.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 164#64 + 16#64)
      set s46 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs41_gp]; decide
      have hs46_pc : s46.pc = base + 184#64 := by
        simp only [s46, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs46_gp : s46.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s46, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs41_gp]
      have hs46_out : Words16At s46 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
      let s50 := s46
      have hC : Steps image s46 0 0 s50 := Steps.refl _
      have hpc50 : s50.pc = base + 184#64 := hs46_pc
      have hreg50 : ∀ r, r ≠ t6 → s50.getReg r = s46.getReg r := fun _ _ => rfl
      have hmem50 : ∀ wa : Word, wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 →
          wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 → s50.getMem wa = s46.getMem wa :=
        fun _ _ _ => rfl
      have hpc50' : s50.pc = base + 184#64 := hpc50
      have hs50_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t6 → s50.getReg r = s41.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht6'
        rw [hreg50 r ht6']; simp only [s46, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
      have hs50_t1 : s50.getReg t1 = 1#64 := by
        rw [hs50_keep t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 t1 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t1]
      let s51 := (s50.setReg t2 (s50.getReg t2 + 1#64)).setPC (base + 188#64)
      have st50 : Steps image s50 1 1 s51 :=
        (step_addi (codeAt_fetch_at hcode (i := 46) (by rfl) (decode_addi ..) (by simpa using hpc50'))).of_state_eq
          (by rw [signExtend12_one, hpc50', add_word_const])
      let s52 := ((s50.setReg t2 (s50.getReg t2 + 1#64)).setReg t1 0#64).setPC (base + 192#64)
      have st51 : Steps image s51 1 1 s52 :=
        (step_addi (codeAt_fetch_at hcode (i := 47) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by simp only [s51, s52, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs50_t1,
                signExtend12_neg1, show (1#64 : Word) + (-1#64) = 0#64 by decide,
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s53 := ((s50.setReg t2 (s50.getReg t2 + 1#64)).setReg t1 0#64).setPC (base + 196#64)
      have st52 : Steps image s52 1 1 s53 :=
        (step_bne_not_taken (codeAt_fetch_at hcode (i := 48) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s52, getReg_setPC, getReg_zero]; rw [getReg_setReg_eq (by decide)])).of_state_eq
          (by simp only [s52, s53, pc_setPC', setPC_setPC, add_word_const])
      have hs53_other : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a4 →
            r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
            s53.getReg r = s0.getReg r := by
        intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        simp only [s53, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hs50_keep r ha0 ha1 ha2 ht0' ht6', hreg41 r ht6']
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ha4),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ht6'),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht4'), getReg_setReg_ne _ _ _ _ (Ne.symm ht5'),
          hreg16 r ha4 ht3' ht5' ht6', hregs r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6']
      have st53 : Steps image s53 1 1 (s53.setPC (s0.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 49) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, hs53_other ra (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                mask_even_word _ hra])
      have htail : Steps image s46 4 4 (s53.setPC (s0.getReg ra)) :=
        Steps.of_eq (Steps.trans hC (Steps.trans st50 (Steps.trans st51 (Steps.trans st52 st53)))) (by omega) (by omega)
      refine ExecMatches.of_steps (by omega : 4 ≤ fuel - (98 + 7 + cArr) - 5) htail
        (hcont (s53.setPC (s0.getReg ra)) (trunc128 ans) (fuel - (98 + 7 + cArr) - 5 - 4) (by omega) ?_)
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        rw [getReg_setPC]; exact hs53_other r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
      · constructor
        · have hA0 : BitVec.ofNat 64 ADDR_CUR_NODE = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          simp only [s53, getMem_setPC, getMem_setReg]; exact hs46_out.1
        · have hA1 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          simp only [s53, getMem_setPC, getMem_setReg]; exact hs46_out.2
      · intro wa hwa hrng hout
        have hneC0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by intro h; subst h; revert hout; decide
        have hneC1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by intro h; subst h; revert hout; decide
        have houtO : wa.toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have houtA : wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have hne16 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by intro h; subst h; revert hout; decide
        have hne24 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by intro h; subst h; revert hout; decide
        have hne32 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by intro h; subst h; revert hout; decide
        have hne40 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by intro h; subst h; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by intro h; subst h; revert hout; decide
        simp only [s53, getMem_setPC, getMem_setReg]
        rw [hmem50 wa hneC0 hneC1]; simp only [s46]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem41 wa hne16 hne24 hne32 hne40]
        simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 wa hwa hrng houtA, hmem wa hwa hrng hout]
  | succ m' ih =>
      intro height idx curNode auth authPtr fuel s hh hidx hptr hfuel hpc hgp ha5 ht1 ht2 ht3 ht4
        hregs hw0 hz6 hz7 hcur hauth hmem hcont
      have hcodeAux : CodeAt image (base + 32#64) copy16ToAuxCode := by
        have h := codeAt_slice (pre := procForsClimb.take 8) (mid := copy16ToAuxCode)
          (post := procForsClimb.drop 16) (by simpa [procForsClimb, copy16ToAuxCode, copyBytesLoopCode, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hsib0 : BytesAt s (s.getReg t3) (auth ⟨0, by omega⟩) := by
        rw [ht3]; simpa using hauth ⟨0, by omega⟩
      have hAUX_ge : ADDR_HASH_IN ≤ ADDR_AUX_NODE := by decide
      obtain ⟨s16, hAux, hpc16, ht3_16, _, _, hreg16, hsib16, _, hmem16⟩ :=
        steps_copy16_to_aux hcodeAux s (auth ⟨0, by omega⟩) hpc hgp (by rw [ht3]; omega) hsib0
      have hpc16' : s16.pc = base + 64#64 := by rw [hpc16, add_word_const]
      have hs16_gp : s16.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg16 gp (by decide) (by decide) (by decide) (by decide), hgp]
      have hs16_a5 : s16.getReg a5 = BitVec.ofNat 64 forsTree.val := by rw [hreg16 a5 (by decide) (by decide) (by decide) (by decide), ha5]
      have hs16_t4 : s16.getReg t4 = BitVec.ofNat 64 idx := by rw [hreg16 t4 (by decide) (by decide) (by decide) (by decide), ht4]
      have hs16_t2 : s16.getReg t2 = BitVec.ofNat 64 height := by rw [hreg16 t2 (by decide) (by decide) (by decide) (by decide), ht2]
      have hs16_t1 : s16.getReg t1 = BitVec.ofNat 64 (m' + 2) := by rw [hreg16 t1 (by decide) (by decide) (by decide) (by decide), ht1]
      have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
      let w1 := addrHdrW1 (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) 0#16
      let s17 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setPC (base + 68#64)
      have st16 : Steps image s16 1 1 s17 :=
        (step_andi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_andi ..) (by simpa using hpc16'))).of_state_eq
          (by rw [hs16_t4, and_one_eq_mod2, hpc16', add_word_const])
      let p18 := (s16.setReg t5 (BitVec.ofNat 64 (idx % 2))).setReg t4 (BitVec.ofNat 64 (idx / 2))
      have st17 : Steps image s17 1 1 (p18.setPC (base + 72#64)) :=
        (step_srli (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_srli ..) rfl)).of_state_eq
          (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs16_t4,
                ushiftRight_one_eq_div2 (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vH := (BitVec.ofNat 64 height) <<< (16#6 : BitVec 6).toNat
      let p19 := p18.setReg t6 vH
      have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p19.setPC (base + 76#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p18, p19]; rw [getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_t2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vTH := BitVec.ofNat 64 forsTree.val ||| vH
      let p20 := p19.setReg t6 vTH
      have st19 : Steps image (p19.setPC (base + 76#64)) 1 1 (p20.setPC (base + 80#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p19, p20, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), hs16_a5, getReg_setReg_eq (by decide),
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let vN := (BitVec.ofNat 64 (idx / 2)) <<< (32#6 : BitVec 6).toNat
      let p21 := p20.setReg a4 vN
      have st20 : Steps image (p20.setPC (base + 80#64)) 1 1 (p21.setPC (base + 84#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 20) (by rfl) (decode_slli ..) rfl)).of_state_eq
          (by rw [getReg_setPC]; simp only [p20, p21, p19, p18]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let p22 := p21.setReg t6 w1
      have st21 : Steps image (p21.setPC (base + 84#64)) 1 1 (p22.setPC (base + 88#64)) :=
        (step_or (codeAt_fetch_at hcode (i := 21) (by rfl) (decode_or ..) rfl)).of_state_eq
          (by rw [getReg_setPC, getReg_setPC]; simp only [p21, p22, p20]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), getReg_setReg_eq (by decide)]
              have hft : forsTree.val < 2 ^ 16 := Nat.lt_trans forsTree.isLt (by decide)
              rw [show vTH ||| vN = w1 from addrHdrW1_forsNode_eq hft (by omega) (by omega),
                pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s23 := (p22.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) w1).setPC (base + 92#64)
      have hp22_gp : p22.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [p22, p21, p20, p19, p18]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_gp]
      have st22 : Steps image (p22.setPC (base + 88#64)) 1 1 s23 :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 22) (by rfl) (decode_sd ..) rfl)
          (by rw [getReg_setPC, hp22_gp, haddr8]; decide)).of_state_eq
          (by rw [getReg_setPC, hp22_gp, haddr8, getReg_setPC]
              simp only [p22, s23]; rw [getReg_setReg_eq (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
      have hcodeArr : CodeAt image (base + 92#64) climbArrangeCode := by
        have h := codeAt_slice (pre := procForsClimb.take 23) (mid := climbArrangeCode)
          (post := procForsClimb.drop 41) (by simpa [procForsClimb, climbArrangeCode, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hs23_gp : s23.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp only [s23, getReg_setPC, getReg_setMem, hp22_gp]
      have hs23_t5 : s23.getReg t5 = BitVec.ofNat 64 (idx % 2) := by
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      have hs23_cur : Words16At s23 (BitVec.ofNat 64 ADDR_CUR_NODE) curNode := by
        constructor
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.1]
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hcur.2]
      have hs23_aux : Words16At s23 (BitVec.ofNat 64 ADDR_AUX_NODE) (auth ⟨0, by omega⟩) := by
        constructor
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.1
        · simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; exact hsib16.2
      obtain ⟨cArr, s41, hcArr, hArr, hpc41, hreg41, hleft41, hright41, hmem41⟩ :=
        steps_climb_arrange hcodeArr s23 idx curNode (auth ⟨0, by omega⟩) rfl hs23_gp hs23_t5 hs23_cur hs23_aux
      have hpre41 : Steps image s (98 + 7 + cArr) (98 + 7 + cArr) s41 :=
        Steps.of_eq (Steps.trans hAux (Steps.trans st16 (Steps.trans st17 (Steps.trans st18
          (Steps.trans st19 (Steps.trans st20 (Steps.trans st21 (Steps.trans st22 hArr))))))))
          (by omega) (by omega)
      have hcodeH : CodeAt image (base + 164#64) (hashScratch 0#12 64#12 0x1A0#12) := by
        have h := codeAt_slice (pre := procForsClimb.take 41) (mid := hashScratch 0#12 64#12 0x1A0#12)
          (post := procForsClimb.drop 46) (by simpa [procForsClimb, hashScratch] using hcode)
        simpa [procForsClimb] using h
      have hpc41' : s41.pc = base + 164#64 := by rw [hpc41, add_word_const]
      have hs41_gp : s41.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg41 gp (by decide), hs23_gp]
      let leftNode := if idx % 2 == 0 then curNode else auth ⟨0, by omega⟩
      let rightNode := if idx % 2 == 0 then auth ⟨0, by omega⟩ else curNode
      let q := qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) leftNode rightNode
      have hspec_eq :
          (forsClimbAux pos forsTree (m' + 1 + 1) height idx curNode auth >>= fun y =>
            (fun p => (p.1, (m' + 1 + 1) + p.2)) <$> cont y) =
          ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
            (fun p => (p.1, q.blocks + p.2)) <$>
              (forsClimbAux pos forsTree (m' + 1) (height + 1) (idx / 2) (trunc128 ans) (fun j => auth j.succ) >>= fun y =>
                (fun p => (p.1, (m' + 1) + p.2)) <$> cont y)) := by
        conv_lhs => rw [forsClimbAux]
        cases hbit : (idx % 2 == 0)
        · have hqe : q = qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) (auth ⟨0, by omega⟩) curNode := by
            simp only [q, leftNode, rightNode, hbit, Bool.false_eq_true, ite_false]
          rw [hqe]
          simp only [Bool.false_eq_true, ite_false, blocks_qForsNode, hashForsNode,
            bind_assoc, bind_map_left, map_bind, Functor.map_map]
          refine bind_congr fun ans => bind_congr fun y => ?_
          congr 1; funext p; ext <;> [rfl; omega]
        · have hqe : q = qForsNode (pos48 pos) (addr16 forsTree.val) (addr16 height) (addr16 (idx / 2)) curNode (auth ⟨0, by omega⟩) := by
            simp only [q, leftNode, rightNode, hbit, ite_true]
          rw [hqe]
          simp only [ite_true, blocks_qForsNode, hashForsNode,
            bind_assoc, bind_map_left, map_bind, Functor.map_map]
          refine bind_congr fun ans => bind_congr fun y => ?_
          congr 1; funext p; ext <;> [rfl; omega]
      have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hblk : q.blocks = 1 := blocks_qForsNode ..
      refine ((ExecMatches.of_steps (by omega : 98 + 7 + cArr ≤ fuel) hpre41
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * q.blocks + (3 + (1 + 256 * (m' + 1) + maxRestCyc)))
        ?_).of_spec_eq hspec_eq.symm).mono_cycles (by rw [hOQ, hblk]; omega)
      have hq : hashInput (((((s41.setReg a0 (s41.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s41.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 164#64 + 16#64)) = q := by
        apply hashInput_qForsNode
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs41_gp]; decide
        · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hw0]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, getMem_setPC, getMem_setMem_eq]; rfl
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hleft41.1
          · simp only [getMem_setPC, getMem_setReg]; exact hleft41.2
        · constructor
          · simp only [getMem_setPC, getMem_setReg]; exact hright41.1
          · simp only [getMem_setPC, getMem_setReg]; exact hright41.2
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz6]
        · simp only [getMem_setPC, getMem_setReg]; rw [hmem41 _ (by decide) (by decide) (by decide) (by decide)]
          simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne (by decide)]
          simp only [getMem_setReg]; rw [hmem16 _ (by decide) (by decide) (by decide), hz7]
      refine ExecMatches.of_hashScratch (by omega) hcodeH hpc41'
        (by rw [hs41_gp]; decide) (by decide) (by rw [hs41_gp]; decide)
        (by rw [hs41_gp]; decide) (by rw [hs41_gp]; decide) hq ?_
      intro ans
      set sH4 := ((((s41.setReg a0 (s41.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s41.getReg gp + signExtend12 0x1A0#12)).setReg t0 0#64).setPC (base + 164#64 + 16#64)
      set s46 := writeHash sH4 ans
      have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_CUR_NODE := by
        simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs41_gp]; decide
      have hs46_pc : s46.pc = base + 184#64 := by
        simp only [s46, pc_writeHash, sH4, pc_setPC', add_word_const]
      have hs46_gp : s46.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp only [s46, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs41_gp]
      have hs46_out : Words16At s46 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 ans) := by
        have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
      let s50 := s46
      have hC : Steps image s46 0 0 s50 := Steps.refl _
      have hpc50 : s50.pc = base + 184#64 := hs46_pc
      have hreg50 : ∀ r, r ≠ t6 → s50.getReg r = s46.getReg r := fun _ _ => rfl
      have hmem50 : ∀ wa : Word, wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 →
          wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 → s50.getMem wa = s46.getMem wa :=
        fun _ _ _ => rfl
      have hpc50' : s50.pc = base + 184#64 := hpc50
      have hs50_keep : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ t6 → s50.getReg r = s41.getReg r := by
        intro r ha0 ha1 ha2 ht0' ht6'
        rw [hreg50 r ht6']; simp only [s46, getReg_writeHash, sH4, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht0'), getReg_setReg_ne _ _ _ _ (Ne.symm ha2),
          getReg_setReg_ne _ _ _ _ (Ne.symm ha1), getReg_setReg_ne _ _ _ _ (Ne.symm ha0)]
      have hs50_a5 : s50.getReg a5 = BitVec.ofNat 64 forsTree.val := by
        rw [hs50_keep a5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 a5 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_a5]
      have hs50_t1 : s50.getReg t1 = BitVec.ofNat 64 (m' + 2) := by
        rw [hs50_keep t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 t1 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t1]
      have hs50_t2 : s50.getReg t2 = BitVec.ofNat 64 height := by
        rw [hs50_keep t2 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 t2 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs16_t2]
      have hs50_t3 : s50.getReg t3 = authPtr + 16#64 := by
        rw [hs50_keep t3 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 t3 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3_16, ht3]
      have hs50_t4 : s50.getReg t4 = BitVec.ofNat 64 (idx / 2) := by
        rw [hs50_keep t4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg41 t4 (by decide)]
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_eq (by decide)]
      have hsuccH : BitVec.ofNat 64 height + 1#64 = BitVec.ofNat 64 (height + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      have hpred : BitVec.ofNat 64 (m' + 2) + (-1#64) = BitVec.ofNat 64 (m' + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (-1#64 : Word).toNat = 2 ^ 64 - 1 by decide,
          Nat.mod_eq_of_lt (by omega : m' + 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m' + 1 < 2 ^ 64)]
        have : m' + 2 + (2 ^ 64 - 1) = (m' + 1) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnz : BitVec.ofNat 64 (m' + 1) ≠ (0#64 : Word) := by
        intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      let s51 := (s50.setReg t2 (BitVec.ofNat 64 (height + 1))).setPC (base + 188#64)
      have st50 : Steps image s50 1 1 s51 :=
        (step_addi (codeAt_fetch_at hcode (i := 46) (by rfl) (decode_addi ..) (by simpa using hpc50'))).of_state_eq
          (by rw [hs50_t2, signExtend12_one, hsuccH, hpc50', add_word_const])
      let s52 := ((s50.setReg t2 (BitVec.ofNat 64 (height + 1))).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 192#64)
      have st51 : Steps image s51 1 1 s52 :=
        (step_addi (codeAt_fetch_at hcode (i := 47) (by rfl) (decode_addi ..) rfl)).of_state_eq
          (by simp only [s51, s52, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), hs50_t1,
                signExtend12_neg1, hpred, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let sNext := ((s50.setReg t2 (BitVec.ofNat 64 (height + 1))).setReg t1 (BitVec.ofNat 64 (m' + 1))).setPC (base + 32#64)
      have st52 : Steps image s52 1 1 sNext :=
        (step_bne_taken (codeAt_fetch_at hcode (i := 48) (by rfl) (decode_bne _ _ _ (by decide)) rfl)
          (by simp only [s52, getReg_setPC, getReg_zero]; rw [getReg_setReg_eq (by decide)]; exact hnz)).of_state_eq
          (by simp only [s52, sNext, pc_setPC', setPC_setPC, signExtend13_neg160]
              have hsub : base + 192#64 + (-160#64) = base + 32#64 := by
                simpa using add_word_sub base 192 160 (by omega)
              rw [hsub])
      have hloopStep : Steps image s46 3 3 sNext :=
        Steps.of_eq (Steps.trans hC (Steps.trans st50 (Steps.trans st51 st52))) (by omega) (by omega)
      have hmem_frame : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat + 8 ≤ MEMORY_BYTES →
          (wa.toNat < ADDR_HASH_IN ∨
           (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
           (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_CUR_NODE) ∨
           (ADDR_CUR_NODE + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_AUX_NODE) ∨
           ADDR_AUX_NODE + 16 ≤ wa.toNat) →
          sNext.getMem wa = s.getMem wa := by
        intro wa hwa hrng hout
        have hneC0 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by intro h; subst h; revert hout; decide
        have hneC1 : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by intro h; subst h; revert hout; decide
        have houtO : wa.toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have houtA : wa.toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ wa.toNat := by
          simp only [ADDR_HASH_IN, ADDR_HASH_OUT, ADDR_CUR_NODE, ADDR_AUX_NODE, SCRATCH_BASE, OFF_HASH_IN, OFF_HASH_OUT, OFF_CUR_NODE, OFF_AUX_NODE] at hout ⊢; omega
        have hne16 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by intro h; subst h; revert hout; decide
        have hne24 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by intro h; subst h; revert hout; decide
        have hne32 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by intro h; subst h; revert hout; decide
        have hne40 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by intro h; subst h; revert hout; decide
        have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by intro h; subst h; revert hout; decide
        simp only [sNext, getMem_setPC, getMem_setReg]
        rw [hmem50 wa hneC0 hneC1]; simp only [s46]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem41 wa hne16 hne24 hne32 hne40]
        simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 wa hwa hrng houtA]
      have hmem_in_keep : ∀ off : Nat, off = 0 ∨ off = 48 ∨ off = 56 →
          sNext.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) = s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + off)) := by
        intro off hoff
        have hneC0 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by rcases hoff with rfl | rfl | rfl <;> decide
        have hneC1 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by rcases hoff with rfl | rfl | rfl <;> decide
        have houtO : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat < ADDR_CUR_NODE ∨ ADDR_CUR_NODE + 32 ≤ (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat := by rcases hoff with rfl | rfl | rfl <;> decide
        have houtA : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat < ADDR_AUX_NODE ∨ ADDR_AUX_NODE + 16 ≤ (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat := by rcases hoff with rfl | rfl | rfl <;> decide
        have hwa : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat % 8 = 0 := by rcases hoff with rfl | rfl | rfl <;> decide
        have hrng : (BitVec.ofNat 64 (ADDR_HASH_IN + off)).toNat + 8 ≤ MEMORY_BYTES := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne16 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne24 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne32 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne40 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) := by rcases hoff with rfl | rfl | rfl <;> decide
        have hne8 : BitVec.ofNat 64 (ADDR_HASH_IN + off) ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by rcases hoff with rfl | rfl | rfl <;> decide
        simp only [sNext, getMem_setPC, getMem_setReg]
        rw [hmem50 _ hneC0 hneC1]; simp only [s46]; rw [getMem_writeHash_curNode_frame hsH4_a2 houtO]
        simp only [sH4, getMem_setPC, getMem_setReg]
        rw [hmem41 _ hne16 hne24 hne32 hne40]
        simp only [s23, p22, p21, p20, p19, p18, getMem_setPC]; rw [getMem_setMem_ne hne8]
        simp only [getMem_setReg]; rw [hmem16 _ hwa hrng houtA]
      have hptr' : (authPtr + 16#64).toNat + 16 * (m' + 1) ≤ ADDR_HASH_IN := by
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine ExecMatches.of_steps (by omega : 3 ≤ fuel - (98 + 7 + cArr) - 5) hloopStep ?_
      refine ih (height + 1) (idx / 2) (trunc128 ans) (fun j => auth j.succ) (authPtr + 16#64)
        (fuel - (98 + 7 + cArr) - 5 - 3) sNext (by omega) (by omega) hptr' (by omega) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          hs50_keep gp (by decide) (by decide) (by decide) (by decide) (by decide), hs41_gp]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs50_a5]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs50_t3]
      · simp only [sNext, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hs50_t4]
      · intro r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6'
        simp only [sNext, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht1'), getReg_setReg_ne _ _ _ _ (Ne.symm ht2'),
          hs50_keep r ha0 ha1 ha2 ht0' ht6', hreg41 r ht6']
        simp only [s23, p22, p21, p20, p19, p18, getReg_setPC, getReg_setMem]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ha4),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht6'), getReg_setReg_ne _ _ _ _ (Ne.symm ht6'),
          getReg_setReg_ne _ _ _ _ (Ne.symm ht4'), getReg_setReg_ne _ _ _ _ (Ne.symm ht5'),
          hreg16 r ha4 ht3' ht5' ht6', hregs r ha0 ha1 ha2 ha4 ht0' ht1' ht2' ht3' ht4' ht5' ht6']
      · simpa using (hmem_in_keep 0 (Or.inl rfl)).trans (by simpa using hw0)
      · exact (hmem_in_keep 48 (Or.inr (Or.inl rfl))).trans hz6
      · exact (hmem_in_keep 56 (Or.inr (Or.inr rfl))).trans hz7
      · constructor
        · have hA0 : BitVec.ofNat 64 ADDR_CUR_NODE = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A0#12 := by decide
          have hS0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; exact hs46_out.1
        · have hA1 : BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x1A8#12 := by decide
          have hS1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
          simp only [sNext, getMem_setPC, getMem_setReg]; exact hs46_out.2
      · intro j i hi
        have haddr : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j.val) + BitVec.ofNat 64 i =
            authPtr + BitVec.ofNat 64 (16 * j.succ.val) + BitVec.ofNat 64 i := by
          have h1 : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j.val) =
              authPtr + BitVec.ofNat 64 (16 * j.succ.val) := by
            rw [add_word_const]
            exact congrArg (authPtr + ·) (congrArg (BitVec.ofNat 64) (by simp [Fin.val_succ]; omega))
          rw [h1]
        rw [haddr]
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
        have hlt : (authPtr + BitVec.ofNat 64 (16 * j.succ.val) + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          have hj : j.succ.val < m' + 2 := j.succ.isLt
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt hlt (fun wa hwa hltw => hmem_frame wa hwa (by omega) (Or.inl hltw))]
        exact hauth j.succ i hi
      · intro wa hwa hrng hout
        exact (hmem_frame wa hwa hrng hout).trans (hmem wa hwa hrng hout)
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost

theorem exec_procForsClimb {image : Image} {base : Word}
    (hcode : CodeAt image base procForsClimb)
    (pos : BitVec 44) (forsTree : Fin 8) (h leafIdx : Nat) (leaf : Bytes 16)
    (auth : Fin h → Bytes 16) (authPtr : Word)
    (hh : h < 2 ^ 15) (hleaf : leafIdx < 2 ^ 16)
    (hptr : authPtr.toNat + 16 * h ≤ ADDR_HASH_IN)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 9 + 127 * h ≤ fuel)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 h)
    (ha1 : s.getReg a1 = addrHdrW0 TAG_FORS_NODE 0#8 (pos48 pos))
    (ha2 : s.getReg a2 = BitVec.ofNat 64 leafIdx)
    (ha3 : s.getReg a3 = authPtr)
    (ha5 : s.getReg a5 = BitVec.ofNat 64 forsTree.val)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) leaf)
    (hauth : ∀ j : Fin h, BytesAt s (authPtr + BitVec.ofNat 64 (16 * j.val)) (auth j))
    (hra : (s.getReg ra).toNat % 2 = 0)
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ s' y fuel', fuel - (9 + 127 * h) ≤ fuel' → PostClimb s s' y →
      ExecMatches image fuel' s' (cont y) maxRestCyc) :
    ExecMatches image fuel s
      (forsClimb pos forsTree h leafIdx leaf auth >>= fun y =>
        (fun p => (p.1, h + p.2)) <$> cont y)
      (9 + 256 * h + maxRestCyc) := by
  cases h with
  | zero =>
      have hse212 : signExtend13 196#13 = 196#64 := signExtend13_val (by omega)
      have st0 : Steps image s 1 1 (s.setPC (base + 196#64)) :=
        (step_beq_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc))
          (by rw [ha0, getReg_zero])).of_state_eq (by rw [hpc, hse212])
      have st53 : Steps image (s.setPC (base + 196#64)) 1 1 (s.setPC (s.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 49) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, getReg_setPC, mask_even_word _ hra, setPC_setPC])
      have h2 : Steps image s 2 2 (s.setPC (s.getReg ra)) :=
        Steps.of_eq (Steps.trans st0 st53) (by omega) (by omega)
      have hspec : (forsClimb pos forsTree 0 leafIdx leaf auth >>= fun y =>
          (fun p => (p.1, 0 + p.2)) <$> cont y) = cont leaf := by
        simp [forsClimb, forsClimbAux]
      refine ((ExecMatches.of_steps (by omega : 2 ≤ fuel) h2
        (hcont (s.setPC (s.getReg ra)) leaf (fuel - 2) (by omega)
          ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hcur, fun _ _ _ _ => rfl⟩)).of_spec_eq hspec.symm).mono_cycles (by omega)
  | succ m =>
      have hne0 : s.getReg a0 ≠ s.getReg zero := by
        rw [ha0, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      have st0 : Steps image s 1 1 (s.setPC (base + 4#64)) :=
        (step_beq_not_taken (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_beq _ _ _ (by decide)) (by simpa using hpc)) hne0).of_state_eq
          (by rw [hpc])
      have hcodeSet : CodeAt image (base + 4#64) climbSetupCode := by
        have h := codeAt_slice (pre := procForsClimb.take 1) (mid := climbSetupCode)
          (post := procForsClimb.drop 8) (by simpa [procForsClimb, climbSetupCode, hashScratch] using hcode)
        simpa [procForsClimb] using h
      obtain ⟨s8, hSet, hpc8, ht1_8, ht2_8, ht3_8, ht4_8, hreg8, hw0_8, hz6_8, hz7_8, hmem8⟩ :=
        steps_climb_setup hcodeSet (s.setPC (base + 4#64)) rfl (by rw [getReg_setPC, hgp])
      have hpre8 : Steps image s 8 8 s8 := Steps.of_eq (Steps.trans st0 hSet) (by omega) (by omega)
      refine (ExecMatches.of_steps (by omega : 8 ≤ fuel) hpre8
        (maxCyc := 1 + 256 * (m + 1) + maxRestCyc) ?_).mono_cycles (by omega)
      refine exec_procForsClimb_loop hcode pos forsTree s hra cont maxRestCyc
        m 1 leafIdx leaf auth authPtr (fuel - 8) s8 (by omega) hleaf hptr (by omega)
        (by rw [hpc8, add_word_const]) (by rw [hreg8 gp (by decide) (by decide) (by decide) (by decide), getReg_setPC, hgp])
        (by rw [hreg8 a5 (by decide) (by decide) (by decide) (by decide), getReg_setPC, ha5])
        (by rw [ht1_8, getReg_setPC, ha0]) ht2_8 (by rw [ht3_8, getReg_setPC, ha3]) (by rw [ht4_8, getReg_setPC, ha2])
        ?_ (by rw [hw0_8, getReg_setPC, ha1]) hz6_8 hz7_8 ?_ ?_ ?_ ?_
      · intro r _ _ _ _ _ ht1' ht2' ht3' ht4' _ _
        rw [hreg8 r ht1' ht2' ht3' ht4', getReg_setPC]
      · constructor
        · rw [hmem8 _ (by decide) (by decide) (by decide), getMem_setPC, hcur.1]
        · rw [hmem8 _ (by decide) (by decide) (by decide), getMem_setPC, hcur.2]
      · intro j i hi
        have hHI : ADDR_HASH_IN = 0x2000 := rfl
        have hlt : (authPtr + BitVec.ofNat 64 (16 * j.val) + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          have hj := j.isLt
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt (s1 := s8) (s2 := s) hlt (fun wa _ hltw => by
          rw [hmem8 wa (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega)
            (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega)
            (by intro h; subst h; simp only [BitVec.toNat_ofNat] at hltw; rw [Nat.mod_eq_of_lt (by omega)] at hltw; omega),
            getMem_setPC])]
        exact hauth j i hi
      · intro wa _ _ hout
        have h0 : wa ≠ BitVec.ofNat 64 ADDR_HASH_IN := by intro h; subst h; revert hout; decide
        have h48 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by intro h; subst h; revert hout; decide
        have h56 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by intro h; subst h; revert hout; decide
        rw [hmem8 wa h0 h48 h56, getMem_setPC]
      · intro s' y fuel' hf' hpost
        exact hcont s' y fuel' (by omega) hpost

end ShrincsGolfCandidate.W2.Ref
