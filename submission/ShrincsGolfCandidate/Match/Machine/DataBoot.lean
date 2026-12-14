import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Shared Compressed Data Boot (`DataBoot.lean`)

Single self-contained module shared by both Sign and Verify (zero dependency on `ImgSign` or `HybridSafe`).
Contains:
- `boot_len`, `LebAt`, `BootAt`, `BootAt.of_getMem_eq`, `boot_data_at`
- `NibbleTail`: shared bitvec/`PSteps` helpers + 14-word LZ77 tail expander (`vfWords`, 600 B from 120 B in 3,450 cycles)
- `Rodec`: 19-word LEB+copy expander (`rodecCode`, 103 dwords = 824 B from 255 B in 2,027 cycles)
- `R14Event` + `MtExpand`: 24-word/29-word FTS table expander (`mtPacked` 142 B -> `r0/r1/r14/mt` 1,024 B in 7,738/7,743 cycles)
- `MtExpand.run_boot`: full 62-word verifier boot (`bootData` 517 B at `0xfffdf0` -> `VfTabsAt` in 13,220 cycles)
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base

theorem boot_len : bootData.length = 508 := by decide +kernel

/-- The `vfData` stream at `0xfffe8e` (366 bytes: 250 bytes of `Rodec` + 116 bytes of `NibbleTail`). -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 366, s.getByte (BitVec.ofNat 64 (0xfffe8e + i)) = vfData.getD i 0#8

/-- The compressed verifier boot stream at `0xfffe00`: 142 bytes of `mtPacked` then 366 bytes of `vfData`. -/
def BootAt (s : MachineState) : Prop :=
  ∀ i < 508, s.getByte (BitVec.ofNat 64 (0xfffe00 + i)) = bootData.getD i 0#8

theorem BootAt.of_getMem_eq {s t : MachineState} (h : BootAt s)
    (heq : ∀ a : Word, 0xfffe00 ≤ a.toNat → t.getMem a = s.getMem a) : BootAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem boot_data_at : BootAt (RodInit.dataSt 0xfffe00 bootData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xfffe00) bootData (by decide)
    (by rw [boot_len]; decide) i (by rw [boot_len]; omega)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [boot_len]; omega), Option.getD_some]

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.NibbleTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Fast shared bitvector / memory / step lemmas -/

@[simp] theorem getReg_setPC_simp (s : MachineState) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := MachineState.getReg_setPC

@[simp] theorem getReg_setReg_simp (s : MachineState) (r1 r2 : Reg) (v : Word) :
    (s.setReg r1 v).getReg r2 = if r2 = r1 ∧ r1 ≠ .x0 then v else s.getReg r2 := by
  by_cases h : r2 = r1 ∧ r1 ≠ .x0
  · rw [if_pos h, h.1, MachineState.getReg_setReg_eq h.2]
  · rw [if_neg h]
    by_cases h1 : r1 = .x0
    · subst h1; simp [MachineState.setReg, MachineState.getReg]
    · exact MachineState.getReg_setReg_ne s r1 r2 v (fun he => h ⟨he.symm, h1⟩)

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

@[simp] theorem pc_setPC_simp (s : MachineState) (pc : Word) : (s.setPC pc).pc = pc := rfl

@[simp] theorem getReg_setMem_simp (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

@[simp] theorem memEval_nil (s : MachineState) (a : Word) : memEval s [] a = s.getMem a := rfl

@[simp] theorem toNat_zext64 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  have hlt : b.toNat < 256 := b.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem trunc8_sext64 (b : BitVec 8) : (b.signExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem pc_add_const (R : Word) (a b c : Word) (h : a + b = c) : R + a + b = R + c := by
  rw [BitVec.add_assoc, h]

theorem pc_reloc (R : Word) (a b c : Word) (h : a + (b - 0x1000#64) = c) :
    a + (R + b - 0x1000#64) = R + c := by
  have h1 : R + b - 0x1000#64 = R + (b - 0x1000#64) := by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [h1, BitVec.add_comm a (R + (b - 0x1000#64)), BitVec.add_assoc, BitVec.add_comm (b - 0x1000#64) a, h]

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem getByte_setPC (s : MachineState) (pc a : Word) : (s.setPC pc).getByte a = s.getByte a := rfl
theorem getByte_setReg (s : MachineState) (r : Reg) (v a : Word) : (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [MachineState.getMem_setReg]

theorem accessValid_1 {a : Word} (h : a.toNat < MEMORY_BYTES) : accessValid a 1 = true :=
  accessValid_of_nat a 1 (by omega) (by omega)

theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro he; have h1 := congrArg BitVec.toNat he
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h1; exact h h1

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem PSteps.of_lb {image : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hP : P s.pc)
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsf : SafeWord (s.getReg rs1 + signExtend12 off)) :
    PSteps image P s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact PSteps.step hf hs hsf hP (PSteps.refl _)

theorem PSteps.of_lbu {image : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hP : P s.pc)
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsf : SafeWord (s.getReg rs1 + signExtend12 off)) :
    PSteps image P s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact PSteps.step hf hs hsf hP (PSteps.refl _)

theorem PSteps.of_sb {image : Image} {P : Word → Prop} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hP : P s.pc)
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsf : SafeWord (s.getReg rs1 + signExtend12 off)) :
    PSteps image P s 1 1 ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .store .b rs1 rs2 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, StoreKind.write, StoreKind.width]
  exact PSteps.step hf hs hsf hP (PSteps.refl _)

theorem safeRange_hi_1 {n : Nat} (hlo : VM_HI ≤ n) (hhi : n < 2 ^ 64) :
    SafeWord (BitVec.ofNat 64 n) :=
  Or.inr (by rw [bv_ofNat_toNat_of_lt hhi]; exact hlo)

theorem hP_sub {P : Word → Prop} {R : Word} {n k m : Nat}
    (hP : ∀ i < n, P (R + BitVec.ofNat 64 (4 * i))) (hkm : k + m ≤ n) :
    ∀ i < m, P ((R + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * i)) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 * i = 4 * (k + i) by omega]
  exact hP (k + i) (by omega)

theorem mem_outside_setByte {s : MachineState} {p : Word} {b : BitVec 8} {lo hi : Nat}
    (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hp : lo ≤ p.toNat ∧ p.toNat < hi)
    (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setByte p b).getMem wa = s.getMem wa := by
  apply getMem_setByte_ne; intro he
  have h1 := congrArg BitVec.toNat he
  rw [alignToDword_toNat] at h1; omega

theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0) (hra : a + 8 < 2 ^ 64) (w : Word)
    (h : ∀ b < 8, s.getByte (BitVec.ofNat 64 (a + b)) = extractByte w b) :
    s.getMem (BitVec.ofNat 64 a) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let addr := BitVec.ofNat 64 a
  have ha : addr.toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have he := getByte_aligned_eq s addr (by rw [ha]; exact hal) 0 (k / 8) (by omega) (by rw [ha]; omega)
  rw [ha, Nat.mul_zero, Nat.zero_add, show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at he
  have hh : extractByte (s.getMem addr) (k / 8) = extractByte w (k / 8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hh
  change (extractByte (s.getMem addr) (k / 8)).getLsbD (k % 8) = (extractByte w (k / 8)).getLsbD (k % 8) at eq
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
    decide_eq_true (show k % 8 < 8 by omega)] at eq
  simpa using eq

private theorem toInt_sext64 (b : BitVec 8) : (b.signExtend 64).toInt = b.toInt := by
  have hlt : b.toNat < 256 := b.isLt
  have hle : -128 ≤ b.toInt ∧ b.toInt < 128 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  simp only [BitVec.toInt_signExtend, show min 64 8 = 8 from rfl, show (2 ^ 8 : Nat) = 256 from rfl]
  unfold Int.bmod; dsimp; omega

theorem slt_sext64_zero_false (b : BitVec 8) (h : b.toNat < 128) :
    BitVec.slt (b.signExtend 64) 0#64 = false := by
  have hlt : b.toNat < 256 := b.isLt
  have h3 : b.toInt = (b.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  simp only [BitVec.slt, toInt_sext64, h3, show (0#64 : Word).toInt = 0 from rfl]
  exact decide_eq_false (by omega)

theorem slt_sext64_zero_true (b : BitVec 8) (h : 128 ≤ b.toNat) :
    BitVec.slt (b.signExtend 64) 0#64 = true := by
  have hlt : b.toNat < 256 := b.isLt
  have h3 : b.toInt = (b.toNat : Int) - 256 := by rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; rfl
  simp only [BitVec.slt, toInt_sext64, h3, show (0#64 : Word).toInt = 0 from rfl]
  exact decide_eq_true (by omega)

theorem sext64_neg_of_ge128 (b : BitVec 8) (h : 128 ≤ b.toNat) :
    b.signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - (256 - b.toNat)) := by
  have hlt : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toInt_eq
  have h1 : (b.signExtend 64).toInt = (b.toNat : Int) - 256 := by
    rw [toInt_sext64, BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; rfl
  have h2 : (BitVec.ofNat 64 (2 ^ 64 - (256 - b.toNat))).toInt = (b.toNat : Int) - 256 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have h64 : 2 ^ 64 = 18446744073709551616 := by decide
    have h63 : 2 ^ 63 = 9223372036854775808 := by decide
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]; omega
  rw [h1, h2]

/-! ### LZ77 stream data facts (`vfData[250..365]` -> `roWords[103..177]`, 600 bytes) -/

def lzData (i : Nat) : Byte := vfData.getD (250 + i) 0#8
def roByte (m : Nat) : Byte := extractByte (roWords.getD (m / 8) 0) (m % 8)

def lzSrcOffs : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 37, 38, 40, 42, 43, 44, 45, 46,
  47, 49, 51, 52, 53, 55, 57, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74,
  76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100,
  102, 103, 104, 106, 108, 110, 112, 114, 116
]
def lzDstOffs : List Nat := [
  824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843,
  864, 865, 866, 867, 868, 869, 870, 871, 874, 897, 905, 906, 929, 930, 960, 965, 966, 967, 968, 969,
  970, 997, 1000, 1001, 1002, 1024, 1033, 1066, 1095, 1096, 1097, 1098, 1127, 1191, 1192, 1193, 1194, 1195, 1196, 1197,
  1204, 1217, 1236, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289, 1292, 1293, 1301, 1302, 1303, 1304, 1305,
  1316, 1317, 1318, 1330, 1354, 1383, 1390, 1403, 1424
]

def lzSrc (t : Nat) : Nat := lzSrcOffs.getD t 0
def lzDst (t : Nat) : Nat := lzDstOffs.getD t 824

def lzVfSteps (t : Nat) : Nat :=
  let b := (lzData (lzSrc t)).toNat
  if b < 128 then 8 else 9 + 5 * (256 - b)

def lzVfStepsFrom (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lzVfSteps t + lzVfStepsFrom (t + 1) n

theorem lzVfSteps_all : lzVfStepsFrom 0 88 = 3432 := by decide +kernel

/-- Validity and in-place non-overlap certificate for token `t < 88` (valid for any `srcBase ≥ 0xffff88` or disjoint `< 0xfffa70`). -/
abbrev LzTokOk (t : Nat) : Prop :=
  let k := lzSrc t
  let k' := lzSrc (t + 1)
  let o := lzDst t
  let o' := lzDst (t + 1)
  let b := (lzData k).toNat
  k < 116 ∧ k' ≤ 116 ∧ 824 ≤ o ∧ o < o' ∧ o' ≤ 1424 ∧
  (if b < 128 then
    k' = k + 1 ∧ o' = o + 1 ∧ roByte o = lzData k
  else
    k + 1 < 116 ∧ k' = k + 2 ∧
    let len := 256 - b
    let d := (lzData (k + 1)).toNat
    0 < d ∧ d ≤ o ∧ o' = o + len ∧
    ∀ j ∈ List.range len, roByte (o + j) = roByte (o + j - d)) ∧
  (t + 1 < 88 → 0xfffa70 + o' ≤ 0xffff88 + k') ∧
  (t + 1 = 88 → k' = 116 ∧ o' = 1424)

theorem lzTokOk_all : ∀ t < 88, LzTokOk t := by decide +kernel

/-- Convert 103 dwords of `roWords` at `0xfffa70` into byte-level prefix hypothesis for `TailLZ`. -/
theorem roPreBytes_of_words {s : MachineState}
    (h : ∀ k < 103, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0) :
    ∀ m < 824, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m := by
  intro m hm
  have he := getByte_aligned_eq s (BitVec.ofNat 64 0xfffa70) (by decide) (m / 8) (m % 8) (by omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [bv_ofNat_add, show (BitVec.ofNat 64 0xfffa70).toNat = 0xfffa70 from rfl, show 0xfffa70 + (8 * (m / 8) + m % 8) = 0xfffa70 + m by omega] at he
  rw [he, h (m / 8) (by omega)]; rfl

/-! ### Shared 5-word copy loop (`lbu x28, 0(x7); addi x7, 1; sb x28, 0(x6); addi x6, 1; bne x6, x5, -16`) -/

def cpLoopWords : List (BitVec 32) := [0x0003ce03#32, 0x00138393#32, 0x01c30023#32, 0x00130313#32, 0xfe5318e3#32]

private def cpInc7Words : List (BitVec 32) := (cpLoopWords.drop 1).take 1
private def cpNextWords : List (BitVec 32) := (cpLoopWords.drop 3).take 2

shrincs_block cpSymInc7 := symRun {} cpInc7Words 0x1000#64 2
shrincs_block cpSymNext := symRun {} cpNextWords 0x1000#64 3
private theorem cpIndepInc7 : allPcIndep cpInc7Words = true := rfl
private theorem cpIndepNext : allPcIndep cpNextWords = true := rfl
private theorem cpPresInc7 : regFilePreserved [.x7] cpSymInc7.res.st.regs = true := rfl
private theorem cpPresNext : regFilePreserved [.x6] cpSymNext.res.st.regs = true := rfl

private theorem lz_copy_loop {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R cpLoopWords)
    (hP : ∀ i < 5, P (R + BitVec.ofNat 64 (4 * i)))
    {d oEnd : Nat} (hd : 0 < d) (hoEnd : oEnd ≤ 1424) :
    ∀ n ≤ oEnd, ∀ (s : MachineState),
      n > 0 → d ≤ oEnd - n → 824 ≤ oEnd - n →
      s.pc = R →
      s.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + oEnd) →
      s.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (oEnd - n) - d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (oEnd - n)) →
      (∀ m < oEnd - n, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) →
      (∀ m, oEnd - n ≤ m → m < oEnd → roByte m = roByte (m - d)) →
      ∃ t, PSteps img P s (5 * n) (5 * n) t ∧
        t.pc = R + 20#64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + oEnd) ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s t ∧
        (∀ m < oEnd, t.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
        (∀ a : Word, a.toNat < 0xfffa70 + (oEnd - n) ∨ 0xfffa70 + oEnd ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, wa.toNat < 0xfffda8 → t.getMem wa = s.getMem wa) := by
  intro n
  induction n with
  | zero => intro _ _ hgt; omega
  | succ n ih =>
    intro hn s _ hdo h824 hpc hx5 hx7 hx6 hout hrec
    set pos := oEnd - (n + 1)
    have hf0 : fetch img s = some (.base (.LBU .x28 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by rw [hpc]; simp)]; rfl
    have ha0 : s.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + (pos - d)) := by
      rw [hx7, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; congr 1; omega
    have st0 := PSteps.of_lbu (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) hf0 (by rw [ha0]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)) (by rw [ha0]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
    set s1 := (s.setReg .x28 ((s.getByte (s.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have hs1r : RegsPreserved [.x28] s s1 := fun r hr => by
      have hne : r ≠ .x28 := fun he => hr (by simp [he]); simp [s1, hne]
    have st1 := symRun_psteps_reloc cpSymInc7 cpIndepInc7 (CodeAt.sub hcode 1 1 (by decide)) (hP_sub hP (by decide)) s1 (by simp [s1, hpc]) trivial
    set s2 := cpSymInc7.res.st.toState s1 (cpSymInc7.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))
    have hs2r : RegsPreserved [.x7, .x28] s s2 :=
      hs1r.trans (SymState.regsPreserved cpPresInc7 s1 _) (by decide) (by decide)
    have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by simp [s2, SymState.toState_getMem, cpSymInc7.res, s1]
    have hs2_pc : s2.pc = R + 8#64 := by simp only [s2, SymState.toState_pc, cpSymInc7.res, E.eval]; exact pc_reloc R 4100#64 4#64 8#64 (by decide)
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + pos) := (hs2r .x6 (by decide)).trans hx6
    have hs2_x28 : (s2.getReg .x28).truncate 8 = roByte pos := by
      have h28 : s2.getReg .x28 = (s.getByte (BitVec.ofNat 64 (0xfffa70 + (pos - d)))).zeroExtend 64 := by
        simp [s2, SymState.toState_getReg, cpSymInc7.res, RegFile.get, E.eval, s1, ha0]
      rw [h28, trunc8_zext64, hout (pos - d) (by omega), ← hrec pos (by omega) (by omega)]
    have hf2 : fetch img s2 = some (.base (.SB .x6 .x28 0#12)) := by
      rw [CodeAt.fetch_at hcode 2 _ rfl s2 hs2_pc]; rfl
    have ha2 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + pos) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st2 := PSteps.of_sb (P := P) (by rw [hs2_pc]; exact hP 2 (by decide)) hf2 (by rw [ha2]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)) (by rw [ha2]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
    set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).setPC (s2.pc + 4#64)
    have st3 := symRun_psteps_reloc cpSymNext cpIndepNext (CodeAt.sub hcode 3 2 (by decide)) (hP_sub hP (by decide)) s3
      (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 8#64 4#64 12#64 (by decide)) trivial
    set s4 := cpSymNext.res.st.toState s3 (cpSymNext.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64))
    have hs4r : RegsPreserved [.x5, .x6, .x7, .x28] s s4 := by
      have hr3 : RegsPreserved [.x7, .x28] s s3 := fun r hr => by simpa [s3] using hs2r r hr
      exact hr3.trans (SymState.regsPreserved cpPresNext s3 _) (by decide) (by decide)
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, cpSymNext.res]
    have hstep6 : PSteps img P s 5 5 s4 := ((st0.trans st1).trans st2).trans st3
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (pos + 1)) := by
      simp [s4, SymState.toState_getReg, cpSymNext.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x6, ← BitVec.ofNat_add,
        show 0xfffa70 + pos + 1 = 0xfffa70 + (pos + 1) by omega]
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (pos + 1) - d) := by
      simp [s4, SymState.toState_getReg, cpSymNext.res, RegFile.get, E.eval, s3, s2, cpSymInc7.res, BinOp.eval, s1, hx7, ← BitVec.ofNat_add]
      congr 1; omega
    have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + oEnd) := by
      have hr : RegsPreserved [.x6, .x7, .x28] s s4 := by
        have r3 : RegsPreserved [.x7, .x28] s s3 := fun r hr => by simpa [s3] using hs2r r hr
        exact r3.trans (SymState.regsPreserved cpPresNext s3 _) (by decide) (by decide)
      exact (hr _ (by decide)).trans hx5
    have raw : s4.pc =
        (if ((s3.getReg .x6 + 1#64) != s3.getReg .x5) = true then 4084#64 else 4104#64) +
          (R + 12#64 - 0x1000#64) := rfl
    have h3x5 : s3.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + oEnd) := by simpa [s3] using (hs2r _ (by decide)).trans hx5
    have h3x6 : s3.getReg .x6 + 1#64 = BitVec.ofNat 64 (0xfffa70 + (pos + 1)) := by
      simp only [s3, getReg_setPC_simp, getReg_setByte, hs2_x6]
      rw [← BitVec.ofNat_add]
      congr 1
    rw [h3x5, h3x6] at raw
    have hs4_out : ∀ m < pos + 1, s4.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m := by
      intro m hm
      rw [getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      by_cases heq : m = pos
      · subst heq; rw [← ha2, getByte_setByte_eq, hs2_x28]
      · rw [getByte_setByte_ne _ _ _ _ (by rw [ha2]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hout m (by omega)
    have hs4_bpres : ∀ a : Word, a.toNat < 0xfffa70 + pos ∨ 0xfffa70 + (pos + 1) ≤ a.toNat → s4.getByte a = s.getByte a := by
      intro a ha
      rw [getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      rw [getByte_setByte_ne _ _ _ _ (fun h => by rw [h, ha2, bv_ofNat_toNat_of_lt (by omega)] at ha; omega), getByte_of_memEq hs2_mem]
    have hs4_mpres : ∀ wa : Word, wa.toNat < 0xfffda8 → s4.getMem wa = s.getMem wa := by
      intro wa hwa
      rw [hs4_mem]; simp only [s3, MachineState.getMem_setPC]
      rw [mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
        (by rw [ha2, bv_ofNat_toNat_of_lt (by omega)]; omega) wa (Or.inl hwa), hs2_mem]
    cases n with
    | zero =>
      have hpos_end : pos + 1 = oEnd := by omega
      have hpc4 : s4.pc = R + 20#64 := by
        rw [raw, hpos_end, bne_self_eq_false, if_neg (by decide)]
        exact pc_reloc R 4104#64 12#64 20#64 (by decide)
      rw [hpos_end] at hs4_x6 hs4_out hs4_bpres
      exact ⟨s4, hstep6, hpc4, hs4_x6, hs4r, hs4_out, hs4_bpres, hs4_mpres⟩
    | succ n' =>
      have hpc4 : s4.pc = R := by
        have hne : BitVec.ofNat 64 (0xfffa70 + (pos + 1)) ≠ BitVec.ofNat 64 (0xfffa70 + oEnd) :=
          ofNat_ne (by omega) (by omega) (by omega)
        rw [raw, if_pos (bne_iff_ne.mpr hne)]
        simpa using pc_reloc R 4084#64 12#64 0#64 (by decide)
      have hpos1 : pos + 1 = oEnd - (n' + 1) := by omega
      rw [hpos1] at hs4_x6 hs4_x7 hs4_out
      obtain ⟨t, stT, pT, t6, tr, tout, tbpres, tmpres⟩ :=
        ih (by omega) s4 (by omega) (by omega) (by omega) hpc4 hs4_x5 hs4_x7 hs4_x6 hs4_out
          (fun m hm1 hm2 => hrec m (by omega) hm2)
      refine ⟨t, by simpa [show 5 + 5 * (n' + 1) = 5 * (n' + 1 + 1) by omega] using hstep6.trans stT,
        pT, t6, hs4r.trans tr (fun _ h => h) (fun _ h => h), tout,
        fun a ha => (tbpres a (by omega)).trans (hs4_bpres a (by omega)),
        fun wa hwa => (tmpres wa hwa).trans (hs4_mpres wa hwa)⟩

/-! ### Verify contiguous 14-word `TailLZ` (`vfWords`) -/

def vfWords : List (BitVec 32) := [0x00050e03#32, 0x00150513#32, 0x00130293#32, 0x000e5e63#32, 0x41c302b3#32, 0x00054383#32, 0x00150513#32, 0x407303b3#32, 0x0003ce03#32, 0x00138393#32, 0x01c30023#32, 0x00130313#32, 0xfe5318e3#32, 0xfc4316e3#32]

private def vfDispWords : List (BitVec 32) := (vfWords.drop 1).take 3
private def vfLitEndWords : List (BitVec 32) := (vfWords.drop 11).take 2
private def vfCpPrepWords : List (BitVec 32) := (vfWords.drop 6).take 2
private def vfChkWords : List (BitVec 32) := (vfWords.drop 13).take 1

private def vfMatchLen := (vfWords.drop 4).take 1

shrincs_block vfSymLength := symRun {} vfMatchLen 0x1000#64 2
shrincs_block vfSymDisp := symRun {} vfDispWords 0x1000#64 4
shrincs_block vfSymLitEnd := symRun {} vfLitEndWords 0x1000#64 3
shrincs_block vfSymCpPrep := symRun {} vfCpPrepWords 0x1000#64 3
shrincs_block vfSymChk := symRun {} vfChkWords 0x1000#64 2

private theorem vfIndepDisp : allPcIndep vfDispWords = true := rfl
private theorem vfIndepLitEnd : allPcIndep vfLitEndWords = true := rfl
private theorem vfIndepCpPrep : allPcIndep vfCpPrepWords = true := rfl
private theorem vfIndepChk : allPcIndep vfChkWords = true := rfl
private theorem vfPresDisp : regFilePreserved [.x10, .x5] vfSymDisp.res.st.regs = true := rfl
private theorem vfPresLitEnd : regFilePreserved [.x6] vfSymLitEnd.res.st.regs = true := rfl
private theorem vfPresCpPrep : regFilePreserved [.x10, .x7] vfSymCpPrep.res.st.regs = true := rfl
private theorem vfPresChk : regFilePreserved [] vfSymChk.res.st.regs = true := rfl

private theorem vf_tok_step {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R vfWords)
    (hP : ∀ i < 14, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_disj : srcBase + 116 ≤ 0xfffa70 ∨ 0xffff88 ≤ srcBase) (hsb_hi : srcBase + 116 ≤ 0x1000000)
    (t : Nat) (ht : t < 88) (s : MachineState)
    (hpc : s.pc = R)
    (hx2 : s.getReg .x10 = BitVec.ofNat 64 (srcBase + lzSrc t))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst t))
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hsrc : ∀ j, lzSrc t ≤ j → j < 116 → s.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j)
    (hout : ∀ m < lzDst t, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) :
    ∃ u, PSteps img P s (lzVfSteps t) (lzVfSteps t) u ∧
      u.pc = R + (if t + 1 < 88 then 0#64 else 56#64) ∧
      u.getReg .x10 = BitVec.ofNat 64 (srcBase + lzSrc (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) ∧
      RegsPreserved [.x10, .x5, .x6, .x7, .x28] s u ∧
      (∀ j, lzSrc (t + 1) ≤ j → j < 116 → u.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j) ∧
      (∀ m < lzDst (t + 1), u.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
      (∀ wa : Word, wa.toNat < 0xfffda8 → u.getMem wa = s.getMem wa) := by
  have hok := lzTokOk_all t ht
  dsimp only [LzTokOk] at hok
  obtain ⟨hklt, hk'le, h824, hlt, hoEnd, hbody, hgap, hfinal⟩ := hok
  set b := lzData (lzSrc t)
  have hdisp : ∃ s2, PSteps img P s 4 4 s2 ∧
      s2.pc = R + (if b.toNat < 128 then 40#64 else 16#64) ∧
      s2.getReg .x28 = b.signExtend 64 ∧ s2.getReg .x5 = s.getReg .x6 + 1#64 ∧
      s2.getReg .x10 = BitVec.ofNat 64 (srcBase + (lzSrc t + 1)) ∧
      RegsPreserved [.x10, .x5, .x28] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    have hf0 : fetch img s = some (.base (.LB .x28 .x10 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by rw [hpc]; simp)]; rfl
    have ha0 : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + lzSrc t) := by
      rw [hx2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st0 := PSteps.of_lb (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) hf0 (by rw [ha0]; apply accessValid_1; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [ha0]; exact safeRange_hi_1 (by unfold VM_HI at hsb_lo ⊢; omega) (by omega))
    set s1 := (s.setReg .x28 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64)
    have hr1 : RegsPreserved [.x28] s s1 := fun r hr => by
      have hne : r ≠ .x28 := fun he => hr (by simp [he]); simp [s1, hne]
    have st1 := symRun_psteps_reloc vfSymDisp vfIndepDisp (CodeAt.sub hcode 1 3 (by decide)) (hP_sub hP (by decide)) s1 (by simp [s1, hpc]) trivial
    set s2 := vfSymDisp.res.st.toState s1 (vfSymDisp.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 1)) - 0x1000#64))
    refine ⟨s2, st0.trans st1, ?_,
      by simp [s2, SymState.toState_getReg, vfSymDisp.res, RegFile.get, E.eval, s1, ha0, hsrc (lzSrc t) le_rfl hklt, b], rfl,
      by simp [s2, SymState.toState_getReg, vfSymDisp.res, RegFile.get, E.eval, BinOp.eval, s1, hx2, ← BitVec.ofNat_add, show srcBase + lzSrc t + 1 = srcBase + (lzSrc t + 1) by omega],
      hr1.trans (SymState.regsPreserved vfPresDisp s1 _) (by decide) (by decide),
      fun a => by simp [s2, SymState.toState_getMem, vfSymDisp.res, s1]⟩
    have hpc_raw : s2.pc = (if (!BitVec.slt (b.signExtend 64) 0#64) = true then 4132#64 else 4108#64) + (R + BitVec.ofNat 64 (4 * 1) - 0x1000#64) := by
      simp [s2, SymState.toState_pc, vfSymDisp.res, E.eval, CmpOp.eval, s1, ha0, hsrc (lzSrc t) le_rfl hklt, b]
    rw [hpc_raw]
    by_cases hlt' : b.toNat < 128
    · rw [if_pos hlt', slt_sext64_zero_false b hlt']; exact pc_reloc R 4132#64 4#64 40#64 (by decide)
    · rw [if_neg hlt', slt_sext64_zero_true b (by omega)]; exact pc_reloc R 4108#64 4#64 16#64 (by decide)
  obtain ⟨s2, st01, hs2_pc, hs2_x28, hs2_x5, hs2_x2, hs2r, hs2_mem⟩ := hdisp
  have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst t) := (hs2r .x6 (by decide)).trans hx6
  have hs2_x15 : s2.getReg .x4 = 0x1000000#64 := (hs2r .x4 (by decide)).trans hx15
  have hChk : ∀ (w : MachineState), w.pc = R + 52#64 →
      w.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) →
      w.getReg .x4 = 0x1000000#64 →
      ∃ u, PSteps img P w 1 1 u ∧
        u.pc = R + (if t + 1 < 88 then 0#64 else 56#64) ∧
        RegsPreserved [] w u ∧ (∀ a, u.getMem a = w.getMem a) := by
    intro w hwpc hw6 hw15
    have st15 := symRun_psteps_reloc vfSymChk vfIndepChk (CodeAt.sub hcode 13 1 (by decide)) (hP_sub hP (by decide)) w hwpc trivial
    set u := vfSymChk.res.st.toState w (vfSymChk.res.pc.eval w + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64))
    refine ⟨u, st15, ?_, SymState.regsPreserved vfPresChk w _, fun a => by simp [u, SymState.toState_getMem, vfSymChk.res]⟩
    have hpcu : u.pc = (if (w.getReg .x6 != w.getReg .x4) = true then 4044#64 else 4100#64) + (R + 52#64 - 0x1000#64) := by
      simp [u, SymState.toState_pc, vfSymChk.res, E.eval, CmpOp.eval]
    rw [hpcu, hw6, hw15]
    by_cases hmore : t + 1 < 88
    · rw [if_pos hmore]
      have h1 := hgap hmore
      rw [if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide)))]
      exact pc_reloc R 4044#64 52#64 0#64 (by decide)
    · rw [if_neg hmore]
      have ⟨_, h1424⟩ := hfinal (by omega)
      have heq : BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) = 0x1000000#64 := by congr 1; omega
      rw [heq, bne_self_eq_false, if_neg (by decide)]
      exact pc_reloc R 4100#64 52#64 56#64 (by decide)
  by_cases hlit : b.toNat < 128
  · rw [if_pos hlit] at hbody hs2_pc
    obtain ⟨hk', ho', hval⟩ := hbody
    have hf3 : fetch img s2 = some (.base (.SB .x6 .x28 0#12)) := by rw [CodeAt.fetch_at hcode 10 _ rfl s2 hs2_pc]; rfl
    have ha3 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + lzDst t) := by
      rw [hs2_x6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have st3 := PSteps.of_sb (P := P) (by rw [hs2_pc]; exact hP 10 (by decide)) hf3 (by rw [ha3]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)) (by rw [ha3]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
    set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).setPC (s2.pc + 4#64)
    have st4 := symRun_psteps_reloc vfSymLitEnd vfIndepLitEnd (CodeAt.sub hcode 11 2 (by decide)) (hP_sub hP (by decide)) s3
      (by simp only [s3, pc_setPC_simp, hs2_pc]; exact pc_add_const R 40#64 4#64 44#64 (by decide)) trivial
    set s4 := vfSymLitEnd.res.st.toState s3 (vfSymLitEnd.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64))
    have hs4r : RegsPreserved [.x10, .x5, .x6, .x28] s s4 := by
      have hr3 : RegsPreserved [.x10, .x5, .x28] s s3 := fun r hr => by simpa [s3] using hs2r r hr
      exact hr3.trans (SymState.regsPreserved vfPresLitEnd s3 _) (by decide) (by decide)
    have hs4_pc : s4.pc = R + 52#64 := by
      have h5 : s3.getReg .x5 = s.getReg .x6 + 1#64 := by simpa [s3] using hs2_x5
      have h6 : s3.getReg .x6 = s.getReg .x6 := by simp [s3, hs2r .x6 (by decide)]
      have raw : s4.pc = (if (s3.getReg .x6 + 1#64 != s3.getReg .x5) = true then 4084#64 else 4104#64) +
          (R + 44#64 - 0x1000#64) := rfl
      rw [raw, h5, h6, bne_self_eq_false, if_neg (by decide)]
      exact pc_reloc R 4104#64 44#64 52#64 (by decide)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) := by
      simp [s4, SymState.toState_getReg, vfSymLitEnd.res, RegFile.get, E.eval, BinOp.eval, s3, hs2_x6, ← BitVec.ofNat_add, ho', show 0xfffa70 + lzDst t + 1 = 0xfffa70 + (lzDst t + 1) by omega]
    have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by simp [s4, SymState.toState_getMem, vfSymLitEnd.res]
    obtain ⟨u, st5, upc, ur, umem⟩ := hChk s4 hs4_pc hs4_x6 ((hs4r .x4 (by decide)).trans hx15)
    have hsteps : lzVfSteps t = 8 := by unfold lzVfSteps; rw [if_pos hlit]
    rw [hsteps]
    refine ⟨u, ((st01.trans st3).trans st4).trans st5, upc,
      by rw [ur .x10 (by simp), (SymState.regsPreserved vfPresLitEnd s3 _) .x10 (by decide)]; simp [s3, hs2_x2, hk'],
      (ur .x6 (by simp)).trans hs4_x6,
      hs4r.trans ur (by decide) (by decide), ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hmore : t + 1 < 88
      · have h1 := hgap hmore
        rw [getByte_of_memEq umem, getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
        rw [getByte_setByte_ne _ _ _ _ (by rw [ha3]; exact ofNat_ne (by rcases hsb_disj with h | h <;> omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hsrc j (by omega) hj2
      · have ⟨h116, _⟩ := hfinal (by omega); omega
    · intro m hm
      rw [getByte_of_memEq umem, getByte_of_memEq hs4_mem]; simp only [s3, getByte_setPC]
      by_cases heq : m = lzDst t
      · subst heq; rw [← ha3, getByte_setByte_eq, hs2_x28, trunc8_sext64, hval]
      · rw [getByte_setByte_ne _ _ _ _ (by rw [ha3]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
        exact hout m (by omega)
    · intro wa hwa
      rw [umem, hs4_mem]; simp only [s3, MachineState.getMem_setPC]
      rcases hsb_disj with h | h
      · have hm_lt : wa.toNat < 0xfffda8 := hwa
        exact (mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
          (by rw [ha3, bv_ofNat_toNat_of_lt (by omega)]; omega) wa (Or.inl hm_lt)).trans (hs2_mem wa)
      · rw [mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
          (by rw [ha3, bv_ofNat_toNat_of_lt (by omega)]; omega) wa (Or.inl hwa), hs2_mem]
  · rw [if_neg hlit] at hbody hs2_pc
    obtain ⟨hk1, hk', hd0, hdle, ho', hrec⟩ := hbody
    set len := 256 - b.toNat
    set d := (lzData (lzSrc t + 1)).toNat
    have hprep : ∃ s4, PSteps img P s2 4 4 s4 ∧
        s4.pc = R + 32#64 ∧
        s4.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) ∧
        s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + (lzDst (t + 1) - len) - d) ∧
        s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (lzDst (t + 1) - len)) ∧
        s4.getReg .x10 = BitVec.ofNat 64 (srcBase + lzSrc (t + 1)) ∧
        RegsPreserved [.x10, .x5, .x7] s2 s4 ∧ (∀ a, s4.getMem a = s.getMem a) := by
      have stLen := symRun_psteps_reloc vfSymLength (by decide) (CodeAt.sub hcode 4 1 (by decide)) (hP_sub hP (by decide)) s2 hs2_pc trivial
      let p := vfSymLength.res.st.toState s2 (vfSymLength.res.pc.eval s2 + (R + 16#64 - 0x1000#64))
      have pr : RegsPreserved [.x5] s2 p := SymState.regsPreserved (by decide) s2 _
      have pm : ∀ a, p.getMem a = s2.getMem a := fun _ => rfl
      have p5 : p.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + lzDst (t + 1)) := by
        change s2.getReg .x6 - s2.getReg .x28 = _
        rw [hs2_x6, hs2_x28, sext64_neg_of_ge128 b (by omega), BitVec.ofNat_sub_ofNat]
        have hmod : (2 ^ 64 - len) % 2 ^ 64 = 2 ^ 64 - len := Nat.mod_eq_of_lt (by have := b.isLt; omega)
        rw [hmod]
        congr 1; omega
      have pp : p.pc = R + 20#64 := pc_reloc R 4100#64 16#64 20#64 (by decide)
      have hf6 : fetch img p = some (.base (.LBU .x7 .x10 0#12)) := by rw [CodeAt.fetch_at hcode 5 _ rfl p pp]; rfl
      have ha6 : p.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + (lzSrc t + 1)) := by
        rw [(pr _ (by decide)).trans hs2_x2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have st6 := PSteps.of_lbu (P := P) (by rw [pp]; exact hP 5 (by decide)) hf6 (by rw [ha6]; apply accessValid_1; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [ha6]; exact safeRange_hi_1 (by unfold VM_HI at hsb_lo ⊢; omega) (by omega))
      set s3 := (p.setReg .x7 ((p.getByte (p.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (p.pc + 4#64)
      have hr3 : RegsPreserved [.x7] p s3 := fun r hr => by
        have hne : r ≠ .x7 := fun he => hr (by simp [he]); simp [s3, hne]
      have st7 := symRun_psteps_reloc vfSymCpPrep vfIndepCpPrep (CodeAt.sub hcode 6 2 (by decide)) (hP_sub hP (by decide)) s3
        (by simp only [s3, pc_setPC_simp, pp]; exact pc_add_const R 20#64 4#64 24#64 (by decide)) trivial
      set s4 := vfSymCpPrep.res.st.toState s3 (vfSymCpPrep.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 6)) - 0x1000#64))
      refine ⟨s4, (stLen.trans st6).trans st7,
        by simp only [s4, SymState.toState_pc, vfSymCpPrep.res, E.eval]; exact pc_reloc R 4104#64 24#64 32#64 (by decide),
        by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, s3, p5],
        ?_,
        by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, s3, (pr .x6 (by decide)).trans hs2_x6, show lzDst (t + 1) - len = lzDst t by omega],
        by simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, BinOp.eval, s3, (pr .x10 (by decide)).trans hs2_x2, ← BitVec.ofNat_add, hk', show srcBase + (lzSrc t + 1) + 1 = srcBase + (lzSrc t + 2) by omega],
        (pr.trans hr3 (c := [.x10, .x5, .x7]) (by decide) (by decide)).trans
          (SymState.regsPreserved vfPresCpPrep s3 _) (fun _ h => h) (by decide),
        fun a => by simp [s4, SymState.toState_getMem, vfSymCpPrep.res, s3, pm, hs2_mem]⟩
      have h7 : s4.getReg .x7 = BitVec.ofNat 64 (0xfffa70 + lzDst t) - (lzData (lzSrc t + 1)).zeroExtend 64 := by
        simp [s4, SymState.toState_getReg, vfSymCpPrep.res, RegFile.get, E.eval, BinOp.eval, s3, (pr .x6 (by decide)).trans hs2_x6, ha6, getByte_of_memEq pm, getByte_of_memEq hs2_mem, hsrc (lzSrc t + 1) (by omega) hk1]
      have hd_eq : (lzData (lzSrc t + 1)).zeroExtend 64 = BitVec.ofNat 64 d := by apply BitVec.eq_of_toNat_eq; simp [d]
      rw [h7, hd_eq, bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    obtain ⟨s4, stP, hs4_pc, hs4_x5, hs4_x7, hs4_x6, hs4_x2, hs4r, hs4_mem⟩ := hprep
    have hcpC : CodeAt img (R + 32#64) cpLoopWords := by
      have h := CodeAt.sub hcode 8 5 (by decide)
      have he : (vfWords.drop 8).take 5 = cpLoopWords := by decide +kernel
      rw [he] at h; exact h
    have hlen_pos : len > 0 := by have := b.isLt; omega
    obtain ⟨s5, stL, p5, r6, rL, m5, bpres5, mpres5⟩ :=
      lz_copy_loop hcpC (hP_sub (k := 8) (m := 5) hP (by decide)) hd0 hoEnd len (by omega) s4 hlen_pos (by omega) (by omega)
        hs4_pc hs4_x5 hs4_x7 hs4_x6
        (fun m hm => (getByte_of_memEq hs4_mem _).trans (hout m (by omega)))
        (fun m hm1 hm2 => by
          have hmem : m - lzDst t ∈ List.range len := List.mem_range.mpr (by omega)
          simpa [show lzDst t + (m - lzDst t) = m by omega] using hrec (m - lzDst t) hmem)
    have h5r : RegsPreserved [.x10, .x5, .x6, .x7, .x28] s s5 :=
      (RegsPreserved.trans (c := [.x10, .x5, .x7, .x28]) hs2r hs4r (by decide) (by decide)).trans rL (by decide) (by decide)
    obtain ⟨u, st15, upc, ur, umem⟩ := hChk s5
      (by rw [p5]; exact pc_add_const R 32#64 20#64 52#64 (by decide)) r6 ((h5r .x4 (by decide)).trans hx15)
    have hsteps : lzVfSteps t = 9 + 5 * len := by unfold lzVfSteps; rw [if_neg hlit]
    rw [hsteps]
    have hcomb : PSteps img P s (9 + 5 * len) (9 + 5 * len) u := by
      have h1 := ((st01.trans stP).trans stL).trans st15
      have hs : 4 + 4 + 5 * len + 1 = 9 + 5 * len := by omega
      rw [hs] at h1; exact h1
    refine ⟨u, hcomb, upc,
      (ur .x10 (by simp)).trans ((rL .x10 (by decide)).trans hs4_x2),
      (ur .x6 (by simp)).trans r6,
      h5r.trans ur (fun _ h => h) (by decide), ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hmore : t + 1 < 88
      · have h1 := hgap hmore
        rw [getByte_of_memEq umem]
        rw [bpres5 _ (by rcases hsb_disj with h | h <;> [left; right] <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)]
        rw [getByte_of_memEq hs4_mem]
        exact hsrc j (by omega) hj2
      · have ⟨h116, _⟩ := hfinal (by omega); omega
    · intro m hm; rw [getByte_of_memEq umem]; exact m5 m hm
    · intro wa hwa; rw [umem, mpres5 wa hwa, hs4_mem]

/-- Full specification of contiguous 14-word `TailLZ` (used in both `verifyImage` and `signImage`). -/
theorem run_vf_psteps {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R vfWords)
    (hP : ∀ i < 14, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_disj : srcBase + 116 ≤ 0xfffa70 ∨ 0xffff88 ≤ srcBase) (hsb_hi : srcBase + 116 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x10 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffda8#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hsrc : ∀ j < 116, s.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j)
    (hpre : ∀ m < 824, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) :
    ∃ t, PSteps img P s 3432 3432 t ∧
      t.pc = R + 56#64 ∧
      RegsPreserved [.x10, .x5, .x6, .x7, .x28] s t ∧
      RodataAt t ∧
      (∀ wa : Word, wa.toNat < 0xfffda8 → t.getMem wa = s.getMem wa) := by
  have hloop : ∀ n ≤ 88, ∀ (u : MachineState), n > 0 →
      u.pc = R →
      u.getReg .x10 = BitVec.ofNat 64 (srcBase + lzSrc (88 - n)) →
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + lzDst (88 - n)) →
      u.getReg .x4 = 0x1000000#64 →
      (∀ j, lzSrc (88 - n) ≤ j → j < 116 → u.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j) →
      (∀ m < lzDst (88 - n), u.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) →
      ∃ v, PSteps img P u (lzVfStepsFrom (88 - n) n) (lzVfStepsFrom (88 - n) n) v ∧
        v.pc = R + 56#64 ∧
        RegsPreserved [.x10, .x5, .x6, .x7, .x28] u v ∧
        (∀ m < 1424, v.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) ∧
        (∀ wa : Word, wa.toNat < 0xfffda8 → v.getMem wa = u.getMem wa) := by
    intro n
    induction n with
    | zero => intro _ _ hgt; omega
    | succ n ih =>
      intro hn u _ upc u2 u6 u15 usrc uout
      set t0 := 88 - (n + 1)
      obtain ⟨v1, st1, p1, r2, r6, hr1, ssrc1, sout1, mpres1⟩ :=
        vf_tok_step hcode hP srcBase hsb_lo hsb_disj hsb_hi t0 (by omega) u upc u2 u6 u15 usrc uout
      cases n with
      | zero =>
        simp only [t0, show 88 - (0 + 1) + 1 = 88 by omega, lt_self_iff_false, ↓reduceIte] at p1 sout1
        have h1424 : lzDst 88 = 1424 := by decide
        rw [h1424] at sout1
        exact ⟨v1, by simpa [lzVfStepsFrom] using st1, p1, hr1, sout1, mpres1⟩
      | succ n' =>
        have hlt : t0 + 1 < 88 := by omega
        rw [if_pos hlt] at p1
        have hpc1 : v1.pc = R := by simpa using p1
        have ht1 : t0 + 1 = 88 - (n' + 1) := by omega
        rw [ht1] at r2 r6 ssrc1 sout1
        obtain ⟨v2, st2, p2, hr2, sout2, mpres2⟩ :=
          ih (by omega) v1 (by omega) hpc1 r2 r6 ((hr1 .x4 (by decide)).trans u15) ssrc1 sout1
        refine ⟨v2, by simpa [lzVfStepsFrom, ← ht1] using st1.trans st2, p2,
          hr1.trans hr2 (fun _ h => h) (fun _ h => h), sout2,
          fun wa hwa => (mpres2 wa hwa).trans (mpres1 wa hwa)⟩
  obtain ⟨t, st, tp, tr, tout, tmem⟩ := hloop 88 le_rfl s (by decide) hpc
    (by simpa [lzSrc, lzSrcOffs] using hx2)
    (by change s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 824); exact hx6) hx15
    (fun j _ hj => hsrc j hj) (fun m hm => hpre m hm)
  rw [lzVfSteps_all] at st
  refine ⟨t, st, tp, tr, ?_, tmem⟩
  intro k hk
  change t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0
  refine wordOfBytes t (0xfffa70 + 8 * k) (by omega) (by omega) (roWords.getD k 0) fun b hb => ?_
  have h1 := tout (8 * k + b) (by omega)
  rw [show 0xfffa70 + 8 * k + b = 0xfffa70 + (8 * k + b) by omega, h1, roByte,
    show (8 * k + b) / 8 = k by omega, show (8 * k + b) % 8 = b by omega]



/-- `Steps` wrapper for `run_vf_psteps` (`P = fun _ => True`). -/
theorem run_vf {img : Image} {R : Word} (hcode : CodeAt img R vfWords)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_disj : srcBase + 116 ≤ 0xfffa70 ∨ 0xffff88 ≤ srcBase) (hsb_hi : srcBase + 116 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x10 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffda8#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (hsrc : ∀ j < 116, s.getByte (BitVec.ofNat 64 (srcBase + j)) = lzData j)
    (hpre : ∀ m < 824, s.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = roByte m) :
    ∃ t, Steps img s 3432 3432 t ∧
      t.pc = R + 56#64 ∧
      RegsPreserved [.x10, .x5, .x6, .x7, .x28] s t ∧
      RodataAt t ∧
      (∀ wa : Word, wa.toNat < 0xfffda8 → t.getMem wa = s.getMem wa) := by
  obtain ⟨t, st, rest⟩ := run_vf_psteps (P := fun _ => True) hcode (fun _ _ => trivial)
    srcBase hsb_lo hsb_disj hsb_hi s hpc hx2 hx6 hx15 hsrc hpre
  exact ⟨t, st.toSteps, rest⟩

end ShrincsGolfCandidate.S2769.Machine.NibbleTail

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolfCandidate.S2769.Machine.VmSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000

/-! ### Generic Rodec configuration & `roWords` instance -/

/-- Parameterization of the `rodec` 64-bit literal+copy stream decoder (`dstBase .. dstBase + 8*nDw`). -/
structure RdCfg where
  nDw : Nat
  sLen : Nat
  dstBase : Nat
  lebOffs : List Nat
  cpDists : List Nat
  stream : List Byte
  words : List Word

namespace RdCfg

@[inline] def lebOff (cfg : RdCfg) (d : Nat) : Nat := cfg.lebOffs.getD d 0
@[inline] def cpDist (cfg : RdCfg) (d : Nat) : Nat := cfg.cpDists.getD d 0
@[inline] def sbyte (cfg : RdCfg) (j : Nat) : Word := (cfg.stream.getD j 0#8).signExtend 64
@[inline] def accStep (cfg : RdCfg) (acc : Word) (j : Nat) : Word := (acc <<< 7) + cfg.sbyte j
def accFrom (cfg : RdCfg) (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => cfg.accFrom (cfg.accStep acc j) (j + 1) n
@[inline] def decWord (cfg : RdCfg) (d : Nat) : Word := cfg.words.getD d 0
@[inline] def dwAcc (cfg : RdCfg) (d : Nat) : Word := cfg.accFrom 0#64 (cfg.lebOff d) (cfg.lebOff (d + 1) - cfg.lebOff d)
@[inline] def cpSteps (cfg : RdCfg) (d : Nat) : Nat := if cfg.cpDist d = 0 then 0 else if cfg.cpDist d = 1 then 5 else 4
@[inline] def dwSteps (cfg : RdCfg) (d : Nat) : Nat := 6 + 5 * (cfg.lebOff (d + 1) - cfg.lebOff d) + cfg.cpSteps d
def dwStepsFrom (cfg : RdCfg) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cfg.dwSteps d + cfg.dwStepsFrom (d + 1) n

abbrev DwOk (cfg : RdCfg) (d : Nat) : Prop :=
  cfg.lebOff d < cfg.lebOff (d + 1) ∧ cfg.lebOff (d + 1) ≤ cfg.sLen ∧
  (∀ j ∈ List.range' (cfg.lebOff d) (cfg.lebOff (d + 1) - cfg.lebOff d - 1), BitVec.slt (cfg.sbyte j) 0#64 = false) ∧
  BitVec.slt (cfg.sbyte (cfg.lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cfg.cpDist d = 0 then
    BitVec.ult (cfg.dwAcc d + 92#64) (cfg.sbyte (cfg.lebOff (d + 1) - 1)) = true ∧ cfg.dwAcc d + 92#64 = cfg.decWord d
  else
    BitVec.ult (cfg.dwAcc d + 92#64) (cfg.sbyte (cfg.lebOff (d + 1) - 1)) = false ∧ cfg.cpDist d ≤ d ∧
      ((cfg.dwAcc d + 92#64) <<< 3) + BitVec.ofNat 64 (cfg.dstBase + 8 * d) = BitVec.ofNat 64 (cfg.dstBase + 8 * (d - cfg.cpDist d)) ∧
      (if cfg.cpDist d = 1 then
        cfg.sbyte (cfg.lebOff (d + 1) - 1) = 0xffffffffffffffa3#64 ∧ cfg.decWord (d - cfg.cpDist d) + 0x0300000000000000#64 = cfg.decWord d
      else
        cfg.sbyte (cfg.lebOff (d + 1) - 1) ≠ 0xffffffffffffffa3#64 ∧ cfg.decWord (d - cfg.cpDist d) = cfg.decWord d)) ∧
  True

end RdCfg

/-- Stream offset of dword `d` for `roWords` (`lebOff 103 = 250`). -/
def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51,
  52, 53, 55, 56, 57, 58, 60, 63, 66, 71, 80, 87, 97, 100, 102, 104,
  105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121,
  122, 123, 125, 126, 127, 128, 129, 130, 133, 134, 135, 136, 137, 138, 140, 142,
  143, 151, 160, 166, 173, 176, 181, 184, 193, 194, 195, 196, 197, 198, 199, 200,
  201, 202, 204, 205, 206, 207, 208, 209, 210, 212, 221, 230, 239, 240, 241, 242,
  243, 244, 245, 246, 247, 248, 249, 250
]

def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 32, 32, 32,
  32, 32, 32, 32, 32, 12, 0, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32,
  32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1
]

def vfRdCfg : RdCfg := {
  nDw := 103
  sLen := 250
  dstBase := 0xfffa70
  lebOffs := lebOffs
  cpDists := cpDists
  stream := vfData
  words := roWords
}

abbrev decWord (d : Nat) : Word := roWords.getD d 0

theorem vf_dwOk_all : ∀ d < 103, vfRdCfg.DwOk d := by decide +kernel
theorem vf_lebOff_0 : vfRdCfg.lebOff 0 = 0 := by decide
theorem vf_lebOff_end : vfRdCfg.lebOff 103 = 250 := by decide
theorem vf_dwStepsFrom_all : vfRdCfg.dwStepsFrom 0 103 = 1995 := by decide +kernel

/-! ### Helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem ofNat_ne' {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

private theorem ld_step {image : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hP : P s.pc) (hlo : VM_HI ≤ A)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, PSteps.step hf hs (by change SafeWord (s.getReg rs1 + signExtend12 0#12); rw [hA']; exact NibbleTail.safeRange_hi_1 hlo (by omega)) hP (PSteps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]


def rodecCode : List (BitVec 32) := [0x038e9e93#32, 0xfa300f13#32, 0xda820f93#32, 0x00000293#32, 0x00050383#32, 0x00150513#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x05c28e13#32, 0x007e6c63#32, 0x003e1e13#32, 0x006e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c33023#32, 0x00830313#32, 0xfdf362e3#32]
def rodecTail : List (BitVec 32) := rodecCode.drop 3

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 3
private def rdBlkD : List (BitVec 32) := (rodecTail.drop 0).take 1
private def rdBlkB : List (BitVec 32) := (rodecTail.drop 2).take 4
private def rdBlkT : List (BitVec 32) := (rodecTail.drop 6).take 2
private def rdBlkC : List (BitVec 32) := (rodecTail.drop 8).take 2
private def rdBlkE : List (BitVec 32) := (rodecTail.drop 11).take 1
private def rdBlkA : List (BitVec 32) := (rodecTail.drop 12).take 1
private def rdBlkW : List (BitVec 32) := (rodecTail.drop 13).take 3

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 4
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdPresP : regFilePreserved [.x29, .x30, .x31] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x5] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x10, .x5] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x28] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x28] rdSymC.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x28] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x6] rdSymW.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl

/-! ### Generic `Rodec` loop over `rodecTail` (shared between `roWords` and `msWords`) -/

/-- One stream byte: `lb t2, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {P : Word → Prop} {Q : Word} (htail : CodeAt image Q rodecTail)
    (hP : ∀ i < 16, P (Q + BitVec.ofNat 64 (4 * i))) (cfg : RdCfg)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + cfg.sLen ≤ 0x1000000)
    (s : MachineState) (j : Nat) (hj : j < cfg.sLen) (hpc : s.pc = Q + 4#64)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 (srcBase + j))
    (hb : s.getByte (BitVec.ofNat 64 (srcBase + j)) = cfg.stream.getD j 0#8) :
    ∃ t, PSteps image P s 5 5 t ∧
      t.pc = (if BitVec.slt (cfg.sbyte j) 0#64 = true then Q + 24#64 else Q + 4#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + (j + 1)) ∧
      t.getReg .x5 = cfg.accStep (s.getReg .x5) j ∧
      t.getReg .x7 = cfg.sbyte j ∧
      RegsPreserved [.x10, .x5, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x10 0#12)) := by
    rw [CodeAt.fetch_at htail 1 0x00050383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := NibbleTail.PSteps.of_lb (P := P) (by rw [hpc]; exact hP 1 (by decide)) hf hv
    (by rw [haddr]; exact NibbleTail.safeRange_hi_1 (by unfold VM_HI at hsb_lo ⊢; omega) (by omega))
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = Q + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = cfg.sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_psteps_reloc rdSymB rdIndepB (CodeAt.sub htail 2 4 (by decide))
    (NibbleTail.hP_sub (k := 2) (m := 4) hP (by decide)) s1 hs1pc (by simp [Result.obligsSafe, rdSymB.res, Oblig.allSafe])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((Q + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x10, .x5] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, PSteps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_7]
    by_cases hc : BitVec.slt (cfg.sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x10 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x5 (by decide), hs1_7]
    rfl
  · rw [hregB .x7 (by decide), hs1_7]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {P : Word → Prop} {Q : Word} (htail : CodeAt image Q rodecTail)
    (hP : ∀ i < 16, P (Q + BitVec.ofNat 64 (4 * i))) (cfg : RdCfg)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + cfg.sLen ≤ 0x1000000)
    (e : Nat) (he : e ≤ cfg.sLen) (hlast : BitVec.slt (cfg.sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (cfg.sbyte j') 0#64 = false) →
      s.pc = Q + 4#64 → s.getReg .x10 = BitVec.ofNat 64 (srcBase + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (srcBase + i)) = cfg.stream.getD i 0#8) →
      ∃ t, PSteps image P s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = Q + 24#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 (srcBase + e) ∧
        t.getReg .x5 = cfg.accFrom (s.getReg .x5) j (n + 1) ∧
        t.getReg .x7 = cfg.sbyte (e - 1) ∧
        RegsPreserved [.x10, .x5, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht6, ht7, hreg, hmem⟩ :=
      rd_byte htail hP cfg srcBase hsb_lo hsb_hi s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht6]; rfl,
      by rw [ht7, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, _, hreg1, hmem1⟩ :=
      rd_byte htail hP cfg srcBase hsb_lo hsb_hi s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = Q + 4#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, PSteps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- From the last byte to the store: `t3` is dword `d`, a literal (`2` steps), a copy (`6`), or the
previous dword plus `3 <<< 56` (`7`). -/
private theorem rd_value {image : Image} {P : Word → Prop} {Q : Word} (htail : CodeAt image Q rodecTail)
    (hP : ∀ i < 16, P (Q + BitVec.ofNat 64 (4 * i))) (cfg : RdCfg)
    (hdst_lo : VM_HI ≤ cfg.dstBase) (hdst_hi : cfg.dstBase + 8 * cfg.nDw ≤ 0x1000000) (hdst8 : cfg.dstBase % 8 = 0)
    (d : Nat) (hd : d < cfg.nDw) (hok : cfg.DwOk d) (s : MachineState) (hpc : s.pc = Q + 24#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * d))
    (ha2 : s.getReg .x5 = cfg.dwAcc d) (ha4 : s.getReg .x7 = cfg.sbyte (cfg.lebOff (d + 1) - 1))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffa3#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (cfg.dstBase + 8 * k)) = cfg.decWord k) :
    ∃ t, PSteps image P s (2 + cfg.cpSteps d) (2 + cfg.cpSteps d) t ∧
      t.pc = Q + 52#64 ∧ t.getReg .x28 = cfg.decWord d ∧ RegsPreserved [.x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := hok
  have hstT := symRun_psteps_reloc rdSymT rdIndepT (CodeAt.sub htail 6 2 (by decide))
    (NibbleTail.hP_sub (k := 6) (m := 2) hP (by decide)) s (by rw [hpc]) (by simp [Result.obligsSafe, rdSymT.res, Oblig.allSafe])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((Q + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x28] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_28 : s1.getReg .x28 = cfg.dwAcc d + 92#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (cfg.dwAcc d + 92#64) (cfg.sbyte (cfg.lebOff (d + 1) - 1)) = true
      then Q + 52#64 else Q + 32#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (cfg.dwAcc d + 92#64) (cfg.sbyte (cfg.lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cfg.cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, PSteps.of_eq hstT (by simp [rdSymT.res, RdCfg.cpSteps, hcp]) (by simp [rdSymT.res, RdCfg.cpSteps, hcp]), hs1pc,
      by rw [hs1_28, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hcase⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    have hstC := symRun_psteps_reloc rdSymC rdIndepC (CodeAt.sub htail 8 2 (by decide))
      (NibbleTail.hP_sub (k := 8) (m := 2) hP (by decide)) s1 (by rw [hs1pc]) (by simp [Result.obligsSafe, rdSymC.res, Oblig.allSafe])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((Q + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = Q + 40#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (cfg.dstBase + 8 * (d - cfg.cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hregT .x6 (by decide), ha1]
      rfl
    obtain ⟨s3, hst3, hs3pc, hs3_28, hs3r, hs3m⟩ := ld_step (P := P) (s := s2) (rd := .x28) (rs1 := .x28)
      (A := cfg.dstBase + 8 * (d - cfg.cpDist d)) (by decide)
      (by rw [hs2pc]; exact hP 10 (by decide)) (by omega)
      (show fetch image s2 = some (.base (.LD .x28 .x28 0#12)) by
        rw [CodeAt.fetch_at htail 10 0x000e3e03#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_28 (by omega) (by omega)
    have hs3pc' : s3.pc = Q + 44#64 := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_28' : s3.getReg .x28 = cfg.decWord (d - cfg.cpDist d) := by
      rw [hs3_28, hmemC, hmemT, hwords _ (by omega)]
    have hreg3 : RegsPreserved [.x28] s s3 := fun r hr => by
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3m, hmemC, hmemT]
    have hs3_7 : s3.getReg .x7 = cfg.sbyte (cfg.lebOff (d + 1) - 1) := by rw [hreg3 .x7 (by decide), ha4]
    have hs3_30 : s3.getReg .x30 = 0xffffffffffffffa3#64 := by rw [hreg3 .x30 (by decide), h30]
    have hstE := symRun_psteps_reloc rdSymE rdIndepE (CodeAt.sub htail 11 1 (by decide))
      (NibbleTail.hP_sub (k := 11) (m := 1) hP (by decide)) s3 (by rw [hs3pc']) (by simp [Result.obligsSafe, rdSymE.res, Oblig.allSafe])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((Q + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if (cfg.sbyte (cfg.lebOff (d + 1) - 1) != 0xffffffffffffffa3#64) = true
        then Q + 52#64 else Q + 48#64 := by
      rw [hs4, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs3_7, hs3_30]
      by_cases hc : (cfg.sbyte (cfg.lebOff (d + 1) - 1) != 0xffffffffffffffa3#64) = true
      · simp only [hc, ↓reduceIte]; bv_omega
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
    have hs4_28 : s4.getReg .x28 = cfg.decWord (d - cfg.cpDist d) := by rw [hregE .x28 (by simp), hs3_28']
    have hreg4 : RegsPreserved [.x28] s s4 := fun r hr => by rw [hregE r (by simp), hreg3 r hr]
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemE, hmem3]
    by_cases hc1 : cfg.cpDist d = 1
    · rw [if_pos hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (cfg.sbyte (cfg.lebOff (d + 1) - 1) != 0xffffffffffffffa3#64) = false := by
        rw [hsb]; exact bne_self_eq_false _
      rw [hne, if_neg (by decide)] at hs4pc
      have hstA := symRun_psteps_reloc rdSymA rdIndepA (CodeAt.sub htail 12 1 (by decide))
        (NibbleTail.hP_sub (k := 12) (m := 1) hP (by decide)) s4 (by rw [hs4pc]) (by simp [Result.obligsSafe, rdSymA.res, Oblig.allSafe])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((Q + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x28] s4 s5 := SymState.regsPreserved rdPresA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilA s4 _
      have hs4_29 : s4.getReg .x29 = 0x0300000000000000#64 := by
        rw [hregE .x29 (by simp), hreg3 .x29 (by decide), h29]
      refine ⟨s5, PSteps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, RdCfg.cpSteps, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, RdCfg.cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs5, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
      · rw [hs5, SymState.toState_getReg]
        simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs4_28, hs4_29]
        exact hw
      · exact hreg4.trans hregA (fun _ h => h) (fun _ h => h)
      · intro a; rw [hmemA, hmem4]
    · rw [if_neg hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (cfg.sbyte (cfg.lebOff (d + 1) - 1) != 0xffffffffffffffa3#64) = true := bne_iff_ne.mpr hsb
      rw [if_pos hne] at hs4pc
      refine ⟨s4, PSteps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, RdCfg.cpSteps, hcp, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, RdCfg.cpSteps, hcp, hc1]), hs4pc, ?_, hreg4, hmem4⟩
      rw [hs4_28, hw]

/-- One dword: `li t0, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {P : Word → Prop} {Q : Word} (htail : CodeAt image Q rodecTail)
    (hP : ∀ i < 16, P (Q + BitVec.ofNat 64 (4 * i))) (cfg : RdCfg)
    (hdst_lo : VM_HI ≤ cfg.dstBase) (hdst_hi : cfg.dstBase + 8 * cfg.nDw ≤ 0x1000000) (hdst8 : cfg.dstBase % 8 = 0)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + cfg.sLen ≤ 0x1000000)
    (d : Nat) (hd : d < cfg.nDw) (hok : cfg.DwOk d) (s : MachineState) (hpc : s.pc = Q)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 (srcBase + cfg.lebOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * d))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffa3#64)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw))
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (cfg.dstBase + 8 * k)) = cfg.decWord k)
    (hbytes : ∀ i, cfg.lebOff d ≤ i → i < cfg.sLen →
      s.getByte (BitVec.ofNat 64 (srcBase + i)) = cfg.stream.getD i 0#8) :
    ∃ t, PSteps image P s (cfg.dwSteps d) (cfg.dwSteps d) t ∧
      t.pc = (if d + 1 < cfg.nDw then Q else Q + 64#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + cfg.lebOff (d + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (cfg.dstBase + 8 * d)) = cfg.decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (cfg.dstBase + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x6, .x5, .x7, .x28] s t := by
  have ⟨hlt, hle, hmsb, hlast, _, _⟩ := hok
  have hstD := symRun_psteps_reloc rdSymD rdIndepD (CodeAt.sub htail 0 1 (by decide))
    (NibbleTail.hP_sub (k := 0) (m := 1) hP (by decide)) s (by rw [hpc]; exact (BitVec.add_zero Q).symm)
    (by simp [Result.obligsSafe, rdSymD.res, Oblig.allSafe])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((Q + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = Q + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; exact NibbleTail.pc_reloc Q 4100#64 0#64 4#64 (by decide)
  have hs1_5 : s1.getReg .x5 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_5, hs2_7, hregB, hmemB⟩ :=
    rd_bytes htail hP cfg srcBase hsb_lo hsb_hi (cfg.lebOff (d + 1)) hle hlast (cfg.lebOff (d + 1) - cfg.lebOff d - 1) (cfg.lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x10 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_5, show cfg.lebOff (d + 1) - cfg.lebOff d - 1 + 1 = cfg.lebOff (d + 1) - cfg.lebOff d by omega] at hs2_5
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * d) := by rw [hregB .x6 (by decide), hregD .x6 (by decide), ha1]
  have hs2_29 : s2.getReg .x29 = 0x0300000000000000#64 := by rw [hregB .x29 (by decide), hregD .x29 (by decide), h29]
  have hs2_30 : s2.getReg .x30 = 0xffffffffffffffa3#64 := by rw [hregB .x30 (by decide), hregD .x30 (by decide), h30]
  have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw) := by rw [hregB .x31 (by decide), hregD .x31 (by decide), h31]
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value htail hP cfg hdst_lo hdst_hi hdst8 d hd hok s2 hs2pc hs2_6 hs2_5 hs2_7 hs2_29 hs2_30
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * d) := by rw [hregV .x6 (by decide), hs2_6]
  have hs3_2 : s3.getReg .x10 = BitVec.ofNat 64 (srcBase + cfg.lebOff (d + 1)) := by rw [hregV .x10 (by decide), hs2_2]
  have hs3_31 : s3.getReg .x31 = BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw) := by rw [hregV .x31 (by decide), hs2_31]
  have hstW := symRun_psteps_reloc rdSymW rdIndepW (CodeAt.sub htail 13 3 (by decide))
    (NibbleTail.hP_sub (k := 13) (m := 3) hP (by decide)) s3 (by rw [hs3pc]) (by
      simp only [Result.obligsSafe, rdSymW.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
      exact safeAccessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hdst_lo ⊢; omega)))
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((Q + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, PSteps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, RdCfg.dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, RdCfg.dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpc_raw : t.pc = (if BitVec.ult (s3.getReg .x6 + 8#64) (s3.getReg .x31) = true then 4044#64 else 4108#64) + (Q + 52#64 - 0x1000#64) := rfl
    rw [hpc_raw, hs3_6, hs3_31, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (cfg.dstBase + 8 * d + 8)) (BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw)) = decide (d + 1 < cfg.nDw) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [hult]
    by_cases hc : d + 1 < cfg.nDw
    · rw [if_pos hc, decide_eq_true hc, if_pos rfl]; simpa only [BitVec.add_zero] using NibbleTail.pc_reloc Q 4044#64 52#64 0#64 (by decide)
    · rw [if_neg hc, decide_eq_false hc, if_neg (by decide)]; exact NibbleTail.pc_reloc Q 4108#64 52#64 64#64 (by decide)
  · rw [hregW .x10 (by decide), hs3_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_6, bv_ofNat_add]; congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ↓reduceIte, hs3_28]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x10, .x6, .x5, .x7, .x28]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x10, .x6, .x5, .x7, .x28]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne (cfg : RdCfg) {k d : Nat} (hdst_hi : cfg.dstBase + 8 * cfg.nDw ≤ 0x1000000)
    (hk : k ≠ d) (hd : d < cfg.nDw) (hk' : k < cfg.nDw) :
    BitVec.ofNat 64 (cfg.dstBase + 8 * k) ≠ BitVec.ofNat 64 (cfg.dstBase + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves stream bytes untouched when stream and destination are disjoint. -/
private theorem data_byte_of_store (cfg : RdCfg) {s t : MachineState} {srcBase d : Nat}
    (hdisj : srcBase + cfg.sLen ≤ cfg.dstBase ∨ cfg.dstBase + 8 * cfg.nDw ≤ srcBase)
    (hsb_hi : srcBase + cfg.sLen ≤ 0x1000000) (hdst_hi : cfg.dstBase + 8 * cfg.nDw ≤ 0x1000000) (hd : d < cfg.nDw)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (cfg.dstBase + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi' : i < cfg.sLen) :
    t.getByte (BitVec.ofNat 64 (srcBase + i)) = s.getByte (BitVec.ofNat 64 (srcBase + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    rcases hdisj with h | h <;> omega)]

/-- Generic loop over dwords `d .. cfg.nDw - 1` of `rodecTail`. -/
theorem rd_loop_cfg {image : Image} {P : Word → Prop} {Q : Word} (htail : CodeAt image Q rodecTail)
    (hP : ∀ i < 16, P (Q + BitVec.ofNat 64 (4 * i))) (cfg : RdCfg)
    (hdst_lo : VM_HI ≤ cfg.dstBase) (hdst_hi : cfg.dstBase + 8 * cfg.nDw ≤ 0x1000000) (hdst8 : cfg.dstBase % 8 = 0)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + cfg.sLen ≤ 0x1000000)
    (hdisj : srcBase + cfg.sLen ≤ cfg.dstBase ∨ cfg.dstBase + 8 * cfg.nDw ≤ srcBase)
    (hok : ∀ d < cfg.nDw, cfg.DwOk d) (hlenEnd : cfg.lebOff cfg.nDw = cfg.sLen) :
    ∀ n d (s : MachineState), d + n + 1 = cfg.nDw → s.pc = Q →
      s.getReg .x10 = BitVec.ofNat 64 (srcBase + cfg.lebOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * d) →
      s.getReg .x29 = 0x0300000000000000#64 → s.getReg .x30 = 0xffffffffffffffa3#64 →
      s.getReg .x31 = BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw) →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (cfg.dstBase + 8 * k)) = cfg.decWord k) →
      (∀ i, cfg.lebOff d ≤ i → i < cfg.sLen →
        s.getByte (BitVec.ofNat 64 (srcBase + i)) = cfg.stream.getD i 0#8) →
      ∃ t, PSteps image P s (cfg.dwStepsFrom d (n + 1)) (cfg.dwStepsFrom d (n + 1)) t ∧
        t.pc = Q + 64#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (srcBase + cfg.sLen) ∧
        t.getReg .x6 = BitVec.ofNat 64 (cfg.dstBase + 8 * cfg.nDw) ∧
        (∀ k < cfg.nDw, t.getMem (BitVec.ofNat 64 (cfg.dstBase + 8 * k)) = cfg.decWord k) ∧
        (∀ a : Word, (a.toNat < cfg.dstBase ∨ cfg.dstBase + 8 * cfg.nDw ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x10, .x6, .x5, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    have hlt : d < cfg.nDw := by omega
    have hnd : d + 1 = cfg.nDw := by omega
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ :=
      rd_dword htail hP cfg hdst_lo hdst_hi hdst8 srcBase hsb_lo hsb_hi d hlt (hok d hlt) s hpc hsp ha1 h29 h30 h31 hwords hbytes
    refine ⟨t, hst, by rw [htpc, if_neg (by omega)], by rw [ht2, hnd, hlenEnd], by rw [ht5, hnd], ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = d
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne cfg hdst_hi hk5 hlt hk)]; exact hwords k (by omega)
    · intro a ha; exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    have hlt : d < cfg.nDw := by omega
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, ht1w, ht1m, hreg1⟩ :=
      rd_dword htail hP cfg hdst_lo hdst_hi hdst8 srcBase hsb_lo hsb_hi d hlt (hok d hlt) s hpc hsp ha1 h29 h30 h31 hwords hbytes
    have ht1pc' : t1.pc = Q := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30]) (by rw [hreg1 .x31 (by decide), h31])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne cfg hdst_hi hkd hlt (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store cfg hdisj hsb_hi hdst_hi hlt ht1m i h2]
        have hmono := (hok d hlt).1
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht5, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-- Full specification of `rodecCode` for `roWords` (`103` dwords from `srcBase`, `1,998` cycles). -/
theorem rd_run_psteps {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hdisj : srcBase + 250 ≤ 0xfffa70 ∨ 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 250 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffa70#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (h29 : (s.getReg .x29).toNat % 256 = 3)
    (hsrc : ∀ i < 250, s.getByte (BitVec.ofNat 64 (srcBase + i)) = vfData.getD i 0#8) :
    ∃ t, PSteps image P s 1998 1998 t ∧ t.pc = R + 76#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 250) ∧
      t.getReg .x6 = 0xfffda8#64 ∧
      (∀ k < 103, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffda8 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x6, .x5, .x7, .x28, .x29, .x30, .x31] s t := by
  have hstP := symRun_psteps_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 3 (by decide)) (NibbleTail.hP_sub (k := 0) (m := 3) hP (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligsSafe, rdSymP.res, Oblig.allSafe])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; exact NibbleTail.pc_reloc R 4108#64 0#64 12#64 (by decide)
  have hregP : RegsPreserved [.x29, .x30, .x31] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_29 : s1.getReg .x29 = 0x0300000000000000#64 := by
    change s.getReg .x29 <<< 56 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h56 : i < 56
    · have ht : Nat.testBit 0x0300000000000000 i = false := by
        revert i h56; decide +kernel
      simp [show ¬(56 ≤ i) by omega, ht]
    · have ht : Nat.testBit (s.getReg .x29).toNat (i - 56) = Nat.testBit ((s.getReg .x29).toNat % 2 ^ 8) (i - 56) := by
        rw [Nat.testBit_mod_two_pow]; simp [show i - 56 < 8 by omega]
      simp only [BitVec.getLsbD]
      rw [ht, show (2 : Nat) ^ 8 = 256 by decide, h29]
      clear ht h29; revert i h56; decide +kernel
  have hs1_30 : s1.getReg .x30 = 0xffffffffffffffa3#64 := by rw [hs1, SymState.toState_getReg]; rfl
  have hs1_31 : s1.getReg .x31 = 0xfffda8#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hx15]; rfl
  have htail : CodeAt image (R + 12#64) rodecTail := by
    have h := CodeAt.sub hcode 3 16 (by decide)
    have he : (rodecCode.drop 3).take 16 = rodecTail := by decide +kernel
    rwa [he] at h
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_6, hs2w, hs2m, hregL⟩ :=
    rd_loop_cfg htail (NibbleTail.hP_sub (k := 3) (m := 16) hP (by decide)) vfRdCfg
      (by decide) (by decide) (by decide) srcBase hsb_lo hsb_hi
      (by rcases hdisj with h | h <;> [left; right] <;> exact h) vf_dwOk_all vf_lebOff_end
      102 0 s1 rfl hs1pc
      (by rw [hregP .x10 (by decide), hsp]; rfl)
      (by rw [hregP .x6 (by decide), hx6]; rfl)
      hs1_29 hs1_30 hs1_31 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hsrc i h2)
  refine ⟨s2, PSteps.of_eq (hstP.trans hstL) (by rw [show vfRdCfg.dwStepsFrom 0 103 = 1995 from vf_dwStepsFrom_all]; rfl)
      (by rw [show vfRdCfg.dwStepsFrom 0 103 = 1995 from vf_dwStepsFrom_all]; rfl),
    hs2pc.trans (NibbleTail.pc_add_const R 12#64 64#64 76#64 (by decide)),
    hs2_2, hs2_6, hs2w, fun a ha => (hs2m a ha).trans (hmemP a), ?_⟩
  exact hregP.trans hregL (by decide) (by decide)

/-- `Steps` wrapper for `rd_run_psteps` (`P = fun _ => True`). -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (srcBase : Nat) (hsb_lo : VM_HI ≤ srcBase) (hdisj : srcBase + 250 ≤ 0xfffa70 ∨ 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 250 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffa70#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (h29 : (s.getReg .x29).toNat % 256 = 3)
    (hsrc : ∀ i < 250, s.getByte (BitVec.ofNat 64 (srcBase + i)) = vfData.getD i 0#8) :
    ∃ t, Steps image s 1998 1998 t ∧ t.pc = R + 76#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 250) ∧
      t.getReg .x6 = 0xfffda8#64 ∧
      (∀ k < 103, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffda8 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x6, .x5, .x7, .x28, .x29, .x30, .x31] s t := by
  obtain ⟨t, st, rest⟩ := rd_run_psteps (P := fun _ => True) hcode (fun _ _ => trivial)
    srcBase hsb_lo hdisj hsb_hi s hpc hsp hx6 hx15 h29 hsrc
  exact ⟨t, st.toSteps, rest⟩

end ShrincsGolfCandidate.S2769.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

@[local simp] private theorem pcReg (s : MachineState) (p q : Word) (r : Reg) (v : Word) :
    ((s.setPC p).setReg r v).setPC q = (s.setReg r v).setPC q := by cases r <;> rfl

@[local simp] private theorem pcPC (s : MachineState) (p q : Word) :
    (s.setPC p).setPC q = s.setPC q := rfl

@[local simp] private theorem regReg (s : MachineState) (r : Reg) (v w : Word) :
    (s.setReg r v).setReg r w = s.setReg r w := by
  cases s
  cases r <;> simp [MachineState.setReg] <;> funext i <;> split <;> simp_all

attribute [local simp] getByte_setPC getByte_setReg

def eventCode : List (BitVec 32) :=
  [0x01d31c63#32, 0x00054383#32, 0x007e0e33#32, 0x00154e83#32, 0x01d30eb3#32, 0x00250513#32]

def eventWrite (s : MachineState) : MachineState :=
  let event := s.getReg .x10
  let delta := (s.getByte event).zeroExtend 64
  let gap := (s.getByte (event + 1#64)).zeroExtend 64
  let s := (s.setReg .x7 delta).setReg .x28 (s.getReg .x28 + delta)
  let s := (s.setReg .x29 (s.getReg .x6 + gap)).setReg .x10 (event + 2#64)
  s.setPC (s.pc + 24#64)

theorem skipEvent {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (hskip : s.getReg .x6 ≠ s.getReg .x29) :
    PSteps img P s 1 1 (s.setPC (pc + 24#64)) := by
  have hf : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  refine PSteps.step hf ?_ trivial (by rw [hpc]; simpa using hP 0 (by decide)) (PSteps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hskip, hpc, signExtend13]

theorem applyEvent {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (hevent : s.getReg .x6 = s.getReg .x29)
    (hdelta : accessValid (s.getReg .x10) 1 = true)
    (hgap : accessValid (s.getReg .x10 + 1#64) 1 = true)
    (hlo : VM_HI ≤ (s.getReg .x10).toNat) (hsrc : (s.getReg .x10).toNat + 2 ≤ MEMORY_BYTES) :
    PSteps img P s 6 6 (eventWrite s) := by
  let s1 := s.setPC (pc + 4#64)
  have f0 : fetch img s = some (.base (.BNE .x6 .x29 24#13)) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  have st0 : PSteps img P s 1 1 s1 := by
    refine PSteps.step f0 ?_ trivial (by rw [hpc]; simpa using hP 0 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hevent, hpc, s1]
  let event := s.getReg .x10
  let delta := (s.getByte event).zeroExtend 64
  let gap := (s.getByte (event + 1#64)).zeroExtend 64
  let s2 := (s.setReg .x7 delta).setPC (pc + 8#64)
  have f1 : fetch img s1 = some (.base (.LBU .x7 .x10 0#12)) := by
    rw [CodeAt.fetch_at hcode 1 _ rfl s1 (by rfl)]; rfl
  have st1 : PSteps img P s1 1 1 s2 := by
    have hvalid : accessValid (s1.getReg .x10 + signExtend12 0#12) 1 = true := by
      simpa [s1, signExtend12] using hdelta
    simpa [s1, s2, delta, event, signExtend12, BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 from rfl] using PSteps.of_lbu (P := P) (by simp [s1]; exact hP 1 (by decide)) f1 hvalid (by simp [s1, signExtend12]; exact Or.inr hlo)
  let s3 := ((s.setReg .x7 delta).setReg .x28 (s.getReg .x28 + delta)).setPC (pc + 12#64)
  have f2 : fetch img s2 = some (.base (.ADD .x28 .x28 .x7)) := by
    rw [CodeAt.fetch_at hcode 2 _ rfl s2 (by rfl)]; rfl
  have st2 : PSteps img P s2 1 1 s3 := by
    refine PSteps.step f2 ?_ trivial (by simp [s2]; exact hP 2 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s2, s3, pc_add_const pc 8#64 4#64 12#64 rfl]
  let s4 := (s3.setReg .x29 gap).setPC (pc + 16#64)
  have f3 : fetch img s3 = some (.base (.LBU .x29 .x10 1#12)) := by
    rw [CodeAt.fetch_at hcode 3 _ rfl s3 (by rfl)]; rfl
  have st3 : PSteps img P s3 1 1 s4 := by
    have hvalid : accessValid (s3.getReg .x10 + signExtend12 1#12) 1 = true := by
      simpa [s3, signExtend12] using hgap
    simpa [s4, s3, gap, event, signExtend12, pc_add_const pc 12#64 4#64 16#64 rfl] using PSteps.of_lbu (P := P) (by simp [s3]; exact hP 3 (by decide)) f3 hvalid (by simp [s3, signExtend12]; exact Or.inr (by rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl]; unfold MEMORY_BYTES at hsrc; omega))
  let s5 := (s3.setReg .x29 (s.getReg .x6 + gap)).setPC (pc + 20#64)
  have f4 : fetch img s4 = some (.base (.ADD .x29 .x6 .x29)) := by
    rw [CodeAt.fetch_at hcode 4 _ rfl s4 (by rfl)]; rfl
  have st4 : PSteps img P s4 1 1 s5 := by
    refine PSteps.step f4 ?_ trivial (by simp [s4]; exact hP 4 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s4, s5, s3, pc_add_const pc 16#64 4#64 20#64 rfl]
  have f5 : fetch img s5 = some (.base (.ADDI .x10 .x10 2#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ rfl s5 (by rfl)]; rfl
  have st5 : PSteps img P s5 1 1 (eventWrite s) := by
    refine PSteps.step f5 ?_ trivial (by simp [s5]; exact hP 5 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, s5, s3, eventWrite,
      signExtend12, event, delta, gap, hpc, pc_add_const pc 20#64 4#64 24#64 rfl]
  exact (((((st0.trans st1).trans st2).trans st3).trans st4).trans st5)

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

def eventOff : Nat → Nat
  | 0 => 0xbb
  | 1 => 0x1ba
  | 2 => 0x21e
  | 3 => 0x2b0
  | 4 => 0x2c8
  | 5 => 0x2de
  | 6 => 0x2f0
  | _ => 0x313

def eventAddr (base0 p : Nat) : Nat := base0 + eventOff p

def cursor (base0 addr : Nat) : Nat :=
  if addr ≤ eventAddr base0 0 then 0
  else if addr ≤ eventAddr base0 1 then 1
  else if addr ≤ eventAddr base0 2 then 2
  else if addr ≤ eventAddr base0 3 then 3
  else if addr ≤ eventAddr base0 4 then 4
  else if addr ≤ eventAddr base0 5 then 5
  else if addr ≤ eventAddr base0 6 then 6
  else 7

def eventData : List Byte := [3#8, 255#8, 0#8, 100#8, 1#8, 146#8, 1#8, 24#8, 2#8, 22#8, 3#8, 18#8, 4#8, 35#8]

def deltaAt (base0 addr : Nat) : Word :=
  let p := cursor base0 addr
  if p < 7 ∧ addr = eventAddr base0 p then (eventData.getD (2 * p) 0#8).zeroExtend 64 else 0#64

theorem cursor_step (base0 addr : Nat) :
    cursor base0 (addr + 1) = cursor base0 addr +
      if cursor base0 addr < 7 ∧ addr = eventAddr base0 (cursor base0 addr) then 1 else 0 := by
  unfold cursor
  simp only [eventAddr, eventOff]
  by_cases h0 : addr < base0 + 0xbb
  · simp [show addr + 1 ≤ base0 + 0xbb by omega, show addr ≤ base0 + 0xbb by omega, show addr ≠ base0 + 0xbb by omega]
  by_cases h0e : addr = base0 + 0xbb
  · subst h0e; simp [show ¬(base0 + 0xbb + 1 ≤ base0 + 0xbb) by omega, show base0 + 0xbb + 1 ≤ base0 + 0x1ba by omega]
  by_cases h1 : addr < base0 + 0x1ba
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show addr + 1 ≤ base0 + 0x1ba by omega, show addr ≤ base0 + 0x1ba by omega, show addr ≠ base0 + 0x1ba by omega]
  by_cases h1e : addr = base0 + 0x1ba
  · subst h1e; simp [show ¬(base0 + 0x1ba + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x1ba ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x1ba + 1 ≤ base0 + 0x1ba) by omega, show base0 + 0x1ba + 1 ≤ base0 + 0x21e by omega]
  by_cases h2 : addr < base0 + 0x21e
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show addr + 1 ≤ base0 + 0x21e by omega, show addr ≤ base0 + 0x21e by omega, show addr ≠ base0 + 0x21e by omega]
  by_cases h2e : addr = base0 + 0x21e
  · subst h2e; simp [show ¬(base0 + 0x21e + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x21e ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x21e + 1 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x21e ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x21e + 1 ≤ base0 + 0x21e) by omega, show base0 + 0x21e + 1 ≤ base0 + 0x2b0 by omega]
  by_cases h3 : addr < base0 + 0x2b0
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show ¬addr + 1 ≤ base0 + 0x21e by omega, show ¬addr ≤ base0 + 0x21e by omega, show addr + 1 ≤ base0 + 0x2b0 by omega, show addr ≤ base0 + 0x2b0 by omega, show addr ≠ base0 + 0x2b0 by omega]
  by_cases h3e : addr = base0 + 0x2b0
  · subst h3e; simp [show ¬(base0 + 0x2b0 + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2b0 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2b0 + 1 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2b0 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2b0 + 1 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2b0 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2b0 + 1 ≤ base0 + 0x2b0) by omega, show base0 + 0x2b0 + 1 ≤ base0 + 0x2c8 by omega]
  by_cases h4 : addr < base0 + 0x2c8
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show ¬addr + 1 ≤ base0 + 0x21e by omega, show ¬addr ≤ base0 + 0x21e by omega, show ¬addr + 1 ≤ base0 + 0x2b0 by omega, show ¬addr ≤ base0 + 0x2b0 by omega, show addr + 1 ≤ base0 + 0x2c8 by omega, show addr ≤ base0 + 0x2c8 by omega, show addr ≠ base0 + 0x2c8 by omega]
  by_cases h4e : addr = base0 + 0x2c8
  · subst h4e; simp [show ¬(base0 + 0x2c8 + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2c8 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2c8 + 1 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2c8 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2c8 + 1 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2c8 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2c8 + 1 ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2c8 ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2c8 + 1 ≤ base0 + 0x2c8) by omega, show base0 + 0x2c8 + 1 ≤ base0 + 0x2de by omega]
  by_cases h5 : addr < base0 + 0x2de
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show ¬addr + 1 ≤ base0 + 0x21e by omega, show ¬addr ≤ base0 + 0x21e by omega, show ¬addr + 1 ≤ base0 + 0x2b0 by omega, show ¬addr ≤ base0 + 0x2b0 by omega, show ¬addr + 1 ≤ base0 + 0x2c8 by omega, show ¬addr ≤ base0 + 0x2c8 by omega, show addr + 1 ≤ base0 + 0x2de by omega, show addr ≤ base0 + 0x2de by omega, show addr ≠ base0 + 0x2de by omega]
  by_cases h5e : addr = base0 + 0x2de
  · subst h5e; simp [show ¬(base0 + 0x2de + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2de ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2de + 1 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2de ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2de + 1 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2de ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2de + 1 ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2de ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2de + 1 ≤ base0 + 0x2c8) by omega, show ¬(base0 + 0x2de ≤ base0 + 0x2c8) by omega, show ¬(base0 + 0x2de + 1 ≤ base0 + 0x2de) by omega, show base0 + 0x2de + 1 ≤ base0 + 0x2f0 by omega]
  by_cases h6 : addr < base0 + 0x2f0
  · simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show ¬addr + 1 ≤ base0 + 0x21e by omega, show ¬addr ≤ base0 + 0x21e by omega, show ¬addr + 1 ≤ base0 + 0x2b0 by omega, show ¬addr ≤ base0 + 0x2b0 by omega, show ¬addr + 1 ≤ base0 + 0x2c8 by omega, show ¬addr ≤ base0 + 0x2c8 by omega, show ¬addr + 1 ≤ base0 + 0x2de by omega, show ¬addr ≤ base0 + 0x2de by omega, show addr + 1 ≤ base0 + 0x2f0 by omega, show addr ≤ base0 + 0x2f0 by omega, show addr ≠ base0 + 0x2f0 by omega]
  by_cases h6e : addr = base0 + 0x2f0
  · subst h6e; simp [show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0xbb) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0x1ba) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0x21e) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0x2b0) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x2c8) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0x2c8) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x2de) by omega, show ¬(base0 + 0x2f0 ≤ base0 + 0x2de) by omega, show ¬(base0 + 0x2f0 + 1 ≤ base0 + 0x2f0) by omega]
  simp [show ¬addr + 1 ≤ base0 + 0xbb by omega, show ¬addr ≤ base0 + 0xbb by omega, show ¬addr + 1 ≤ base0 + 0x1ba by omega, show ¬addr ≤ base0 + 0x1ba by omega, show ¬addr + 1 ≤ base0 + 0x21e by omega, show ¬addr ≤ base0 + 0x21e by omega, show ¬addr + 1 ≤ base0 + 0x2b0 by omega, show ¬addr ≤ base0 + 0x2b0 by omega, show ¬addr + 1 ≤ base0 + 0x2c8 by omega, show ¬addr ≤ base0 + 0x2c8 by omega, show ¬addr + 1 ≤ base0 + 0x2de by omega, show ¬addr ≤ base0 + 0x2de by omega, show ¬addr + 1 ≤ base0 + 0x2f0 by omega, show ¬addr ≤ base0 + 0x2f0 by omega]

theorem cursor_event (base0 addr : Nat) (hevent : addr = eventAddr base0 (cursor base0 addr)) (hsent : addr ≠ eventAddr base0 7) :
    cursor base0 addr < 7 := by
  unfold cursor at *
  simp only [eventAddr, eventOff] at *
  split_ifs at hevent ⊢ <;> simp_all

theorem cursor_bounds (base0 addr : Nat) : cursor base0 addr ≤ 7 := by
  unfold cursor
  split_ifs <;> decide

private theorem eventOff_gap (p : Fin 7) :
    eventOff p + (eventData.getD (2 * p + 1) 0#8).toNat = eventOff (p + 1) := by
  decide +kernel +revert

theorem event_gap (base0 : Nat) (p : Fin 7) :
    eventAddr base0 p + (eventData.getD (2 * p + 1) 0#8).toNat = eventAddr base0 (p + 1) := by
  have hg := eventOff_gap p
  simp only [eventAddr] at *
  omega

theorem event_addr_lt (base0 p : Nat) (hb : base0 + 0x313 < MEMORY_BYTES) : eventAddr base0 p < MEMORY_BYTES := by
  cases p with
  | zero => simp [eventAddr, eventOff]; omega
  | succ p =>
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [eventAddr, eventOff]; omega


def EventState (base0 src addr : Nat) (s : MachineState) : Prop :=
  s.getReg .x10 = BitVec.ofNat 64 (src + 2 * cursor base0 addr) ∧
  s.getReg .x29 = BitVec.ofNat 64 (eventAddr base0 (cursor base0 addr))

def eventCycles (base0 addr : Nat) : Nat :=
  if cursor base0 addr < 7 ∧ addr = eventAddr base0 (cursor base0 addr) then 6 else 1

theorem cursor_mono (base0 : Nat) : Monotone (cursor base0) := by
  intro a b hab
  have h1 : ∀ n, cursor base0 n ≤ cursor base0 (n + 1) := fun n => by rw [cursor_step]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (Nat.le_add_right a k)).trans (h1 (a + k))

theorem eventCycles_eq (base0 addr : Nat) :
    eventCycles base0 addr = 1 + 5 * (cursor base0 (addr + 1) - cursor base0 addr) := by
  rw [cursor_step]
  unfold eventCycles
  split_ifs <;> omega

theorem eventTransition {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (base0 src addr : Nat)
    (hb_lt : base0 + 0x313 < MEMORY_BYTES)
    (hslo : VM_HI ≤ src) (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr base0 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState base0 src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, PSteps img P s (eventCycles base0 addr) (eventCycles base0 addr) t ∧ t.pc = pc + 24#64 ∧
      EventState base0 src (addr + 1) t ∧ t.getReg .x28 = s.getReg .x28 + deltaAt base0 addr ∧
      RegsPreserved [.x7, .x10, .x28, .x29] s t ∧ ∀ w, t.getMem w = s.getMem w := by
  obtain ⟨h10, h29⟩ := he
  by_cases hit : addr = eventAddr base0 (cursor base0 addr)
  · have hi := cursor_event base0 addr hit hSent
    have hh := And.intro hi hit
    have dst : s.getReg .x6 = s.getReg .x29 := h6.trans (hit ▸ h29.symm)
    have ptr : s.getReg .x10 + 1#64 = BitVec.ofNat 64 (src + (2 * cursor base0 addr + 1)) := by
      rw [h10, ← BitVec.ofNat_add]
      congr 1
    have vd : accessValid (s.getReg .x10) 1 = true := by
      rw [h10]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; have := cursor_bounds base0 addr; omega)]
      have := cursor_bounds base0 addr; omega
    have vg : accessValid (s.getReg .x10 + 1#64) 1 = true := by
      rw [ptr]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; have := cursor_bounds base0 addr; omega)]
      have := cursor_bounds base0 addr; omega
    have hd := hsData (2 * cursor base0 addr) (by omega)
    have hg := hsData (2 * cursor base0 addr + 1) (by omega)
    have nxt : cursor base0 (addr + 1) = cursor base0 addr + 1 := by rw [cursor_step, if_pos hh]
    refine ⟨eventWrite s, by rw [eventCycles, if_pos hh]; exact applyEvent hcode hP s hpc dst vd vg (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega) (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega),
      by simp [eventWrite, hpc], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [eventWrite, h10, nxt]
      rw [← BitVec.ofNat_add]
      congr 1
    · simp [eventWrite, h6, ptr, hg, nxt]
      have widened (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_zext64, bv_ofNat_toNat_of_lt (by have := b.isLt; omega)]
      change BitVec.ofNat 64 addr + (eventData.getD (2 * cursor base0 addr + 1) 0#8).zeroExtend 64 = _
      rw [widened, ← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      exact (congrArg (· + (eventData.getD (2 * cursor base0 addr + 1) 0#8).toNat) hit).trans
        (event_gap base0 ⟨cursor base0 addr, hi⟩)
    · rw [deltaAt, if_pos hh]
      simp [eventWrite, h10, hd]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [eventWrite, getReg_setPC_simp, getReg_setReg_simp]
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    · intro w
      simp [eventWrite, MachineState.getMem_setReg, MachineState.getMem_setPC]
  · have hn : ¬ (cursor base0 addr < 7 ∧ addr = eventAddr base0 (cursor base0 addr)) := fun h => hit h.2
    have dst : s.getReg .x6 ≠ s.getReg .x29 := by
      rw [h6, h29]
      apply ofNat_ne hit
      · unfold MEMORY_BYTES at ha
        omega
      · have hb := event_addr_lt base0 (cursor base0 addr) hb_lt
        unfold MEMORY_BYTES at hb
        omega
    have nxt : cursor base0 (addr + 1) = cursor base0 addr := by rw [cursor_step, if_neg hn, Nat.add_zero]
    exact ⟨s.setPC (pc + 24#64), by simpa [eventCycles, hn] using skipEvent hcode hP s hpc dst,
      rfl, by simpa [EventState, nxt] using And.intro h10 h29, by simp [deltaAt, hn],
      setPC_regsPreserved _ _ _, fun _ => rfl⟩


end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

def bitCode : List (BitVec 32) :=
  [0x0012f393#32, 0x007e0e33#32] ++ eventCode ++
    [0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0xfd129ae3#32]

private def prepCode := bitCode.take 2
private def tailCode := bitCode.drop 9

shrincs_block bitPrep := symRun {} prepCode 0x1000#64 3
shrincs_block bitTail := symRun {} tailCode 0x1000#64 5

private theorem indepPrep : allPcIndep prepCode = true := rfl
private theorem indepTail : allPcIndep tailCode = true := rfl

theorem bitStep {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 12, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (base0 src addr : Nat)
    (hb_lt : base0 + 0x313 < MEMORY_BYTES)
    (hslo : VM_HI ≤ src) (halo : VM_HI ≤ addr)
    (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr base0 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState base0 src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, PSteps img P s (6 + eventCycles base0 addr) (6 + eventCycles base0 addr) t ∧
      t.pc = (if s.getReg .x5 >>> 1 = s.getReg .x17 then pc + 48#64 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (addr + 1) ∧
      t.getReg .x5 = s.getReg .x5 >>> 1 ∧
      t.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) + deltaAt base0 addr ∧
      EventState base0 src (addr + 1) t ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t ∧
      ∀ a, t.getMem a =
        (s.setByte (BitVec.ofNat 64 addr) ((t.getReg .x28).truncate 8)).getMem a := by
  have pcode : CodeAt img pc prepCode := by simpa [prepCode] using CodeAt.sub hcode 0 2 (by decide)
  have stP := symRun_psteps_reloc bitPrep indepPrep pcode (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [prepCode] at hi; omega)) s hpc trivial
  let u := bitPrep.res.st.toState s (bitPrep.res.pc.eval s + (pc - 0x1000#64))
  have pU : u.pc = pc + 8#64 := by
    change 4104#64 + (pc - 0x1000#64) = _
    simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)
  have rU : RegsPreserved [.x7, .x28] s u := SymState.regsPreserved (by decide) s _
  have mU : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) := rfl
  have ecode : CodeAt img (pc + 8#64) eventCode := CodeAt.sub hcode 2 6 (by decide)
  have heU : EventState base0 src addr u := ⟨(rU _ (by decide)).trans he.1, (rU _ (by decide)).trans he.2⟩
  obtain ⟨v, stE, pV, heV, v28, rV, mV⟩ := eventTransition ecode (hP_sub (k := 2) (m := 6) hP (by decide)) u pU base0 src addr hb_lt hslo hs ha hSent
    ((rU _ (by decide)).trans h6) heU (fun i hi => (getByte_of_memEq mU _).trans (hsData _ hi))
  have hpcV : v.pc = pc + 32#64 := pV.trans (pc_add_const pc 8#64 24#64 32#64 rfl)
  have h6V : v.getReg .x6 = BitVec.ofNat 64 addr := (rV _ (by decide)).trans ((rU _ (by decide)).trans h6)
  have hv : accessValid (v.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply accessValid_1
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]
    exact ha
  have fS : fetch img v = some (.base (.SB .x6 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ rfl v hpcV]; rfl
  have stS := PSteps.of_sb (P := P) (by rw [hpcV]; exact hP 8 (by decide)) fS hv (by rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact safeRange_hi_1 (by unfold VM_HI at halo ⊢; omega) (by unfold MEMORY_BYTES at ha; omega))
  let w := (v.setByte (v.getReg .x6 + signExtend12 0#12) ((v.getReg .x28).truncate 8)).setPC (v.pc + 4#64)
  have pW : w.pc = pc + 36#64 := by
    change v.pc + 4#64 = _
    rw [hpcV, pc_add_const pc 32#64 4#64 36#64 rfl]
  have rW : RegsPreserved [] v w := fun _ _ => rfl
  have tcode : CodeAt img (pc + 36#64) tailCode := CodeAt.sub hcode 9 3 (by decide)
  have stT := symRun_psteps_reloc bitTail indepTail tcode (hP_sub (k := 9) (m := 3) hP (by decide)) w pW trivial
  let t := bitTail.res.st.toState w (bitTail.res.pc.eval w + (pc + 36#64 - 0x1000#64))
  have rT : RegsPreserved [.x5, .x6] w t := SymState.regsPreserved (by decide) w _
  have mT : ∀ a, t.getMem a = w.getMem a := fun _ => rfl
  have w5 : w.getReg .x5 = s.getReg .x5 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have w17 : w.getReg .x17 = s.getReg .x17 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have t28 : t.getReg .x28 = v.getReg .x28 := (rT _ (by decide)).trans (rW _ (by decide))
  have joined := (((stP.trans stE).trans stS).trans stT)
  have H : 2 + eventCycles base0 addr + 1 + 3 = 6 + eventCycles base0 addr := by omega
  refine ⟨t, PSteps.of_eq joined H H, ?_, ?_, ?_, (t28.trans v28).trans (by rw [u28]), ?_, ?_, ?_⟩
  · have raw : t.pc =
        (if ((w.getReg .x5 >>> 1) != w.getReg .x17) = true then 4060#64 else 4108#64) +
          (pc + 36#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, bitTail.res, E.eval, BinOp.eval, CmpOp.eval]
    rw [raw, w5, w17]
    by_cases h : s.getReg .x5 >>> 1 = s.getReg .x17
    · simp [h, pc_reloc pc 4108#64 36#64 48#64 (by decide)]
    · simp [h, pc_reloc pc 4060#64 36#64 0#64 (by decide)]
  · have tv : t.getReg .x6 = w.getReg .x6 + 1#64 := rfl
    rw [tv, (rW .x6 (by decide)).trans h6V, ← BitVec.ofNat_add]
  · have tv : t.getReg .x5 = w.getReg .x5 >>> 1 := rfl
    rw [tv, w5]
  · exact ⟨((rT _ (by decide)).trans (rW _ (by decide))).trans heV.1,
      ((rT _ (by decide)).trans (rW _ (by decide))).trans heV.2⟩
  · let c : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
    change RegsPreserved c s t
    have rUV : RegsPreserved c s v := rU.trans rV (by decide) (by decide)
    have rUW : RegsPreserved c s w := rUV.trans rW (fun _ h => h) (by decide)
    exact rUW.trans rT (fun _ h => h) (by decide)
  · intro a
    rw [mT]
    simp only [w, MachineState.getMem_setPC, h6V, show signExtend12 0#12 = 0#64 from rfl,
      BitVec.add_zero, t28]
    unfold MachineState.setByte
    dsimp only
    by_cases h : a = alignToDword (BitVec.ofNat 64 addr)
    · rw [h, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, mV, mU]
    · rw [MachineState.getMem_setMem_ne h, MachineState.getMem_setMem_ne h, mV, mU]

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

private abbrev clobBit : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]

def maskShift (mask : Byte) (i : Nat) : Word :=
  BitVec.ofNat 64 (mask.toNat + 256) >>> i

private theorem marker_check :
    ∀ b : Fin 256, ∀ i : Fin 9,
      (BitVec.ofNat 64 (b.val + 256) >>> i.val) = 1#64 ↔ i.val = 8 := by
  decide +kernel

theorem maskShift_marker (mask : Byte) (i : Nat) (hi : i ≤ 8) :
    maskShift mask i = 1#64 ↔ i = 8 :=
  marker_check ⟨mask.toNat, mask.isLt⟩ ⟨i, by omega⟩

def byteAccum (base0 : Nat) (mask : Byte) (base : Nat) (start : Word) : Nat → Word
  | 0 => start
  | i + 1 => byteAccum base0 mask base start i + (maskShift mask i &&& 1#64) + deltaAt base0 (base + i)

def byteCycles (base0 base i n : Nat) : Nat :=
  7 * n + 5 * (cursor base0 (base + i + n) - cursor base0 (base + i))

theorem byteLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 12, P (pc + BitVec.ofNat 64 (4 * i)))
    (base0 src base : Nat) (mask : Byte) (start : Word) (hb_lt : base0 + 0x313 < MEMORY_BYTES)
    (hslo : VM_HI ≤ src) (hblo : VM_HI ≤ base) (hb_hi : base + 8 ≤ MEMORY_BYTES) (hs : src + 14 ≤ MEMORY_BYTES)
    (hb : base + 8 ≤ src ∨ src + 14 ≤ base) (hal : base % 8 = 0)
    (hSent : eventAddr base0 7 < base ∨ base + 8 ≤ eventAddr base0 7) :
    ∀ (n i : Nat) (s : MachineState), 0 < n → i + n = 8 → s.pc = pc →
    s.getReg .x6 = BitVec.ofNat 64 (base + i) → s.getReg .x5 = maskShift mask i →
    s.getReg .x17 = 1#64 → s.getReg .x28 = byteAccum base0 mask base start i →
    EventState base0 src (base + i) s →
    (∀ j < 14, s.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8) →
    (∀ j < i, s.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum base0 mask base start (j + 1)).truncate 8) →
    ∃ t, PSteps img P s (byteCycles base0 base i n) (byteCycles base0 base i n) t ∧ t.pc = pc + 48#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8) ∧ t.getReg .x28 = byteAccum base0 mask base start 8 ∧
      EventState base0 src (base + 8) t ∧ RegsPreserved clobBit s t ∧
      (∀ j < 8, t.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum base0 mask base start (j + 1)).truncate 8) ∧
      (∀ a, a.toNat < base ∨ base + 8 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro i s hn hi hp h6 h5 h17 h28 he hd hout
    have ha : base + i < MEMORY_BYTES := by unfold MEMORY_BYTES at hb_hi ⊢; omega
    have sent : base + i ≠ eventAddr base0 7 := by rcases hSent with h | h <;> omega
    obtain ⟨u, st, up, u6, u5, u28, eu, ru, mu⟩ := bitStep hcode hP s hp base0 src (base + i) hb_lt hslo (by unfold VM_HI at hblo ⊢; omega) hs ha sent h6 he hd
    have a1 : base + i + 1 = base + (i + 1) := by omega
    rw [a1] at u6 eu
    have shift : maskShift mask i >>> 1 = maskShift mask (i + 1) := by
      unfold maskShift
      rw [BitVec.shiftRight_add]
    rw [h5, shift, h17] at up
    rw [h5, shift] at u5
    rw [h28, h5] at u28
    change u.getReg .x28 = byteAccum base0 mask base start (i + 1) at u28
    have uOut j (hj : j < i + 1) : u.getByte (BitVec.ofNat 64 (base + j)) =
        (byteAccum base0 mask base start (j + 1)).truncate 8 := by
      rw [getByte_of_memEq mu]
      by_cases h : j = i
      · subst j
        rw [getByte_setByte_eq, u28]
      · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by unfold MEMORY_BYTES at ha; omega)
          (by unfold MEMORY_BYTES at ha; omega))]
        exact hout j (by omega)
    have uMem (a : Word) (hm : a.toNat < base ∨ base + 8 ≤ a.toNat) :
        u.getMem a = s.getMem a := by
      rw [mu]
      apply mem_outside_setByte hal (by unfold MEMORY_BYTES at hb_hi; omega) _ a hm
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]
      omega
    have uData j (hj : j < 14) : u.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8 := by
      rw [← hd j hj]
      unfold MachineState.getByte
      rw [uMem]
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      rcases hb with hb | hb
      · right; omega
      · left; have hdv : (src + j) / 8 * 8 ≤ src + j := Nat.div_mul_le_self (src + j) 8; omega
    have costSplit : 6 + eventCycles base0 (base + i) + byteCycles base0 base (i + 1) n =
        byteCycles base0 base i (n + 1) := by
      rw [eventCycles_eq, a1]
      unfold byteCycles
      have l := cursor_mono base0 (show base + i ≤ base + (i + 1) by omega)
      have r := cursor_mono base0 (show base + (i + 1) ≤ base + (i + 1) + n by omega)
      rw [show base + i + (n + 1) = base + (i + 1) + n by omega]
      omega
    cases n with
    | zero =>
      have hi8 : i + 1 = 8 := by omega
      have hh := (maskShift_marker mask (i + 1) (by omega)).2 hi8
      rw [if_pos hh] at up
      rw [hi8] at u6 eu u28 uOut
      refine ⟨u, PSteps.of_eq st ?_ ?_, up, u6, u28, eu, ru, uOut, uMem⟩ <;>
        simpa [byteCycles] using costSplit
    | succ n =>
      have hh : maskShift mask (i + 1) ≠ 1#64 := fun h =>
        (by omega : i + 1 ≠ 8) ((maskShift_marker mask (i + 1) (by omega)).1 h)
      rw [if_neg hh] at up
      obtain ⟨t, stT, tp, t6, t28, te, tr, tout, tm⟩ := ih (i + 1) u (by omega) (by omega)
        up u6 u5 ((ru _ (by decide)).trans h17) u28 eu uData uOut
      exact ⟨t, PSteps.of_eq (st.trans stT) costSplit costSplit, tp, t6, t28, te,
        ru.trans tr (fun _ h => h) (fun _ h => h), tout, fun a ha => (tm a ha).trans (uMem a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

private abbrev clobTable : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29]

def tableCode : List (BitVec 32) :=
  [0x00014283#32, 0x00110113#32, 0x1002e293#32] ++ bitCode ++ [0xfde312e3#32]

private def readMaskTail := (tableCode.drop 1).take 2
private def tableBranch := tableCode.drop 15

shrincs_block readMask := symRun {} readMaskTail 0x1000#64 3
shrincs_block repeatTable := symRun {} tableBranch 0x1000#64 2

def tableAccum (base0 : Nat) (masks : Nat → Byte) (base : Nat) : Nat → Word
  | 0 => 0#64
  | j + 1 => byteAccum base0 (masks j) (base + 8 * j) (tableAccum base0 masks base j) 8

def tableCell (base0 : Nat) (masks : Nat → Byte) (base j i : Nat) : Byte :=
  (byteAccum base0 (masks j) (base + 8 * j) (tableAccum base0 masks base j) (i + 1)).truncate 8

def tableCycles (base0 base j n : Nat) :=
  60 * n + 5 * (cursor base0 (base + 256) - cursor base0 (base + 8 * j))

private theorem shift0 (b : Byte) : b.zeroExtend 64 ||| 256#64 = maskShift b 0 := by
  revert b
  have check : ∀ i : Fin 256, (BitVec.ofNat 64 i.val ||| 256#64) = maskShift (BitVec.ofNat 8 i.val) 0 := by
    decide +kernel
  intro b
  have h := check ⟨b.toNat, b.isLt⟩
  have w : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_zext64, bv_ofNat_toNat_of_lt (by have := b.isLt; omega)]
  rw [w]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem tableLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableCode)
    (hP : ∀ i < 16, P (pc + BitVec.ofNat 64 (4 * i)))
    (base0 src masksBase base : Nat) (masks : Nat → Byte)
    (hb_lt : base0 + 0x313 < MEMORY_BYTES)
    (hblo : VM_HI ≤ base) (hb_hi : base + 256 ≤ MEMORY_BYTES) (hslo : VM_HI ≤ src) (hmlo : VM_HI ≤ masksBase)
    (hs : src + 14 ≤ MEMORY_BYTES) (hm : masksBase + 32 ≤ MEMORY_BYTES)
    (hSrc : base + 256 ≤ src ∨ src + 14 ≤ base) (hMasks : base + 256 ≤ masksBase ∨ masksBase + 32 ≤ base)
    (hal : base % 8 = 0) (hSent : eventAddr base0 7 < base ∨ base + 256 ≤ eventAddr base0 7) :
    ∀ n j (s : MachineState), 0 < n → j + n = 32 →
    s.pc = pc → s.getReg .x2 = BitVec.ofNat 64 (masksBase + j) →
    s.getReg .x6 = BitVec.ofNat 64 (base + 8 * j) → s.getReg .x17 = 1#64 →
    s.getReg .x28 = tableAccum base0 masks base j → s.getReg .x30 = BitVec.ofNat 64 (base + 256) →
    EventState base0 src (base + 8 * j) s →
    (∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) →
    (∀ i < 32, s.getByte (BitVec.ofNat 64 (masksBase + i)) = masks i) →
    (∀ k < j, ∀ i < 8, s.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell base0 masks base k i) →
    ∃ t, PSteps img P s (tableCycles base0 base j n) (tableCycles base0 base j n) t ∧ t.pc = pc + 64#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (masksBase + 32) ∧ t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      EventState base0 src (base + 256) t ∧ RegsPreserved clobTable s t ∧
      (∀ k < 32, ∀ i < 8, t.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell base0 masks base k i) ∧
      (∀ a, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro j s hn hj hpc h2 h6 h17 h28 h30 he hd hdata hout
    have fL : fetch img s = some (.base (.LBU .x5 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
    have hs2 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (masksBase + j) := by
      rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have vL : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
      rw [hs2]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
      omega
    let a := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have stL : PSteps img P s 1 1 a := PSteps.of_lbu (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) fL vL (by rw [hs2]; exact safeRange_hi_1 (by omega) (by unfold MEMORY_BYTES at hm; omega))
    have ap : a.pc = pc + 4#64 := by simp [a, hpc]
    have a5 : a.getReg .x5 = (masks j).zeroExtend 64 := by simp [a, hs2, hdata j (by omega)]
    have ar : RegsPreserved [.x5] s a := fun r hr => by
      simp only [a, getReg_setPC_simp, getReg_setReg_simp, List.mem_singleton] at hr ⊢
      simp [hr]
    have am : ∀ w, a.getMem w = s.getMem w := fun _ => rfl
    have pcode : CodeAt img (pc + 4#64) readMaskTail := CodeAt.sub hcode 1 2 (by decide)
    have stP := symRun_psteps_reloc readMask (by decide) pcode (hP_sub (k := 1) (m := 2) hP (by decide)) a ap trivial
    let b := readMask.res.st.toState a (readMask.res.pc.eval a + (pc + 4#64 - 0x1000#64))
    have bp : b.pc = pc + 12#64 := by
      exact pc_reloc pc 4104#64 4#64 12#64 (by decide)
    have b5 : b.getReg .x5 = maskShift (masks j) 0 := by
      change a.getReg .x5 ||| 256#64 = _
      rw [a5, shift0]
    have b2 : b.getReg .x2 = BitVec.ofNat 64 (masksBase + (j + 1)) := by
      change a.getReg .x2 + 1#64 = _
      rw [(ar _ (by decide)).trans h2, ← BitVec.ofNat_add]
      congr 1
    have br0 : RegsPreserved [.x2, .x5] a b := SymState.regsPreserved (by decide) a _
    have br : RegsPreserved [.x2, .x5] s b := ar.trans br0 (by decide) (by decide)
    have bm : ∀ w, b.getMem w = s.getMem w := fun _ => rfl
    have bcode : CodeAt img (pc + 12#64) bitCode := CodeAt.sub hcode 3 12 (by decide)
    let off := base + 8 * j
    have hbSent : eventAddr base0 7 < off ∨ off + 8 ≤ eventAddr base0 7 := by
      dsimp [off]
      rcases hSent with h | h <;> omega
    have bE : EventState base0 src off b := ⟨(br _ (by decide)).trans he.1, (br _ (by decide)).trans he.2⟩
    have hbOff : off + 8 ≤ src ∨ src + 14 ≤ off := by dsimp [off]; rcases hSrc with h | h <;> [left; right] <;> omega
    obtain ⟨v, stB, vp, v6, v28, ve, vr, vout, vm⟩ := byteLoop bcode (hP_sub (k := 3) (m := 12) hP (by decide)) base0 src off (masks j)
      (tableAccum base0 masks base j) hb_lt hslo (by dsimp [off]; omega) (by dsimp [off]; unfold MEMORY_BYTES at hb_hi ⊢; omega) hs hbOff (by dsimp [off]; omega) hbSent 8 0 b
      (by decide) (by decide) bp (by simpa using (br _ (by decide)).trans h6) b5
      ((br _ (by decide)).trans h17) ((br _ (by decide)).trans h28)
      (by simpa using bE) (fun i hi => (getByte_of_memEq bm _).trans (hd i hi)) (by simp)
    have vNext : off + 8 = base + 8 * (j + 1) := by dsimp [off]; omega
    rw [vNext] at v6 ve
    have vp' : v.pc = pc + 60#64 := vp.trans (pc_add_const pc 12#64 48#64 60#64 rfl)
    have tcode : CodeAt img (pc + 60#64) tableBranch := CodeAt.sub hcode 15 1 (by decide)
    have stT := symRun_psteps_reloc repeatTable (by decide) tcode (hP_sub (k := 15) (m := 1) hP (by decide)) v vp' trivial
    let t := repeatTable.res.st.toState v (repeatTable.res.pc.eval v + (pc + 60#64 - 0x1000#64))
    have tr0 : RegsPreserved [] v t := SymState.regsPreserved (by decide) v _
    have trB : RegsPreserved clobTable s v := br.trans vr (by decide) (by decide)
    have tr : RegsPreserved clobTable s t := trB.trans tr0 (fun _ h => h) (by decide)
    have tm0 : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
    have tm : ∀ a, a.toNat < off ∨ off + 8 ≤ a.toNat → t.getMem a = s.getMem a :=
      fun w hw => (tm0 w).trans ((vm w hw).trans (bm w))
    have t6 : t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (j + 1)) := (tr0 _ (by simp)).trans v6
    have v30 : v.getReg .x30 = BitVec.ofNat 64 (base + 256) := (trB _ (by decide)).trans h30
    have tp_raw : t.pc =
        (if ((BitVec.ofNat 64 (base + 8 * (j + 1))) != BitVec.ofNat 64 (base + 256)) = true then 4036#64 else 4100#64) +
          (pc + 60#64 - 0x1000#64) := by
      simp [t, SymState.toState_pc, repeatTable.res, E.eval, CmpOp.eval, v6, v30]
    have t2 : t.getReg .x2 = BitVec.ofNat 64 (masksBase + (j + 1)) :=
      (tr0 _ (by simp)).trans ((vr _ (by decide)).trans b2)
    have t28 : t.getReg .x28 = tableAccum base0 masks base (j + 1) := (tr0 _ (by simp)).trans v28
    have tE : EventState base0 src (base + 8 * (j + 1)) t := ⟨(tr0 _ (by simp)).trans ve.1, (tr0 _ (by simp)).trans ve.2⟩
    have tOut k (hk : k < j + 1) i (hi : i < 8) :
        t.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell base0 masks base k i := by
      by_cases h : k = j
      · subst k
        exact (getByte_of_memEq tm0 _).trans (vout i hi)
      · rw [← hout k (by omega) i hi]
        unfold MachineState.getByte
        rw [tm]
        left
        dsimp [off]
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb_hi; omega)]
        omega
    have srcUnder (m len a : Nat) (hml : m + len ≤ base ∨ base + 256 ≤ m) (hA : m + a < MEMORY_BYTES) (ha_lt : a < len) :
        t.getByte (BitVec.ofNat 64 (m + a)) = s.getByte (BitVec.ofNat 64 (m + a)) := by
      unfold MachineState.getByte
      rw [tm]
      dsimp [off]
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hA; omega)]
      rcases hml with hml | hml
      · left; have := Nat.div_mul_le_self (m + a) 8; omega
      · right; omega
    have subFrame (w : Word) (hw : w.toNat < base ∨ base + 256 ≤ w.toNat) :
        t.getMem w = s.getMem w := tm w (by dsimp [off]; omega)
    have stAll : PSteps img P s (1 + 2 + byteCycles base0 off 0 8 + 1) (1 + 2 + byteCycles base0 off 0 8 + 1) t :=
      ((stL.trans stP).trans stB).trans stT
    have costSplit : 1 + 2 + byteCycles base0 off 0 8 + 1 + tableCycles base0 base (j + 1) n =
        tableCycles base0 base j (n + 1) := by
      unfold tableCycles byteCycles
      simp only [Nat.add_zero, vNext]
      dsimp [off]
      have h := cursor_mono base0 (show base + 8 * j ≤ base + 8 * (j + 1) by omega)
      have h' := cursor_mono base0 (show base + 8 * (j + 1) ≤ base + 256 by omega)
      omega
    cases n with
    | zero =>
      have heq : j + 1 = 32 := by omega
      rw [heq] at t2 t6 tE tOut tp_raw
      have tp : t.pc = pc + 64#64 := by
        simpa [pc_reloc pc 4100#64 60#64 64#64 (by decide)] using tp_raw
      have cost0 : tableCycles base0 base (j + 1) 0 = 0 := by rw [heq]; simp [tableCycles]
      rw [cost0, Nat.add_zero] at costSplit
      exact ⟨t, PSteps.of_eq stAll costSplit costSplit, tp, t2, t6, tE, tr, tOut, subFrame⟩
    | succ n =>
      have hne : BitVec.ofNat 64 (base + 8 * (j + 1)) ≠ BitVec.ofNat 64 (base + 256) :=
        ofNat_ne (by omega) (by unfold MEMORY_BYTES at hb_hi; omega) (by unfold MEMORY_BYTES at hb_hi; omega)
      have tp : t.pc = pc := by
        simpa [hne, pc_reloc pc 4036#64 60#64 0#64 (by decide)] using tp_raw
      obtain ⟨u, stU, up, u2, u6, ue, ur, uout, um⟩ := ih (j + 1) t (by omega) (by omega)
        tp t2 t6 ((tr _ (by decide)).trans h17) t28 ((tr _ (by decide)).trans h30) tE
        (fun i hi => (srcUnder src 14 i (by rcases hSrc with h | h <;> [right; left] <;> omega) (by omega) hi).trans (hd i hi))
        (fun i hi => (srcUnder masksBase 32 i (by rcases hMasks with h | h <;> [right; left] <;> omega) (by omega) hi).trans (hdata i hi)) tOut
      exact ⟨u, PSteps.of_eq (stAll.trans stU) costSplit costSplit, up, u2, u6, ue,
        tr.trans ur (fun _ h => h) (fun _ h => h), uout, fun a ha => (um a ha).trans (subFrame a ha)⟩

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

def tableEntryCode : List (BitVec 32) := [0x011f9463#32, 0x97020313#32]
def tableSetupCode : List (BitVec 32) := [0x00000e13#32, 0x10030f13#32]
def tableEndCode : List (BitVec 32) := [0xfe030fa3#32, 0xffff8f93#32, 0xfa0f94e3#32]

private def tableSelect := tableEntryCode.take 1
private def setMtBase := tableEntryCode.drop 1
private def countTable := tableEndCode.drop 1
shrincs_block selectTable := symRun {} tableSelect 0x1000#64 2
shrincs_block loadMtBase := symRun {} setMtBase 0x1000#64 2
shrincs_block tableSetup := symRun {} tableSetupCode 0x1000#64 3
shrincs_block countTableBlk := symRun {} countTable 0x1000#64 3

def entryCycles (k : Nat) : Nat := if k = 1 then 2 else 1

theorem enterTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEntryCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h17 : s.getReg .x17 = 1#64)
    (h4 : s.getReg .x4 = 0x1000000#64) :
    ∃ t, PSteps img P s (entryCycles k) (entryCycles k) t ∧ t.pc = pc + 8#64 ∧
      t.getReg .x6 = (if k = 1 then 0xfff970#64 else s.getReg .x6) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have selectCode : CodeAt img pc tableSelect := by
    simpa [tableSelect] using CodeAt.sub hcode 0 1 (by decide)
  have st := symRun_psteps_reloc selectTable (by decide) selectCode (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [tableSelect] at hi; omega)) s hpc trivial
  let u := selectTable.res.st.toState s (selectTable.res.pc.eval s + (pc - 0x1000#64))
  have ur : RegsPreserved [] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hcond : (s.getReg .x31 != s.getReg .x17) = decide (k ≠ 1) := by
    rw [h31, h17]
    rcases kin with rfl | rfl | rfl | rfl <;> decide
  have up : u.pc = if k = 1 then pc + 4#64 else pc + 8#64 := by
    have raw : u.pc = (if (s.getReg .x31 != s.getReg .x17) = true then 4104#64 else 4100#64)
        + (pc - 0x1000#64) := rfl
    rw [raw, hcond]
    by_cases h : k = 1
    · simp [h]; bv_omega
    · simp [h]; bv_omega
  by_cases h : k = 1
  · rw [if_pos h] at up
    have loadCode : CodeAt img (pc + 4#64) setMtBase := CodeAt.sub hcode 1 1 (by decide)
    have stM := symRun_psteps_reloc loadMtBase (by decide) loadCode (hP_sub (k := 1) (m := 1) hP (by decide)) u up trivial
    let t := loadMtBase.res.st.toState u (loadMtBase.res.pc.eval u + (pc + 4#64 - 0x1000#64))
    have tr : RegsPreserved [.x6] u t := SymState.regsPreserved (by decide) u _
    have tc : entryCycles k = 2 := if_pos h
    refine ⟨t, PSteps.of_eq (st.trans stM) tc.symm tc.symm, ?_, ?_,
      ur.trans tr (by decide) (by decide), fun a => um a⟩
    · change 4100#64 + (pc + 4#64 - 0x1000#64) = _
      bv_omega
    · rw [if_pos h]
      change u.getReg .x4 + 0xfffffffffffff970#64 = _
      rw [ur _ (by decide), h4]
      decide
  · rw [if_neg h] at up ⊢
    have tc : entryCycles k = 1 := if_neg h
    exact ⟨u, PSteps.of_eq st tc.symm tc.symm, up, ur _ (by decide), ur.mono (by decide), um⟩

theorem setupTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableSetupCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, PSteps img P s 2 2 t ∧ t.pc = pc + 8#64 ∧ t.getReg .x28 = 0#64 ∧
      t.getReg .x30 = s.getReg .x6 + 256#64 ∧ RegsPreserved [.x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_psteps_reloc tableSetup (by decide) hcode hP s hpc trivial
  let t := tableSetup.res.st.toState s (tableSetup.res.pc.eval s + (pc - 0x1000#64))
  refine ⟨t, st, ?_, rfl, rfl, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  change 4104#64 + (pc - 0x1000#64) = _
  simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)

theorem finishTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEndCode)
    (hP : ∀ i < 3, P (pc + BitVec.ofNat 64 (4 * i)))
    (base : Nat) (hblo : VM_HI ≤ base) (hbhi : base + 256 ≤ MEMORY_BYTES) (hal : base % 8 = 0)
    (s : MachineState) (hpc : s.pc = pc) (h6 : s.getReg .x6 = BitVec.ofNat 64 (base + 256))
    (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4) (h31 : s.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, PSteps img P s 3 3 t ∧ t.pc = (if k = 1 then pc + 12#64 else pc - 80#64) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ RegsPreserved [.x31] s t ∧
      (∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ j < 32, ∀ i < 8, t.getByte (BitVec.ofNat 64 (base + 8 * j + i)) =
        if j = 31 ∧ i = 7 then 0#8 else s.getByte (BitVec.ofNat 64 (base + 8 * j + i))) := by
  have haddr : s.getReg .x6 + signExtend12 (-1#12) = BitVec.ofNat 64 (base + 255) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h6, show signExtend12 (-1#12) = (-1#64 : Word) from rfl]
    have hneg : (-1#64 : Word).toNat = 2 ^ 64 - 1 := rfl
    simp only [BitVec.toNat_ofNat]
    have hm : base + 256 < 2 ^ 64 := by unfold MEMORY_BYTES at hbhi; omega
    rw [hneg]; omega
  have ha255 : base + 255 < MEMORY_BYTES := by unfold MEMORY_BYTES at hbhi ⊢; omega
  have hv : accessValid (s.getReg .x6 + signExtend12 (-1#12)) 1 = true := by
    rw [haddr]; apply accessValid_1; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hbhi; omega)]; exact ha255
  have fS : fetch img s = some (.base (.SB .x6 .x0 (-1#12))) := by
    rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
  have stS := PSteps.of_sb (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) fS hv
    (by rw [haddr]; exact safeRange_hi_1 (by unfold VM_HI at hblo ⊢; omega) (by unfold MEMORY_BYTES at ha255; omega))
  let u := (s.setByte (s.getReg .x6 + signExtend12 (-1#12)) ((s.getReg .x0).truncate 8)).setPC (s.pc + 4#64)
  have up : u.pc = pc + 4#64 := by simp [u, hpc]
  have ur : RegsPreserved [] s u := fun _ _ => rfl
  have u31 : u.getReg .x31 = BitVec.ofNat 64 k := h31
  have ccode : CodeAt img (pc + 4#64) countTable := CodeAt.sub hcode 1 2 (by decide)
  have stC := symRun_psteps_reloc countTableBlk (by decide) ccode (hP_sub (k := 1) (m := 2) hP (by decide)) u up trivial
  let t := countTableBlk.res.st.toState u (countTableBlk.res.pc.eval u + (pc + 4#64 - 0x1000#64))
  have tr : RegsPreserved [.x31] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have u31' : u.getReg .x31 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
    rw [u31]; rcases kin with rfl | rfl | rfl | rfl <;> decide
  refine ⟨t, stS.trans stC, ?_, u31', ur.trans tr (by decide) (by decide), ?_, ?_⟩
  · have raw : t.pc =
        (if (u.getReg .x31 + 0xffffffffffffffff#64 != 0#64) = true then 4012#64 else 4104#64)
          + (pc + 4#64 - 0x1000#64) := rfl
    rw [raw, u31']
    have yes : 4104#64 + (pc + 4#64 - 0x1000#64) = pc + 12#64 := by
      simpa only [BitVec.add_zero] using pc_reloc pc 4104#64 4#64 12#64 (by decide)
    have no : 4012#64 + (pc + 4#64 - 0x1000#64) = pc - 80#64 := by bv_omega
    rcases kin with rfl | rfl | rfl | rfl <;> first | exact yes | exact no
  · intro a ha
    rw [tm]; simp only [u, MachineState.getMem_setPC, haddr]
    have h255_lt : base + 255 < 2 ^ 64 := by unfold MEMORY_BYTES at hbhi; omega
    apply mem_outside_setByte (lo := base + 248) (hi := base + 256) (by omega) (by omega)
      (by rw [bv_ofNat_toNat_of_lt h255_lt]; omega) a (by omega)
  · intro j hj i hi
    rw [getByte_of_memEq tm]
    simp only [u, getByte_setPC, haddr, show s.getReg .x0 = 0#64 from rfl]
    by_cases hji : j = 31 ∧ i = 7
    · rw [if_pos hji, show base + 8 * j + i = base + 255 by omega, getByte_setByte_eq]; rfl
    · rw [if_neg hji, getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by unfold MEMORY_BYTES at hbhi; omega) (by unfold MEMORY_BYTES at hbhi; omega))]

end ShrincsGolfCandidate.S2769.Machine.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.R14Event ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def initWords : List (BitVec 32) := [0x01000237#32, 0x00fff1b7#32, 0x5f018313#32, 0x00400f93#32, 0x00100893#32]
private def eventInitCode : List (BitVec 32) := [0x0bb30e93#32, 0x08010513#32]
def bodyWords : List (BitVec 32) := eventInitCode ++ tableEntryCode ++ tableSetupCode ++ tableCode ++ tableEndCode
def words : List (BitVec 32) := initWords ++ bodyWords

shrincs_block symInit := symRun {} initWords 0x1000#64 6
shrincs_block initEvents := symRun {} eventInitCode 0x1000#64 4

private theorem indInit : allPcIndep initWords = true := rfl
private theorem presInit : regFilePreserved [.x3, .x6, .x4, .x17, .x31] symInit.res.st.regs = true := rfl
abbrev clobAll : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]

abbrev PackedAt (s : MachineState) (src : Nat) : Prop :=
  ∀ i < 142, s.getByte (BitVec.ofNat 64 (src + i)) = mtPacked.getD i 0#8

abbrev TableAt (s : MachineState) (base : Nat) (bs : List Byte) : Prop :=
  ∀ k < 32, s.getMem (BitVec.ofNat 64 (base + 8 * k)) = bytesToWordLE ((bs.drop (8 * k)).take 8)

private def MatchesTable (base0 base off : Nat) (bs : List Byte) : Prop :=
  ∀ k : Fin 32, ∀ b : Fin 8,
    (if k.val = 31 ∧ b.val = 7 then 0#8
     else tableCell base0 (fun i => mtPacked.getD (off + i) 0#8) base k b) =
      extractByte (bytesToWordLE ((bs.drop (8 * k.val)).take 8)) b

private theorem packedEvents :
    ∀ i : Fin 14, mtPacked.getD (128 + i.val) 0#8 = eventData.getD i 0#8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tableConstants_vf :
    MatchesTable 0xfff5f0 0xfff5f0 0 r0Bytes ∧ MatchesTable 0xfff5f0 0xfff6f0 32 r1Bytes ∧
    MatchesTable 0xfff5f0 0xfff7f0 64 r14Bytes ∧ MatchesTable 0xfff5f0 0xfff970 96 mtBytes := by
  unfold MatchesTable
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tableConstants_sg :
    MatchesTable 0xffe4f0 0xffe4f0 0 r0Bytes ∧ MatchesTable 0xffe4f0 0xffe5f0 32 r1Bytes ∧
    MatchesTable 0xffe4f0 0xffe6f0 64 r14Bytes ∧ MatchesTable 0xffe4f0 0xfff970 96 mtBytes := by
  unfold MatchesTable
  decide +kernel

private theorem tableConstants (base0 : Nat) (h : base0 = 0xfff5f0 ∨ base0 = 0xffe4f0) :
    MatchesTable base0 base0 0 r0Bytes ∧ MatchesTable base0 (base0 + 256) 32 r1Bytes ∧
    MatchesTable base0 (base0 + 512) 64 r14Bytes ∧ MatchesTable base0 0xfff970 96 mtBytes := by
  rcases h with rfl | rfl
  · exact tableConstants_vf
  · exact tableConstants_sg

private def nextBase (base k : Nat) : Nat := if k = 2 then 0xfff970 else base + 256
private def oneCycles (base0 base k : Nat) : Nat := entryCycles k + 2 + tableCycles base0 base 0 32 + 3

private theorem keepPacked {s t : MachineState} {src base : Nat} (hs : src + 142 ≤ MEMORY_BYTES)
    (hbase : src + 142 ≤ base ∨ base + 256 ≤ src) (hal : base % 8 = 0)
    (hm : ∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : PackedAt s src) : PackedAt t src := by
  intro i hi
  rw [← hd i hi]
  unfold MachineState.getByte
  rw [hm]
  have ha := bv_ofNat_toNat_of_lt (n := src + i) (by unfold MEMORY_BYTES at hs; omega)
  rw [alignToDword_toNat, ha]
  rcases hbase with hbase | hbase
  · left; have := Nat.div_mul_le_self (src + i) 8; omega
  · right; omega

private theorem keepTable {s t : MachineState} {base fresh : Nat} {bs : List Byte}
    (hb : base + 256 ≤ MEMORY_BYTES)
    (disjoint : base + 256 ≤ fresh ∨ fresh + 256 ≤ base)
    (hm : ∀ a : Word, a.toNat < fresh ∨ fresh + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : TableAt s base bs) : TableAt t base bs := by
  intro j hj
  rw [hm, hd j hj]
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]
  omega

private theorem runOne {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 25, P (R + BitVec.ofNat 64 (4 * i)))
    (base0 : Nat) (s : MachineState) (hpc : s.pc = R + 8#64) (src base off k : Nat) (bs : List Byte)
    (hb_lt : base0 + 0x313 < MEMORY_BYTES)
    (hblo : VM_HI ≤ base) (hbhi : base + 256 ≤ MEMORY_BYTES) (hslo : VM_HI ≤ src) (hs : src + 142 ≤ MEMORY_BYTES) (hoff : off + 32 ≤ 142)
    (hbase : src + 142 ≤ base ∨ base + 256 ≤ src)
    (hal : base % 8 = 0) (hsent : eventAddr base0 7 < base ∨ base + 256 ≤ eventAddr base0 7)
    (hk : 1 ≤ k ∧ k ≤ 4) (hnext : cursor base0 (base + 256) = cursor base0 (nextBase base k))
    (hconstants : MatchesTable base0 base off bs) (hmt : k = 1 → base = 0xfff970)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (src + off))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (if k = 1 then base0 + 768 else base))
    (h17 : s.getReg .x17 = 1#64) (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h4 : s.getReg .x4 = 0x1000000#64)
    (he : EventState base0 (src + 128) base s) (hd : PackedAt s src) :
    ∃ t, PSteps img P s (oneCycles base0 base k) (oneCycles base0 base k) t ∧
      t.pc = (if k = 1 then R + 100#64 else R + 8#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + (off + 32)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ EventState base0 (src + 128) (nextBase base k) t ∧
      TableAt t base bs ∧
      (∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved clobAll s t := by
  have entry : CodeAt img (R + 8#64) tableEntryCode := CodeAt.sub hcode 2 2 (by decide)
  have init : CodeAt img (R + 16#64) tableSetupCode := CodeAt.sub hcode 4 2 (by decide)
  have loop : CodeAt img (R + 24#64) tableCode := CodeAt.sub hcode 6 16 (by decide)
  have tail : CodeAt img (R + 88#64) tableEndCode := CodeAt.sub hcode 22 3 (by decide)
  obtain ⟨p, stP, pp, p6, pr, pm⟩ := enterTable entry (hP_sub (k := 2) (m := 2) hP (by decide)) s hpc k hk h31 h17 h4
  have pPC := pp.trans (pc_add_const R 8#64 8#64 16#64 rfl)
  have pBase : p.getReg .x6 = BitVec.ofNat 64 base := by
    by_cases h : k = 1
    · rw [p6, if_pos h, hmt h]
    · rw [p6, if_neg h, h6, if_neg h]
  obtain ⟨u, stU, up, u28, u30, rU, mU⟩ := setupTable init (hP_sub (k := 4) (m := 2) hP (by decide)) p pPC
  have ur := pr.trans rU (c := [.x6, .x28, .x30]) (by decide) (by decide)
  have um : ∀ a, u.getMem a = s.getMem a := fun a => (mU a).trans (pm a)
  have uPC := up.trans (pc_add_const R 16#64 8#64 24#64 rfl)
  let masks := fun i : Nat => mtPacked.getD (off + i) 0#8
  have uE : EventState base0 (src + 128) base u := ⟨(ur _ (by decide)).trans he.1, (ur _ (by decide)).trans he.2⟩
  have uEnd : u.getReg .x30 = BitVec.ofNat 64 (base + 256) := by
    rw [u30, pBase, ← BitVec.ofNat_add]
  have huSrc : base + 256 ≤ src + 128 ∨ src + 128 + 14 ≤ base := by rcases hbase with h | h <;> [right; left] <;> omega
  have huMasks : base + 256 ≤ src + off ∨ src + off + 32 ≤ base := by rcases hbase with h | h <;> [right; left] <;> omega
  obtain ⟨v, stV, vp, v2, v6, ve, vr, vCells, vm⟩ :=
    tableLoop loop (hP_sub (k := 6) (m := 16) hP (by decide)) base0 (src + 128) (src + off) base masks hb_lt hblo hbhi (by unfold VM_HI at hslo ⊢; omega) (by unfold VM_HI at hslo ⊢; omega)
      (by omega) (by omega) huSrc huMasks hal hsent 32 0 u (by decide) (by decide) uPC
      (by simpa using (ur _ (by decide)).trans h2) (by simpa using (rU _ (by decide)).trans pBase)
      ((ur _ (by decide)).trans h17) u28 uEnd (by simpa using uE)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)]; exact packedEvents ⟨i, hi⟩)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)])
      (by simp)
  have vPC := vp.trans (pc_add_const R 24#64 64#64 88#64 rfl)
  have bR : RegsPreserved clobAll s v := ur.trans vr (by decide) (by decide)
  obtain ⟨t, stT, tp, t31, tr, tm, tBytes⟩ := finishTable tail (hP_sub (k := 22) (m := 3) hP (by decide)) base hblo hbhi hal v vPC v6 k hk
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans h31))
  have hcycle : entryCycles k + 2 + tableCycles base0 base 0 32 + 3 = oneCycles base0 base k := rfl
  refine ⟨t, PSteps.of_eq (((stP.trans stU).trans stV).trans stT) hcycle hcycle, ?_, ?_, ?_, t31, ?_, ?_, ?_,
    bR.trans tr (fun _ h => h) (by decide)⟩
  · rw [tp]
    split_ifs
    · exact pc_add_const R 88#64 12#64 100#64 rfl
    · rw [BitVec.sub_eq_add_neg]
      exact pc_add_const R 88#64 (-80#64) 8#64 rfl
  · rw [tr _ (by decide), v2, Nat.add_assoc]
  · rw [tr _ (by decide), v6]
  · rw [EventState, ← hnext]
    exact ⟨(tr _ (by decide)).trans ve.1, (tr _ (by decide)).trans ve.2⟩
  · intro j hj
    have hh : base + 8 * j + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at hbhi; omega
    refine wordOfBytes t (base + 8 * j) (by omega) hh _ fun b hb => ?_
    rw [tBytes j hj b hb, vCells j hj b hb]
    exact hconstants ⟨j, hj⟩ ⟨b, hb⟩
  · intro a ha
    exact (tm a ha).trans ((vm a ha).trans (um a))

theorem run_body_psteps {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 25, P (R + BitVec.ofNat 64 (4 * i)))
    (base0 srcBase : Nat) (hbase0 : base0 = 0xfff5f0 ∨ base0 = 0xffe4f0)
    (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (hsb_disj : srcBase + 142 ≤ base0 ∨ 0xfffa70 ≤ srcBase)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 base0)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, PSteps img P s 7742 7742 t ∧ t.pc = R + 100#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = BitVec.ofNat 64 (base0 + 0x313) ∧
      TableAt t base0 r0Bytes ∧ TableAt t (base0 + 256) r1Bytes ∧
      TableAt t (base0 + 512) r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < base0 ∨ (base0 + 768 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  have hb_lt : base0 + 0x313 < MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have hdisj : ∀ b : Nat, (b = base0 ∨ b = base0 + 256 ∨ b = base0 + 512 ∨ b = 0xfff970) →
      srcBase + 142 ≤ b ∨ b + 256 ≤ srcBase := fun b hb => by
    rcases hbase0 with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  have hsent_all : ∀ b : Nat, (b = base0 ∨ b = base0 + 256 ∨ b = base0 + 512 ∨ b = 0xfff970) →
      eventAddr base0 7 < b ∨ b + 256 ≤ eventAddr base0 7 := fun b hb => by
    simp only [eventAddr, eventOff]; rcases hbase0 with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  have hcst := tableConstants base0 hbase0
  have ic : CodeAt img R eventInitCode := by
    have hc : CodeAt img (R + 0#64) eventInitCode := CodeAt.sub hcode 0 2 (by decide)
    simpa only [BitVec.add_zero] using hc
  have st := symRun_psteps_reloc initEvents (by decide) ic (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [eventInitCode] at hi; omega)) s hpc trivial
  let u := initEvents.res.st.toState s (initEvents.res.pc.eval s + (R - 0x1000#64))
  have up : u.pc = R + 8#64 := by
    change 4104#64 + (R - 0x1000#64) = _
    simpa using pc_reloc R 4104#64 0#64 8#64 (by decide)
  have ur : RegsPreserved [.x10, .x29] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (srcBase + 0) := by
    rw [ur _ (by decide), hx2, Nat.add_zero]
  have hcur0 : cursor base0 base0 = 0 := by simp [cursor, eventAddr, eventOff]
  have ue : EventState base0 (srcBase + 128) base0 u := by
    refine ⟨?_, ?_⟩
    · simp only [u, SymState.toState_getReg, initEvents.res, RegFile.get, E.eval, BinOp.eval, hx2, hcur0, ← BitVec.ofNat_add]
    · simp only [u, SymState.toState_getReg, initEvents.res, RegFile.get, E.eval, BinOp.eval, hcur0, eventAddr, eventOff, hx6, ← BitVec.ofNat_add]
  have hs_le : srcBase + 142 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (if (4 : Nat) = 1 then base0 + 768 else base0) := by
    simpa using (ur _ (by decide)).trans hx6
  obtain ⟨q0, st0, p0, q02, q06, q031, e0, h0, m0, r0⟩ :=
    runOne hcode hP base0 u up srcBase base0 0 4 r0Bytes hb_lt (by unfold VM_HI; omega) (by unfold MEMORY_BYTES; omega) hsb_lo hs_le (by decide)
      (hdisj _ (Or.inl rfl)) (by omega) (hsent_all _ (Or.inl rfl)) (by decide) (by rcases hbase0 with rfl | rfl <;> decide +kernel)
      hcst.1 (fun h => by cases h) u2 u6 ((ur _ (by decide)).trans hx17) ((ur _ (by decide)).trans hx31)
      ((ur _ (by decide)).trans hx4) ue (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  have rq0 : RegsPreserved clobAll s q0 := ur.trans r0 (by decide) (fun _ h => h)
  have dq0 := keepPacked hs_le (hdisj _ (Or.inl rfl)) (by omega) m0 (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  obtain ⟨q1, st1, p1, q12, q16, q131, e1, h1, m1, r1⟩ :=
    runOne hcode hP base0 q0 p0 srcBase (base0 + 256) 32 3 r1Bytes hb_lt (by unfold VM_HI; omega) (by unfold MEMORY_BYTES; omega) hsb_lo hs_le (by decide)
      (hdisj _ (Or.inr (Or.inl rfl))) (by omega) (hsent_all _ (Or.inr (Or.inl rfl))) (by decide) (by rcases hbase0 with rfl | rfl <;> decide +kernel)
      hcst.2.1 (fun h => by cases h) q02 q06 ((rq0 _ (by decide)).trans hx17) q031 ((rq0 _ (by decide)).trans hx4) e0 dq0
  have rq1 := rq0.trans r1 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq1 := keepPacked hs_le (hdisj _ (Or.inr (Or.inl rfl))) (by omega) m1 dq0
  obtain ⟨q14, st14, p14, q142, q146, q1431, e14, h14, m14, r14⟩ :=
    runOne hcode hP base0 q1 p1 srcBase (base0 + 512) 64 2 r14Bytes hb_lt (by unfold VM_HI; omega) (by unfold MEMORY_BYTES; omega) hsb_lo hs_le (by decide)
      (hdisj _ (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (hsent_all _ (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
      (by rcases hbase0 with rfl | rfl <;> decide +kernel) hcst.2.2.1 (fun h => by cases h)
      q12 q16 ((rq1 _ (by decide)).trans hx17) q131 ((rq1 _ (by decide)).trans hx4) e1 dq1
  have rq14 := rq1.trans r14 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq14 := keepPacked hs_le (hdisj _ (Or.inr (Or.inr (Or.inl rfl)))) (by omega) m14 dq1
  have h146 : q14.getReg .x6 = BitVec.ofNat 64 (if (1 : Nat) = 1 then base0 + 768 else 0xfff970) := by
    simpa [show base0 + 512 + 256 = base0 + 768 by omega] using q146
  obtain ⟨t, stMt, pMt, _, t6, _, eMt, hMt, mMt, rMt⟩ :=
    runOne hcode hP base0 q14 p14 srcBase 0xfff970 96 1 mtBytes hb_lt (by decide) (by decide) hsb_lo hs_le (by decide)
      (hdisj _ (Or.inr (Or.inr (Or.inr rfl)))) (by decide) (hsent_all _ (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
      (by rcases hbase0 with rfl | rfl <;> decide +kernel) hcst.2.2.2 (fun _ => rfl)
      q142 h146 ((rq14 _ (by decide)).trans hx17) q1431 ((rq14 _ (by decide)).trans hx4) e14 dq14
  have tr := rq14.trans rMt (c := clobAll) (fun _ h => h) (fun _ h => h)
  have cost : 2 + oneCycles base0 base0 4 + oneCycles base0 (base0 + 256) 3 + oneCycles base0 (base0 + 512) 2 + oneCycles base0 0xfff970 1 = 7742 := by
    rcases hbase0 with rfl | rfl <;> decide +kernel
  have hcursor : 128 + 2 * cursor base0 (nextBase 0xfff970 1) = 142 := by
    rcases hbase0 with rfl | rfl <;> decide +kernel
  have tSrc : t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) := by
    have he := eMt.1
    change t.getReg .x10 = BitVec.ofNat 64 (srcBase + 128 + 2 * cursor base0 (nextBase 0xfff970 1)) at he
    rw [Nat.add_assoc, hcursor] at he
    exact he
  have t29 : t.getReg .x29 = BitVec.ofNat 64 (base0 + 0x313) := by
    have he := eMt.2
    have hcur7 : cursor base0 (nextBase 0xfff970 1) = 7 := by rcases hbase0 with rfl | rfl <;> decide +kernel
    rw [hcur7] at he
    exact he
  have t15 : t.getReg .x4 = 0x1000000#64 := (tr _ (by decide)).trans hx4
  refine ⟨t, PSteps.of_eq ((((st.trans st0).trans st1).trans st14).trans stMt) cost cost, pMt, tSrc, t6,
    t15, t29, ?_, ?_, ?_, hMt, ?_, tr⟩
  · exact keepTable (by unfold MEMORY_BYTES; omega) (by omega) mMt
      (keepTable (by unfold MEMORY_BYTES; omega) (by omega) m14
        (keepTable (by unfold MEMORY_BYTES; omega) (by omega) m1 h0))
  · exact keepTable (by unfold MEMORY_BYTES; omega) (by omega) mMt
      (keepTable (by unfold MEMORY_BYTES; omega) (by omega) m14 h1)
  · exact keepTable (by unfold MEMORY_BYTES; omega) (by omega) mMt h14
  · intro a ha
    exact (mMt a (by omega)).trans ((m14 a (by omega)).trans ((m1 a (by omega)).trans ((m0 a (by omega)).trans (um a))))

/-- Verifier/Sign shared table expander body (`25` words, `7,742` cycles). -/
theorem run_body {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (base0 srcBase : Nat) (hbase0 : base0 = 0xfff5f0 ∨ base0 = 0xffe4f0)
    (hsb_lo : VM_HI ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (hsb_disj : srcBase + 142 ≤ base0 ∨ 0xfffa70 ≤ srcBase)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 base0)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, Steps img s 7742 7742 t ∧ t.pc = R + 100#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = BitVec.ofNat 64 (base0 + 0x313) ∧
      TableAt t base0 r0Bytes ∧ TableAt t (base0 + 256) r1Bytes ∧
      TableAt t (base0 + 512) r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < base0 ∨ (base0 + 768 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  obtain ⟨t, st, rest⟩ := run_body_psteps (P := fun _ => True) hcode (fun _ _ => trivial)
    base0 srcBase hbase0 hsb_lo hsb_hi hsb_disj s hpc hx2 hx6 hx4 hx17 hx31 hsrc
  exact ⟨t, st.toSteps, rest⟩

theorem run {img : Image} {R : Word} (hcode : CodeAt img R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffe00#64) (hin : BootAt s) :
    ∃ t, Steps img s 7747 7747 t ∧
      t.pc = R + 120#64 ∧
      t.getReg .x10 = 0xfffe8e#64 ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      t.getReg .x3 = 0xfff000#64 ∧
      t.getReg .x29 = 0xfff903#64 ∧ LebAt t ∧
      TableAt t 0xfff5f0 r0Bytes ∧ TableAt t 0xfff6f0 r1Bytes ∧
      TableAt t 0xfff7f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xfff5f0 ∨ (0xfff8f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved (.x3 :: .x4 :: .x17 :: clobAll) s t := by
  have hmt_len : mtPacked.length = 142 := by decide +kernel
  have hmt_boot : ∀ i < 142, bootData.getD i 0#8 = mtPacked.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < mtPacked.length)]
  have hvf_boot : ∀ i < 366, bootData.getD (142 + i) 0#8 = vfData.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : mtPacked.length ≤ 142 + i), hmt_len, show 142 + i - 142 = i by omega]
  have hinitC : CodeAt img R initWords := by
    have h := CodeAt.sub hcode 0 5 (by decide)
    have he : (words.drop 0).take 5 = initWords := by decide +kernel
    rw [he] at h; simpa using h
  have hbodyC : CodeAt img (R + 20#64) bodyWords := by
    have h := CodeAt.sub hcode 5 25 (by decide)
    have he : (words.drop 5).take 25 = bodyWords := by decide +kernel
    rw [he] at h; exact h
  have st0 := symRun_reloc symInit indInit hinitC s hpc trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R - 0x1000#64))
  have hs1r : RegsPreserved [.x3, .x6, .x4, .x17, .x31] s s1 := SymState.regsPreserved presInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symInit.res]
  obtain ⟨t, stB, pt, t2, t6, t15, t29, tr0, tr1, tr14, tmt, tmem, tr⟩ :=
    run_body hbodyC 0xfff5f0 0xfffe00 (Or.inl rfl) (by decide) (by decide) (by decide) s1
      (by simp only [s1, SymState.toState_pc, symInit.res, E.eval]; have h0 := pc_reloc R 4116#64 0#64 20#64 (by decide); simpa using h0)
      ((hs1r .x2 (by decide)).trans hsp)
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by rw [getByte_of_memEq hs1m, hin i (by omega), hmt_boot i hi])
  refine ⟨t, st0.trans stB, by rw [pt]; exact pc_add_const R 20#64 100#64 120#64 (by decide), t2, t6, t15, ?_, t29, ?_,
    tr0, tr1, tr14, tmt, fun a ha => (tmem a ha).trans (hs1m a), hs1r.trans tr (by decide) (by decide)⟩
  · rw [tr .x3 (by decide)]
    rfl
  intro i hi
  have hkeep : t.getByte (BitVec.ofNat 64 (0xfffe8e + i)) = s.getByte (BitVec.ofNat 64 (0xfffe8e + i)) := by
    unfold MachineState.getByte
    rw [tmem _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))), hs1m]
  rw [hkeep, show 0xfffe8e + i = 0xfffe00 + (142 + i) by omega, hin (142 + i) (by omega), hvf_boot i hi]


/-- Full 63-word verifier table decompression sequence (`MtExpand.words ++ Rodec.rodecCode ++ NibbleTail.vfWords`). -/
def fullBootWords : List (BitVec 32) := words ++ Rodec.rodecCode ++ NibbleTail.vfWords

/-- Full verifier boot decompression (`508 B` `bootData` at `0xfffe00` -> `VfTabsAt` in `13,177` cycles). -/
theorem run_boot {img : Image} {R : Word} (hcode : CodeAt img R fullBootWords)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffe00#64) (hin : BootAt s) :
    ∃ t, Steps img s 13177 13177 t ∧
      t.pc = R + 252#64 ∧
      t.getReg .x3 = 0xfff000#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      VfTabsAt t ∧
      (∀ a : Word, (a.toNat < 0xfff5f0 ∨ (0xfff8f0 ≤ a.toNat ∧ a.toNat < 0xfff970)) → t.getMem a = s.getMem a) ∧
      RegsPreserved (.x3 :: .x4 :: .x17 :: clobAll) s t := by
  have hmtC : CodeAt img R words := by
    have h := CodeAt.sub hcode 0 30 (by decide)
    have he : (fullBootWords.drop 0).take 30 = words := by decide +kernel
    rw [he] at h; simpa using h
  have hrdC : CodeAt img (R + 120#64) Rodec.rodecCode := by
    have h := CodeAt.sub hcode 30 19 (by decide)
    have he : (fullBootWords.drop 30).take 19 = Rodec.rodecCode := by decide +kernel
    rw [he] at h; exact h
  have hntC : CodeAt img (R + 196#64) NibbleTail.vfWords := by
    have h := CodeAt.sub hcode 49 14 (by decide)
    have he : (fullBootWords.drop 49).take 14 = NibbleTail.vfWords := by decide +kernel
    rw [he] at h; exact h
  obtain ⟨s1, st1, p1, s1_10, s1_6, s1_4, s1_3, s1_29, hleb, hr0, hr1, hr14, hmt, hm1, hreg1⟩ :=
    run hmtC s hpc hsp hin
  obtain ⟨s2, st2, p2, s2_10, s2_6, hdw, hm2, hreg2⟩ :=
    Rodec.rd_run hrdC 0xfffe8e (by decide) (by omega) (by decide) s1 p1 s1_10 s1_6 s1_4
      (by rw [s1_29]; rfl) (fun i hi => hleb i (by omega))
  have p2' : s2.pc = R + 196#64 := p2.trans (pc_add_const R 120#64 76#64 196#64 (by decide))
  have s2_4 : s2.getReg .x4 = 0x1000000#64 := (hreg2 .x4 (by decide)).trans s1_4
  have s2_3 : s2.getReg .x3 = 0xfff000#64 := (hreg2 .x3 (by decide)).trans s1_3
  have s2_src : ∀ j < 116, s2.getByte (BitVec.ofNat 64 (0xffff88 + j)) = NibbleTail.lzData j := fun j hj => by
    unfold MachineState.getByte
    rw [hm2 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    have hle := hleb (250 + j) (by omega)
    rw [show 0xfffe8e + (250 + j) = 0xffff88 + j by omega] at hle
    exact hle
  obtain ⟨t, st3, pt, hreg3, hro, hm3⟩ :=
    NibbleTail.run_vf hntC 0xffff88 (by decide) (by decide) (by decide) s2 p2' s2_10 s2_6 s2_4 s2_src
      (NibbleTail.roPreBytes_of_words hdw)
  have hkeep : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s1.getMem a := fun a ha =>
    (hm3 a (by omega)).trans (hm2 a (.inl ha))
  refine ⟨t, (st1.trans st2).trans st3, pt.trans (pc_add_const R 196#64 56#64 252#64 (by decide)),
    (hreg3 .x3 (by decide)).trans s2_3, (hreg3 .x4 (by decide)).trans s2_4,
    ⟨fun k hk => (hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hr0 k hk),
     fun k hk => (hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hr1 k hk),
     fun k hk => (hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hr14 k hk),
     fun k hk => (hkeep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt k hk),
     hro⟩,
    fun a ha => (hkeep a (by omega)).trans (hm1 a (by omega)),
    (hreg1.trans hreg2 (c := .x3 :: .x4 :: .x17 :: clobAll) (by decide) (by decide)).trans hreg3 (c := .x3 :: .x4 :: .x17 :: clobAll) (by decide) (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.MtExpand

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine

def bootExitWords : List (BitVec 32) := [0x5f018113#32, 0xcf9fe06f#32]
shrincs_block symBootExit := symRun {} bootExitWords 0x2cd0#64 4

theorem verify_boot_code : CODE_vf_boot = MtExpand.fullBootWords ++ bootExitWords := by
  decide +kernel

theorem verify_boot_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffe00 bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 0xfffe00) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial compressed state of the verifier: `bootData` at `0xfffe00`, inputs in place, zeros below `0xfffe00`. -/
theorem verify_boot_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffe00#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      BootAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < 0xfffe00 → s.getMem a = 0 := by
  rw [verify_boot_fold]
  set d := RodInit.dataSt 0xfffe00 bootData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 0xfffe00#64).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2835 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2755 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :),
    boot_data_at.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffe00 508 _ _ boot_len (by decide) (by omega)

end ShrincsGolfCandidate.S2769.Machine
