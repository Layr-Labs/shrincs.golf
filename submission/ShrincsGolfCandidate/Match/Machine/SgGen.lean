import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.ImgSign

/-!
# Self-Contained Sign Boot Table Generator (`SgGen.lean`)

Zero dependency on `DataBoot.lean`. Proves that the 180-word `sgBootCode` at `0x5104`
(slots `4161..4340` in `sgGuestImage`) reconstructs all 6,928 B of Sign's runtime tables
(`r0/r1/r14`, 560-dword `msWords`, `mt`, `roWords`) from 656 B `sgData656` at `0xfffd70`,
and jumps to `0x1004` (`CODE_sg_start[1]`) with `sp = 0xffe4f0`, `a5 = 0x1000000`,
in `≤ 25,000` cold steps (`≤ 525,000` host cycles).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.SgVm

def mp144 : List Byte := [
  0#8, 2#8, 9#8, 8#8, 31#8, 34#8, 236#8, 138#8, 27#8, 52#8, 26#8, 24#8, 56#8, 9#8, 152#8, 6#8, 119#8, 4#8, 7#8, 4#8,
  131#8, 0#8, 224#8, 3#8, 10#8, 19#8, 54#8, 34#8, 92#8, 139#8, 91#8, 52#8, 74#8, 24#8, 88#8, 9#8, 184#8, 6#8, 151#8, 4#8,
  39#8, 4#8, 147#8, 0#8, 51#8, 0#8, 0#8, 1#8, 8#8, 101#8, 54#8, 34#8, 76#8, 139#8, 75#8, 52#8, 55#8, 9#8, 7#8, 5#8,
  27#8, 14#8, 243#8, 0#8, 83#8, 0#8, 156#8, 1#8, 9#8, 53#8, 92#8, 28#8, 219#8, 93#8, 42#8, 34#8, 8#8, 13#8, 232#8, 9#8,
  135#8, 7#8, 39#8, 7#8, 195#8, 0#8, 83#8, 0#8, 64#8, 0#8, 54#8, 69#8, 54#8, 34#8, 76#8, 139#8, 75#8, 52#8, 251#8, 33#8,
  131#8, 1#8, 83#8, 0#8, 128#8, 0#8, 39#8, 85#8, 54#8, 34#8, 76#8, 139#8, 75#8, 52#8, 55#8, 9#8, 59#8, 17#8, 19#8, 1#8,
  83#8, 0#8, 0#8, 2#8, 9#8, 40#8, 188#8, 35#8, 60#8, 142#8, 203#8, 52#8, 90#8, 24#8, 201#8, 12#8, 104#8, 7#8, 182#8, 3#8,
  231#8, 3#8, 131#8, 0#8
]

def mtPacked55 : List Byte := [
  0#8, 16#8, 82#8, 37#8, 4#8, 132#8, 84#8, 37#8, 82#8, 151#8, 122#8, 181#8, 106#8, 146#8, 132#8, 186#8, 66#8, 126#8, 253#8, 255#8,
  47#8, 249#8, 234#8, 255#8, 95#8, 125#8, 255#8, 127#8, 189#8, 255#8, 117#8, 63#8, 202#8, 229#8, 229#8, 235#8, 170#8, 85#8, 149#8, 164#8,
  74#8, 43#8, 95#8, 175#8, 215#8, 85#8, 85#8, 149#8, 94#8, 175#8, 239#8, 93#8, 117#8, 245#8, 250#8, 254#8, 238#8, 245#8, 253#8, 175#8,
  235#8, 253#8, 170#8, 110#8, 32#8, 34#8, 169#8, 122#8, 68#8, 36#8, 169#8, 122#8, 36#8, 73#8, 170#8, 106#8, 146#8, 164#8, 170#8, 170#8,
  170#8, 170#8, 170#8, 85#8, 85#8, 85#8, 87#8, 85#8, 37#8, 175#8, 74#8, 210#8, 171#8, 36#8, 87#8, 18#8, 16#8, 17#8, 130#8, 128#8,
  64#8, 8#8, 33#8, 8#8, 4#8, 8#8, 4#8, 33#8, 132#8, 16#8, 8#8, 4#8, 33#8, 34#8, 132#8, 32#8, 68#8, 68#8, 8#8, 33#8,
  68#8, 8#8, 33#8, 132#8, 32#8, 8#8, 2#8, 1#8, 3#8, 255#8, 0#8, 100#8, 1#8, 146#8, 1#8, 24#8, 2#8, 22#8, 3#8, 18#8,
  4#8, 35#8
]

def rodecBytes55 : List Byte := [
  209#8, 4#8, 200#8, 200#8, 221#8, 254#8, 4#8, 128#8, 3#8, 6#8, 182#8, 72#8, 41#8, 255#8, 23#8, 13#8, 17#8, 110#8, 178#8, 14#8,
  97#8, 116#8, 89#8, 110#8, 127#8, 43#8, 20#8, 201#8, 44#8, 41#8, 50#8, 79#8, 106#8, 93#8, 214#8, 1#8, 56#8, 105#8, 49#8, 112#8,
  30#8, 37#8, 86#8, 34#8, 161#8, 10#8, 0#8, 200#8, 188#8, 76#8, 168#8, 200#8, 210#8, 8#8, 168#8, 209#8, 222#8, 243#8, 3#8, 215#8,
  3#8, 39#8, 188#8, 71#8, 126#8, 188#8, 25#8, 7#8, 103#8, 2#8, 228#8, 108#8, 61#8, 13#8, 56#8, 2#8, 111#8, 112#8, 74#8, 236#8,
  40#8, 110#8, 6#8, 33#8, 50#8, 27#8, 227#8, 1#8, 72#8, 62#8, 103#8, 13#8, 34#8, 120#8, 44#8, 117#8, 221#8, 4#8, 0#8, 200#8,
  8#8, 136#8, 81#8, 200#8, 200#8, 209#8, 180#8, 219#8, 221#8, 254#8, 168#8, 168#8, 168#8, 168#8, 168#8, 168#8, 168#8, 168#8, 188#8, 87#8,
  136#8, 200#8, 209#8, 3#8, 228#8, 228#8, 222#8, 243#8, 168#8, 168#8, 78#8, 122#8, 135#8, 168#8, 168#8, 168#8, 168#8, 168#8, 3#8, 128#8,
  92#8, 168#8, 200#8, 1#8, 127#8, 126#8, 6#8, 55#8, 52#8, 47#8, 232#8, 63#8, 127#8, 108#8, 118#8, 7#8, 10#8, 8#8, 71#8, 205#8,
  2#8, 69#8, 28#8, 42#8, 61#8, 183#8, 62#8, 65#8, 110#8, 96#8, 59#8, 116#8, 201#8, 2#8, 6#8, 210#8, 1#8, 78#8, 36#8, 40#8,
  140#8, 6#8, 77#8, 138#8, 127#8, 127#8, 89#8, 108#8, 14#8, 20#8, 17#8, 14#8, 210#8, 201#8, 201#8, 201#8, 201#8, 208#8, 203#8, 208#8,
  205#8, 205#8, 4#8, 212#8, 1#8, 161#8, 1#8, 154#8, 198#8, 198#8, 232#8, 201#8, 1#8, 215#8, 1#8, 0#8, 2#8, 0#8, 64#8, 64#8,
  32#8, 12#8, 205#8, 5#8, 2#8, 2#8, 32#8, 64#8, 32#8, 28#8, 14#8, 206#8, 9#8, 4#8, 2#8, 32#8, 48#8, 0#8, 24#8, 16#8,
  208#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8, 199#8
]

def lzBytes55 : List Byte := [
  9#8, 12#8, 19#8, 0#8, 3#8, 19#8, 11#8, 45#8, 1#8, 3#8, 6#8, 10#8, 15#8, 21#8, 28#8, 35#8, 42#8, 47#8, 0#8, 235#8,
  1#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 253#8, 137#8, 233#8, 32#8, 248#8, 1#8, 0#8, 233#8, 32#8, 0#8, 226#8, 1#8,
  251#8, 128#8, 20#8, 25#8, 30#8, 33#8, 34#8, 229#8, 128#8, 253#8, 1#8, 4#8, 3#8, 234#8, 32#8, 247#8, 124#8, 223#8, 128#8, 227#8,
  224#8, 7#8, 7#8, 6#8, 227#8, 224#8, 192#8, 96#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 249#8, 1#8, 243#8, 32#8, 237#8, 1#8,
  212#8, 96#8, 8#8, 8#8, 9#8, 6#8, 4#8, 4#8, 5#8, 5#8, 7#8, 253#8, 8#8, 0#8, 248#8, 9#8, 4#8, 3#8, 5#8, 6#8,
  245#8, 17#8, 8#8, 4#8, 244#8, 37#8, 232#8, 36#8, 227#8, 73#8, 249#8, 36#8, 243#8, 37#8, 235#8, 36#8
]

theorem sgData656_eq_parts :
    sgData656 = [0#8, 0#8] ++ mp144 ++ mtPacked55 ++ rodecBytes55 ++ lzBytes55 := by decide +kernel

theorem sgData656_len_eq : sgData656.length = 656 := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine.SgGen

namespace ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgGen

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

/-! ### LZ77 stream data facts (`vfData[256..375]` -> `roWords[103..177]`, 600 bytes) -/

def lzData (i : Nat) : Byte := lzBytes55.getD i 0#8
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

/-- Validity and in-place non-overlap certificate for token `t < 88` (valid for any `srcBase ≥ 0xffff8c`). -/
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
  (t + 1 < 88 → 0xfffa70 + o' ≤ 0xffff8c + k') ∧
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
    (srcBase : Nat) (hsb_lo : 0xffff8c ≤ srcBase) (hsb_hi : srcBase + 116 ≤ 0x1000000)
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
    have st0 := PSteps.of_lb (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) hf0 (by rw [ha0]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)) (by rw [ha0]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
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
      have hlt88 : lzDst (t + 1) < 1424 := by have := lzTokOk_all (t + 1) hmore; omega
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
        rw [getByte_setByte_ne _ _ _ _ (by rw [ha3]; exact ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hs2_mem]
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
      rw [mem_outside_setByte (lo := 0xfffda8) (hi := 0x1000000) (by decide) (by decide)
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
      have st6 := PSteps.of_lbu (P := P) (by rw [pp]; exact hP 5 (by decide)) hf6 (by rw [ha6]; exact accessValid_1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)) (by rw [ha6]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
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
        rw [getByte_of_memEq umem, bpres5 _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), getByte_of_memEq hs4_mem]
        exact hsrc j (by omega) hj2
      · have ⟨h116, _⟩ := hfinal (by omega); omega
    · intro m hm; rw [getByte_of_memEq umem]; exact m5 m hm
    · intro wa hwa; rw [umem, mpres5 wa hwa, hs4_mem]

/-- Full specification of contiguous 14-word `TailLZ` (used in `verifyImage`). -/
theorem run_vf_psteps {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R vfWords)
    (hP : ∀ i < 14, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xffff8c ≤ srcBase) (hsb_hi : srcBase + 116 ≤ 0x1000000)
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
        vf_tok_step hcode hP srcBase hsb_lo hsb_hi t0 (by omega) u upc u2 u6 u15 usrc uout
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



end ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail

namespace ShrincsGolfCandidate.S2769.Machine.SgGen.Rodec

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 160 = 400`). -/
def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51, 52, 53, 55, 56,
  57, 58, 60, 63, 66, 71, 80, 87, 97, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 130, 133, 134, 135, 136,
  137, 138, 140, 142, 143, 151, 160, 166, 173, 176, 181, 184, 193, 194, 195, 196, 197, 198, 199, 200,
  201, 202, 204, 206, 208, 209, 210, 211, 212, 214, 223, 232, 241, 242, 243, 244, 245, 246, 247, 248,
  249, 250, 251, 252
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal, `1` for "previous + `3 <<< 56`". -/
def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 32, 32, 32,
  32, 32, 32, 32, 32, 12, 0, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32,
  32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1
]
def cpDist (d : Nat) : Nat := cpDists.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (rodecBytes55.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := roWords.getD d 0

/-- `t1` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, the literal or the copy (plain, or "previous + `3 <<< 56`" for the
byte `-57`), and the in-place and exit conditions. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 252 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 56#64 = decWord d
  else
    BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 56#64) <<< 3) + BitVec.ofNat 64 (0xfffa70 + 8 * d) = BitVec.ofNat 64 (0xfffa70 + 8 * (d - cpDist d)) ∧
      (if cpDist d = 1 then
        sbyte (lebOff (d + 1) - 1) = 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) + 0x0300000000000000#64 = decWord d
      else
        sbyte (lebOff (d + 1) - 1) ≠ 0xffffffffffffffc7#64 ∧ decWord (d - cpDist d) = decWord d)) ∧
  True

theorem dwOk_all : ∀ d < 103, DwOk d := by decide +kernel

theorem lebOff_0 : lebOff 0 = 0 := by decide
theorem lebOff_end : lebOff 103 = 252 := by decide

/-- Extra steps of a copy (`slli, add, ld, bne`, and `add` for "previous + `3 <<< 56`"). -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 5 else 4

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + cpSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 103 = 2013 := by decide +kernel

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
  refine ⟨_, PSteps.step hf hs (by change SafeWord (s.getReg rs1 + signExtend12 0#12); rw [hA']; exact SgGen.NibbleTail.safeRange_hi_1 hlo (by omega)) hP (PSteps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]


def rodecCode : List (BitVec 32) := [0x038e9e93#32, 0xfc700f13#32, 0xda820f93#32, 0x00000293#32, 0x00050383#32, 0x00150513#32, 0x00729293#32, 0x007282b3#32, 0xfe03d8e3#32, 0x03828e13#32, 0x007e6c63#32, 0x003e1e13#32, 0x006e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c33023#32, 0x00830313#32, 0xfdf362e3#32]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 3
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 3).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 5).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 11).take 2
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 14).take 1
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 15).take 1
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 16).take 3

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

/-! ### The dword stream -/

/-- One stream byte: `lb t2, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffd00 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000)
    (s : MachineState) (j : Nat) (hj : j < 252) (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 (srcBase + j))
    (hb : s.getByte (BitVec.ofNat 64 (srcBase + j)) = rodecBytes55.getD j 0#8) :
    ∃ t, PSteps image P s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 36#64 else R + 16#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + (j + 1)) ∧
      t.getReg .x5 = accStep (s.getReg .x5) j ∧
      t.getReg .x7 = sbyte j ∧
      RegsPreserved [.x10, .x5, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x10 0#12)) := by
    rw [CodeAt.fetch_at hcode 4 0x00050383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := SgGen.NibbleTail.PSteps.of_lb (P := P) (by rw [hpc]; exact hP 4 (by decide)) hf hv (by rw [haddr]; exact SgGen.NibbleTail.safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 5) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_psteps_reloc rdSymB rdIndepB (CodeAt.sub hcode 5 4 (by decide)) (SgGen.NibbleTail.hP_sub (k := 5) (m := 4) hP (by decide)) s1 hs1pc
    (by simp [Result.obligsSafe, rdSymB.res, Oblig.allSafe])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x10, .x5] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, PSteps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_7]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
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
private theorem rd_bytes {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffd00 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000)
    (e : Nat) (he : e ≤ 252) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 16#64 → s.getReg .x10 = BitVec.ofNat 64 (srcBase + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (srcBase + i)) = rodecBytes55.getD i 0#8) →
      ∃ t, PSteps image P s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x10 = BitVec.ofNat 64 (srcBase + e) ∧
        t.getReg .x5 = accFrom (s.getReg .x5) j (n + 1) ∧
        t.getReg .x7 = sbyte (e - 1) ∧
        RegsPreserved [.x10, .x5, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht6, ht7, hreg, hmem⟩ :=
      rd_byte hcode hP srcBase hsb_lo hsb_hi s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht6]; rfl,
      by rw [ht7, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, _, hreg1, hmem1⟩ :=
      rd_byte hcode hP srcBase hsb_lo hsb_hi s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 16#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, PSteps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- From the last byte to the store: `t3` is dword `d`, a literal (`2` steps), a copy (`6`), or the
previous dword plus `3 <<< 56` (`7`). -/
private theorem rd_value {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (d : Nat) (hd : d < 103) (s : MachineState) (hpc : s.pc = R + 36#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (ha2 : s.getReg .x5 = dwAcc d) (ha4 : s.getReg .x7 = sbyte (lebOff (d + 1) - 1))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) :
    ∃ t, PSteps image P s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 64#64 ∧ t.getReg .x28 = decWord d ∧ RegsPreserved [.x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_psteps_reloc rdSymT rdIndepT (CodeAt.sub hcode 9 2 (by decide)) (SgGen.NibbleTail.hP_sub (k := 9) (m := 2) hP (by decide)) s
    (by rw [hpc]) (by simp [Result.obligsSafe, rdSymT.res, Oblig.allSafe])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x28] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_28 : s1.getReg .x28 = dwAcc d + 56#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 64#64 else R + 44#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 56#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, PSteps.of_eq hstT (by simp [rdSymT.res, cpSteps, hcp]) (by simp [rdSymT.res, cpSteps, hcp]), hs1pc,
      by rw [hs1_28, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hcase⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    -- `slli t3, t3, 3; add t3, t3, t1`
    have hstC := symRun_psteps_reloc rdSymC rdIndepC (CodeAt.sub hcode 11 2 (by decide)) (SgGen.NibbleTail.hP_sub (k := 11) (m := 2) hP (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligsSafe, rdSymC.res, Oblig.allSafe])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 52#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (0xfffa70 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hregT .x6 (by decide), ha1]
      rfl
    -- `ld t3, 0(t3)`
    obtain ⟨s3, hst3, hs3pc, hs3_28, hs3r, hs3m⟩ := ld_step (P := P) (s := s2) (rd := .x28) (rs1 := .x28) (A := 0xfffa70 + 8 * (d - cpDist d)) (by decide)
      (by rw [hs2pc]; exact hP 13 (by decide)) (by unfold VM_HI; omega)
      (show fetch image s2 = some (.base (.LD .x28 .x28 0#12)) by
        rw [CodeAt.fetch_at hcode 13 0x000e3e03#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_28 (by omega) (by omega)
    have hs3pc' : s3.pc = R + 56#64 := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_28' : s3.getReg .x28 = decWord (d - cpDist d) := by
      rw [hs3_28, hmemC, hmemT, hwords _ (by omega)]
    have hreg3 : RegsPreserved [.x28] s s3 := fun r hr => by
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3m, hmemC, hmemT]
    have hs3_7 : s3.getReg .x7 = sbyte (lebOff (d + 1) - 1) := by rw [hreg3 .x7 (by decide), ha4]
    have hs3_30 : s3.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hreg3 .x30 (by decide), h30]
    -- `bne t2, t5, store`
    have hstE := symRun_psteps_reloc rdSymE rdIndepE (CodeAt.sub hcode 14 1 (by decide)) (SgGen.NibbleTail.hP_sub (k := 14) (m := 1) hP (by decide)) s3
      (by rw [hs3pc']) (by simp [Result.obligsSafe, rdSymE.res, Oblig.allSafe])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true
        then R + 64#64 else R + 60#64 := by
      rw [hs4, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs3_7, hs3_30]
      by_cases hc : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true
      · simp only [hc, ↓reduceIte]; bv_omega
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
    have hs4_28 : s4.getReg .x28 = decWord (d - cpDist d) := by rw [hregE .x28 (by simp), hs3_28']
    have hreg4 : RegsPreserved [.x28] s s4 := fun r hr => by rw [hregE r (by simp), hreg3 r hr]
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemE, hmem3]
    by_cases hc1 : cpDist d = 1
    · rw [if_pos hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = false := by
        rw [hsb]; exact bne_self_eq_false _
      rw [hne, if_neg (by decide)] at hs4pc
      -- `add t3, t3, t4`
      have hstA := symRun_psteps_reloc rdSymA rdIndepA (CodeAt.sub hcode 15 1 (by decide)) (SgGen.NibbleTail.hP_sub (k := 15) (m := 1) hP (by decide)) s4
        (by rw [hs4pc]) (by simp [Result.obligsSafe, rdSymA.res, Oblig.allSafe])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x28] s4 s5 := SymState.regsPreserved rdPresA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilA s4 _
      have hs4_29 : s4.getReg .x29 = 0x0300000000000000#64 := by
        rw [hregE .x29 (by simp), hreg3 .x29 (by decide), h29]
      refine ⟨s5, PSteps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs5, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
      · rw [hs5, SymState.toState_getReg]
        simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs4_28, hs4_29]
        exact hw
      · exact hreg4.trans hregA (fun _ h => h) (fun _ h => h)
      · intro a; rw [hmemA, hmem4]
    · rw [if_neg hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffc7#64) = true := bne_iff_ne.mpr hsb
      rw [if_pos hne] at hs4pc
      refine ⟨s4, PSteps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1]), hs4pc, ?_, hreg4, hmem4⟩
      rw [hs4_28, hw]

/-- One dword: `li t0, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000)
    (d : Nat) (hd : d < 103) (s : MachineState) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 (srcBase + lebOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffc7#64)
    (h31 : s.getReg .x31 = 0xfffda8#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 252 →
      s.getByte (BitVec.ofNat 64 (srcBase + i)) = rodecBytes55.getD i 0#8) :
    ∃ t, PSteps image P s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 103 then R + 12#64 else R + 76#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + lebOff (d + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x6, .x5, .x7, .x28] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _, _⟩ := dwOk_all d hd
  have hstD := symRun_psteps_reloc rdSymD rdIndepD (CodeAt.sub hcode 3 1 (by decide)) (SgGen.NibbleTail.hP_sub (k := 3) (m := 1) hP (by decide)) s
    (by rw [hpc]) (by simp [Result.obligsSafe, rdSymD.res, Oblig.allSafe])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 16#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; exact SgGen.NibbleTail.pc_reloc R 4100#64 12#64 16#64 (by decide)
  have hs1_5 : s1.getReg .x5 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_5, hs2_7, hregB, hmemB⟩ :=
    rd_bytes hcode hP srcBase (by omega) hsb_hi (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x10 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_5, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_5
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by rw [hregB .x6 (by decide), hregD .x6 (by decide), ha1]
  have hs2_29 : s2.getReg .x29 = 0x0300000000000000#64 := by rw [hregB .x29 (by decide), hregD .x29 (by decide), h29]
  have hs2_30 : s2.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hregB .x30 (by decide), hregD .x30 (by decide), h30]
  have hs2_31 : s2.getReg .x31 = 0xfffda8#64 := by rw [hregB .x31 (by decide), hregD .x31 (by decide), h31]
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value hcode hP d hd s2 hs2pc hs2_6 hs2_5 hs2_7 hs2_29 hs2_30
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := by rw [hregV .x6 (by decide), hs2_6]
  have hs3_2 : s3.getReg .x10 = BitVec.ofNat 64 (srcBase + lebOff (d + 1)) := by rw [hregV .x10 (by decide), hs2_2]
  have hs3_31 : s3.getReg .x31 = 0xfffda8#64 := by rw [hregV .x31 (by decide), hs2_31]
  have hstW := symRun_psteps_reloc rdSymW rdIndepW (CodeAt.sub hcode 16 3 (by decide)) (SgGen.NibbleTail.hP_sub (k := 16) (m := 3) hP (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligsSafe, rdSymW.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
      exact safeAccessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega)))
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, PSteps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpc_raw : t.pc = (if BitVec.ult (s3.getReg .x6 + 8#64) (s3.getReg .x31) = true then 4044#64 else 4108#64) + (R + 64#64 - 0x1000#64) := rfl
    rw [hpc_raw, hs3_6, hs3_31, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + 8 * d + 8)) 0xfffda8#64 = decide (d + 1 < 103) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), show (0xfffda8#64 : Word).toNat = 0xfffda8 from rfl]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [hult]
    by_cases hc : d + 1 < 103
    · rw [if_pos hc, decide_eq_true hc, if_pos rfl]; exact SgGen.NibbleTail.pc_reloc R 4044#64 64#64 12#64 (by decide)
    · rw [if_neg hc, decide_eq_false hc, if_neg (by decide)]; exact SgGen.NibbleTail.pc_reloc R 4108#64 64#64 76#64 (by decide)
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

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 103) (hk' : k < 103) :
    BitVec.ofNat 64 (0xfffa70 + 8 * k) ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d < 103` (`< 0xfffda8`) leaves stream bytes (`≥ srcBase ≥ 0xfffda8`) untouched. -/
private theorem data_byte_of_store {s t : MachineState} {srcBase d : Nat}
    (hsb_lo : 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000) (hd : d < 103)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi' : i < 252) :
    t.getByte (BitVec.ofNat 64 (srcBase + i)) = s.getByte (BitVec.ofNat 64 (srcBase + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 102`. -/
private theorem rd_loop {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000) :
    ∀ n d (s : MachineState), d + n = 102 → s.pc = R + 12#64 →
      s.getReg .x10 = BitVec.ofNat 64 (srcBase + lebOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) →
      s.getReg .x29 = 0x0300000000000000#64 → s.getReg .x30 = 0xffffffffffffffc7#64 →
      s.getReg .x31 = 0xfffda8#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 252 →
        s.getByte (BitVec.ofNat 64 (srcBase + i)) = rodecBytes55.getD i 0#8) →
      ∃ t, PSteps image P s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 76#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (srcBase + 252) ∧ t.getReg .x6 = 0xfffda8#64 ∧
        (∀ k < 103, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
        (∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffda8 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x10, .x6, .x5, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    obtain rfl : d = 102 := by omega
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ :=
      rd_dword hcode hP srcBase hsb_lo hsb_hi 102 (by decide) s hpc hsp ha1 h29 h30 h31 hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, lebOff_end], ht5, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 102
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha; exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 h29 h30 h31 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, ht1w, ht1m, hreg1⟩ :=
      rd_dword hcode hP srcBase hsb_lo hsb_hi d (by omega) s hpc hsp ha1 h29 h30 h31 hwords hbytes
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht5, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30]) (by rw [hreg1 .x31 (by decide), h31])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store hsb_lo hsb_hi (by omega) ht1m i h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht5, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-- Full specification of 20-word relocatable `Rodec` (`103` dwords from `srcBase`, `2,037` cycles). -/
theorem rd_run_psteps {image : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt image R rodecCode)
    (hP : ∀ i < 19, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffda8 ≤ srcBase) (hsb_hi : srcBase + 252 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x10 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xfffa70#64)
    (hx15 : s.getReg .x4 = 0x1000000#64)
    (h29 : s.getReg .x29 = 3#64)
    (hsrc : ∀ i < 252, s.getByte (BitVec.ofNat 64 (srcBase + i)) = rodecBytes55.getD i 0#8) :
    ∃ t, PSteps image P s 2016 2016 t ∧ t.pc = R + 76#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 252) ∧
      t.getReg .x6 = 0xfffda8#64 ∧
      (∀ k < 103, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = decWord k) ∧
      (∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffda8 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x10, .x6, .x5, .x7, .x28, .x29, .x30, .x31] s t := by
  have hstP := symRun_psteps_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 3 (by decide)) (SgGen.NibbleTail.hP_sub (k := 0) (m := 3) hP (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligsSafe, rdSymP.res, Oblig.allSafe])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; exact SgGen.NibbleTail.pc_reloc R 4108#64 0#64 12#64 (by decide)
  have hregP : RegsPreserved [.x29, .x30, .x31] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_29 : s1.getReg .x29 = 0x0300000000000000#64 := by
    change s.getReg .x29 <<< 56 = _
    rw [h29]
    decide
  have hs1_30 : s1.getReg .x30 = 0xffffffffffffffc7#64 := by rw [hs1, SymState.toState_getReg]; rfl
  have hs1_31 : s1.getReg .x31 = 0xfffda8#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hx15]; rfl
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_6, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode hP srcBase hsb_lo hsb_hi 102 0 s1 rfl hs1pc
      (by rw [hregP .x10 (by decide), hsp]; rfl)
      (by rw [hregP .x6 (by decide), hx6])
      hs1_29 hs1_30 hs1_31 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hsrc i h2)
  refine ⟨s2, PSteps.of_eq (hstP.trans hstL) (by rw [dwStepsFrom_all]; rfl) (by rw [dwStepsFrom_all]; rfl),
    hs2pc, hs2_2, hs2_6, hs2w, fun a ha => (hs2m a ha).trans (hmemP a), ?_⟩
  exact hregP.trans hregL (by decide) (by decide)



end ShrincsGolfCandidate.S2769.Machine.SgGen.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SgGen.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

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

end ShrincsGolfCandidate.S2769.Machine.SgGen.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.SgGen.R14Event
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail ShrincsGolfCandidate.S2769.Machine.VmSafe

def eventAddr : Nat → Nat
  | 0 => 0xffe5ab
  | 1 => 0xffe6aa
  | 2 => 0xffe70e
  | 3 => 0xffe7a0
  | 4 => 0xffe7b8
  | 5 => 0xffe7ce
  | 6 => 0xffe7e0
  | _ => 0xffe803

def cursor (addr : Nat) : Nat :=
  if addr ≤ eventAddr 0 then 0
  else if addr ≤ eventAddr 1 then 1
  else if addr ≤ eventAddr 2 then 2
  else if addr ≤ eventAddr 3 then 3
  else if addr ≤ eventAddr 4 then 4
  else if addr ≤ eventAddr 5 then 5
  else if addr ≤ eventAddr 6 then 6
  else 7

def eventData : List Byte := [3#8, 255#8, 0#8, 100#8, 1#8, 146#8, 1#8, 24#8, 2#8, 22#8, 3#8, 18#8, 4#8, 35#8]

def deltaAt (addr : Nat) : Word :=
  let p := cursor addr
  if p < 7 ∧ addr = eventAddr p then (eventData.getD (2 * p) 0#8).zeroExtend 64 else 0#64

theorem cursor_step (addr : Nat) :
    cursor (addr + 1) = cursor addr + if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 1 else 0 := by
  unfold cursor
  have step (k : Nat) (h : cursor addr = k) : True := trivial
  by_cases h0 : addr < 0xffe5ab
  · simp [eventAddr, show addr + 1 ≤ 0xffe5ab by omega, show addr ≤ 0xffe5ab by omega, show addr ≠ 0xffe5ab by omega]
  by_cases h0e : addr = 0xffe5ab; · subst h0e; decide
  by_cases h1 : addr < 0xffe6aa
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show addr + 1 ≤ 0xffe6aa by omega, show addr ≤ 0xffe6aa by omega, show addr ≠ 0xffe6aa by omega]
  by_cases h1e : addr = 0xffe6aa; · subst h1e; decide
  by_cases h2 : addr < 0xffe70e
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show addr + 1 ≤ 0xffe70e by omega, show addr ≤ 0xffe70e by omega, show addr ≠ 0xffe70e by omega]
  by_cases h2e : addr = 0xffe70e; · subst h2e; decide
  by_cases h3 : addr < 0xffe7a0
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show addr + 1 ≤ 0xffe7a0 by omega, show addr ≤ 0xffe7a0 by omega, show addr ≠ 0xffe7a0 by omega]
  by_cases h3e : addr = 0xffe7a0; · subst h3e; decide
  by_cases h4 : addr < 0xffe7b8
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show addr + 1 ≤ 0xffe7b8 by omega, show addr ≤ 0xffe7b8 by omega, show addr ≠ 0xffe7b8 by omega]
  by_cases h4e : addr = 0xffe7b8; · subst h4e; decide
  by_cases h5 : addr < 0xffe7ce
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show addr + 1 ≤ 0xffe7ce by omega, show addr ≤ 0xffe7ce by omega, show addr ≠ 0xffe7ce by omega]
  by_cases h5e : addr = 0xffe7ce; · subst h5e; decide
  by_cases h6 : addr < 0xffe7e0
  · simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show ¬addr + 1 ≤ 0xffe7ce by omega, show ¬addr ≤ 0xffe7ce by omega, show addr + 1 ≤ 0xffe7e0 by omega, show addr ≤ 0xffe7e0 by omega, show addr ≠ 0xffe7e0 by omega]
  by_cases h6e : addr = 0xffe7e0; · subst h6e; decide
  simp [eventAddr, show ¬addr + 1 ≤ 0xffe5ab by omega, show ¬addr ≤ 0xffe5ab by omega, show ¬addr + 1 ≤ 0xffe6aa by omega, show ¬addr ≤ 0xffe6aa by omega, show ¬addr + 1 ≤ 0xffe70e by omega, show ¬addr ≤ 0xffe70e by omega, show ¬addr + 1 ≤ 0xffe7a0 by omega, show ¬addr ≤ 0xffe7a0 by omega, show ¬addr + 1 ≤ 0xffe7b8 by omega, show ¬addr ≤ 0xffe7b8 by omega, show ¬addr + 1 ≤ 0xffe7ce by omega, show ¬addr ≤ 0xffe7ce by omega, show ¬addr + 1 ≤ 0xffe7e0 by omega, show ¬addr ≤ 0xffe7e0 by omega]

theorem cursor_event (addr : Nat) (hevent : addr = eventAddr (cursor addr)) (hsent : addr ≠ eventAddr 7) :
    cursor addr < 7 := by
  unfold cursor at *
  simp only [eventAddr] at *
  split_ifs at hevent ⊢ <;> simp_all

theorem cursor_bounds (addr : Nat) : cursor addr ≤ 7 := by
  unfold cursor
  split_ifs <;> decide

theorem event_gap (p : Fin 7) :
    eventAddr p + (eventData.getD (2 * p + 1) 0#8).toNat = eventAddr (p + 1) := by
  decide +kernel +revert

theorem event_addr_lt (p : Nat) : eventAddr p < MEMORY_BYTES := by
  cases p with
  | zero => decide
  | succ p =>
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [eventAddr, MEMORY_BYTES]


def EventState (src addr : Nat) (s : MachineState) : Prop :=
  s.getReg .x10 = BitVec.ofNat 64 (src + 2 * cursor addr) ∧
  s.getReg .x29 = BitVec.ofNat 64 (eventAddr (cursor addr))

def eventCycles (addr : Nat) : Nat :=
  if cursor addr < 7 ∧ addr = eventAddr (cursor addr) then 6 else 1

theorem cursor_mono : Monotone cursor := by
  intro a b hab
  have h1 : ∀ n, cursor n ≤ cursor (n + 1) := fun n => by rw [cursor_step]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (Nat.le_add_right a k)).trans (h1 (a + k))

theorem eventCycles_eq (addr : Nat) :
    eventCycles addr = 1 + 5 * (cursor (addr + 1) - cursor addr) := by
  rw [cursor_step]
  unfold eventCycles
  split_ifs <;> omega

theorem eventTransition {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc eventCode)
    (hP : ∀ i < 6, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (src addr : Nat)
    (hslo : VM_HI ≤ src) (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr) (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t, PSteps img P s (eventCycles addr) (eventCycles addr) t ∧ t.pc = pc + 24#64 ∧
      EventState src (addr + 1) t ∧ t.getReg .x28 = s.getReg .x28 + deltaAt addr ∧
      RegsPreserved [.x7, .x10, .x28, .x29] s t ∧ ∀ w, t.getMem w = s.getMem w := by
  obtain ⟨h10, h29⟩ := he
  by_cases hit : addr = eventAddr (cursor addr)
  · have hi := cursor_event addr hit hSent
    have hh := And.intro hi hit
    have dst : s.getReg .x6 = s.getReg .x29 := h6.trans (hit ▸ h29.symm)
    have ptr : s.getReg .x10 + 1#64 = BitVec.ofNat 64 (src + (2 * cursor addr + 1)) := by
      rw [h10, ← BitVec.ofNat_add]
      congr 1
    have vd : accessValid (s.getReg .x10) 1 = true := by
      rw [h10]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      omega
    have vg : accessValid (s.getReg .x10 + 1#64) 1 = true := by
      rw [ptr]
      apply accessValid_1
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]
      omega
    have hd := hsData (2 * cursor addr) (by omega)
    have hg := hsData (2 * cursor addr + 1) (by omega)
    have nxt : cursor (addr + 1) = cursor addr + 1 := by rw [cursor_step, if_pos hh]
    refine ⟨eventWrite s, by rw [eventCycles, if_pos hh]; exact applyEvent hcode hP s hpc dst vd vg (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega) (by rw [h10, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega),
      by simp [eventWrite, hpc], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [eventWrite, h10, nxt]
      rw [← BitVec.ofNat_add]
      congr 1
    · simp [eventWrite, h6, ptr, hg, nxt]
      have widened (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_zext64, bv_ofNat_toNat_of_lt (by have := b.isLt; omega)]
      change BitVec.ofNat 64 addr + (eventData.getD (2 * cursor addr + 1) 0#8).zeroExtend 64 = _
      rw [widened, ← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64)
      exact (congrArg (· + (eventData.getD (2 * cursor addr + 1) 0#8).toNat) hit).trans
        (event_gap ⟨cursor addr, hi⟩)
    · rw [deltaAt, if_pos hh]
      simp [eventWrite, h10, hd]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [eventWrite, getReg_setPC_simp, getReg_setReg_simp]
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    · intro w
      simp [eventWrite, MachineState.getMem_setReg, MachineState.getMem_setPC]
  · have hn : ¬ (cursor addr < 7 ∧ addr = eventAddr (cursor addr)) := fun h => hit h.2
    have dst : s.getReg .x6 ≠ s.getReg .x29 := by
      rw [h6, h29]
      apply ofNat_ne hit
      · unfold MEMORY_BYTES at ha
        omega
      · have hb := event_addr_lt (cursor addr)
        unfold MEMORY_BYTES at hb
        omega
    have nxt : cursor (addr + 1) = cursor addr := by rw [cursor_step, if_neg hn, Nat.add_zero]
    exact ⟨s.setPC (pc + 24#64), by simpa [eventCycles, hn] using skipEvent hcode hP s hpc dst,
      rfl, by simpa [EventState, nxt] using And.intro h10 h29, by simp [deltaAt, hn],
      setPC_regsPreserved _ _ _, fun _ => rfl⟩


end ShrincsGolfCandidate.S2769.Machine.SgGen.R14Event

namespace ShrincsGolfCandidate.S2769.Machine.SgGen.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgGen
open ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail
open ShrincsGolfCandidate.S2769.Machine.SgGen.R14Event

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def eventInitCode : List (BitVec 32) := [0x0bb30e93#32, 0x08010513#32]
def tableEntryCode : List (BitVec 32) := [0x00bf9463#32, 0x97020313#32]
def tableSetupCode : List (BitVec 32) := [0x00000e13#32, 0x0ff30f13#32]
def bitCode : List (BitVec 32) :=
  [0x0012f393#32, 0x007e0e33#32] ++ eventCode ++
    [0x01c30023#32, 0x00130313#32, 0x0012d293#32, 0x01e30663#32, 0xfcb298e3#32]
def tableCode : List (BitVec 32) :=
  [0x00014283#32, 0x00110113#32, 0x1002e293#32] ++ bitCode ++ [0xfc1ff06f#32]
def tableEndCode : List (BitVec 32) := [0x00130313#32, 0xffff8f93#32, 0xfa0f92e3#32]
def bodyWords : List (BitVec 32) :=
  eventInitCode ++ tableEntryCode ++ tableSetupCode ++ tableCode ++ tableEndCode

private def prepCode := bitCode.take 2
private def advCode := (bitCode.drop 9).take 3
private def loopBrCode := bitCode.drop 12
private def readMaskTail := (tableCode.drop 1).take 2
private def tableJmpCode := tableCode.drop 16
private def tableSelect := tableEntryCode.take 1
private def setMtBase := tableEntryCode.drop 1

shrincs_block initEvents := symRun {} eventInitCode 0x1000#64 4
shrincs_block selectTable := symRun {} tableSelect 0x1000#64 2
shrincs_block loadMtBase := symRun {} setMtBase 0x1000#64 2
shrincs_block tableSetup := symRun {} tableSetupCode 0x1000#64 3
shrincs_block readMask := symRun {} readMaskTail 0x1000#64 3
shrincs_block bitPrep := symRun {} prepCode 0x1000#64 3
shrincs_block bitAdv := symRun {} advCode 0x1000#64 4
shrincs_block bitLoop := symRun {} loopBrCode 0x1000#64 2
shrincs_block tableJmp := symRun {} tableJmpCode 0x1000#64 2
shrincs_block countTable := symRun {} tableEndCode 0x1000#64 4

private abbrev clobBit : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
private abbrev clobTable : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29]
private abbrev clobAll : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]

def maskShift (mask : Byte) (i : Nat) : Word :=
  BitVec.ofNat 64 (mask.toNat + 256) >>> i

private theorem marker_check :
    ∀ b : Fin 256, ∀ i : Fin 9,
      (BitVec.ofNat 64 (b.val + 256) >>> i.val) = 1#64 ↔ i.val = 8 := by
  decide +kernel

theorem maskShift_marker (mask : Byte) (i : Nat) (hi : i ≤ 8) :
    maskShift mask i = 1#64 ↔ i = 8 :=
  marker_check ⟨mask.toNat, mask.isLt⟩ ⟨i, by omega⟩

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

def byteAccum (mask : Byte) (base : Nat) (start : Word) : Nat → Word
  | 0 => start
  | i + 1 => byteAccum mask base start i + (maskShift mask i &&& 1#64) + deltaAt (base + i)

def tableAccum (masks : Nat → Byte) (base : Nat) : Nat → Word
  | 0 => 0#64
  | j + 1 => byteAccum (masks j) (base + 8 * j) (tableAccum masks base j) 8

def tableCell (masks : Nat → Byte) (base j i : Nat) : Byte :=
  (byteAccum (masks j) (base + 8 * j) (tableAccum masks base j) (i + 1)).truncate 8

private theorem bitStep {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 13, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (src addr endAddr : Nat)
    (hslo : VM_HI ≤ src) (halo : VM_HI ≤ addr)
    (hs : src + 14 ≤ MEMORY_BYTES) (ha : addr < MEMORY_BYTES) (hend : endAddr < MEMORY_BYTES)
    (hSent : addr ≠ eventAddr 7)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 addr)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 endAddr)
    (he : EventState src addr s)
    (hsData : ∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) :
    ∃ t k, k ≤ 14 ∧ PSteps img P s k k t ∧
      t.pc = (if addr + 1 = endAddr then pc + 56#64
              else if s.getReg .x5 >>> 1 = s.getReg .x11 then pc + 52#64 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (addr + 1) ∧
      t.getReg .x5 = s.getReg .x5 >>> 1 ∧
      t.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) + deltaAt addr ∧
      EventState src (addr + 1) t ∧ RegsPreserved clobBit s t ∧
      ∀ a, t.getMem a =
        (s.setByte (BitVec.ofNat 64 addr) ((t.getReg .x28).truncate 8)).getMem a := by
  have pcode : CodeAt img pc prepCode := by simpa [prepCode] using CodeAt.sub hcode 0 2 (by decide)
  have stP := symRun_psteps_reloc bitPrep (by decide) pcode
    (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [prepCode] at hi; omega)) s hpc trivial
  let u := bitPrep.res.st.toState s (bitPrep.res.pc.eval s + (pc - 0x1000#64))
  have pU : u.pc = pc + 8#64 := by
    change 4104#64 + (pc - 0x1000#64) = _; simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)
  have rU : RegsPreserved [.x7, .x28] s u := SymState.regsPreserved (by decide) s _
  have mU : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) := rfl
  have ecode : CodeAt img (pc + 8#64) eventCode := CodeAt.sub hcode 2 6 (by decide)
  have heU : EventState src addr u := ⟨(rU _ (by decide)).trans he.1, (rU _ (by decide)).trans he.2⟩
  obtain ⟨v, stE, pV, heV, v28, rV, mV⟩ := eventTransition ecode (hP_sub (k := 2) (m := 6) hP (by decide)) u pU src addr
    hslo hs ha hSent ((rU _ (by decide)).trans h6) heU (fun i hi => (getByte_of_memEq mU _).trans (hsData _ hi))
  have hpcV : v.pc = pc + 32#64 := pV.trans (pc_add_const pc 8#64 24#64 32#64 rfl)
  have h6V : v.getReg .x6 = BitVec.ofNat 64 addr := (rV _ (by decide)).trans ((rU _ (by decide)).trans h6)
  have hv : accessValid (v.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply accessValid_1; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]; exact ha
  have fS : fetch img v = some (.base (.SB .x6 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ rfl v hpcV]; rfl
  have stS := PSteps.of_sb (P := P) (by rw [hpcV]; exact hP 8 (by decide)) fS hv
    (by rw [h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact safeRange_hi_1 (by unfold VM_HI at halo ⊢; omega) (by unfold MEMORY_BYTES at ha; omega))
  let w := (v.setByte (v.getReg .x6 + signExtend12 0#12) ((v.getReg .x28).truncate 8)).setPC (v.pc + 4#64)
  have pW : w.pc = pc + 36#64 := by change v.pc + 4#64 = _; rw [hpcV, pc_add_const pc 32#64 4#64 36#64 rfl]
  have rW : RegsPreserved [] v w := fun _ _ => rfl
  have stA := symRun_psteps_reloc bitAdv (by decide) (CodeAt.sub hcode 9 3 (by decide))
    (hP_sub (k := 9) (m := 3) hP (by decide)) w pW trivial
  let q := bitAdv.res.st.toState w (bitAdv.res.pc.eval w + (pc + 36#64 - 0x1000#64))
  have rA : RegsPreserved [.x5, .x6] w q := SymState.regsPreserved (by decide) w _
  have mA : ∀ a, q.getMem a = w.getMem a := fun _ => rfl
  have w5 : w.getReg .x5 = s.getReg .x5 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have w11 : w.getReg .x11 = s.getReg .x11 := (rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))
  have w30 : w.getReg .x30 = BitVec.ofNat 64 endAddr := ((rW _ (by decide)).trans ((rV _ (by decide)).trans (rU _ (by decide)))).trans h30
  have q6 : q.getReg .x6 = BitVec.ofNat 64 (addr + 1) := by
    change w.getReg .x6 + 1#64 = _; rw [(rW .x6 (by decide)).trans h6V, ← BitVec.ofNat_add]
  have q5 : q.getReg .x5 = s.getReg .x5 >>> 1 := by change w.getReg .x5 >>> 1 = _; rw [w5]
  have q28 : q.getReg .x28 = s.getReg .x28 + (s.getReg .x5 &&& 1#64) + deltaAt addr :=
    ((rA _ (by decide)).trans ((rW _ (by decide)).trans v28)).trans (by rw [u28])
  have rSQ : RegsPreserved clobBit s q :=
    ((rU.trans rV (c := clobBit) (by decide) (by decide)).trans rW (fun _ h => h) (by decide)).trans rA (fun _ h => h) (by decide)
  have mSQ : ∀ a, q.getMem a = (s.setByte (BitVec.ofNat 64 addr) ((q.getReg .x28).truncate 8)).getMem a := fun a => by
    rw [mA]; simp only [w, MachineState.getMem_setPC, h6V, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have h28eq : v.getReg .x28 = q.getReg .x28 := ((rA _ (by decide)).trans (rW _ (by decide))).symm
    rw [h28eq]; unfold MachineState.setByte; dsimp only
    by_cases h : a = alignToDword (BitVec.ofNat 64 addr)
    · rw [h, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq, mV, mU]
    · rw [MachineState.getMem_setMem_ne h, MachineState.getMem_setMem_ne h, mV, mU]
  have heQ : EventState src (addr + 1) q := ⟨((rA _ (by decide)).trans (rW _ (by decide))).trans heV.1,
    ((rA _ (by decide)).trans (rW _ (by decide))).trans heV.2⟩
  have hqpc_raw : q.pc = (if ((w.getReg .x6 + 1#64) == w.getReg .x30) = true then 4116#64 else 4108#64) +
      (pc + 36#64 - 0x1000#64) := rfl
  have hadd1 : w.getReg .x6 + 1#64 = BitVec.ofNat 64 (addr + 1) := by
    rw [(rW .x6 (by decide)).trans h6V, ← BitVec.ofNat_add]
  have hev_le : eventCycles addr ≤ 6 := by unfold eventCycles; split_ifs <;> omega
  by_cases hhit : addr + 1 = endAddr
  · have qpc : q.pc = pc + 56#64 := by
      rw [hqpc_raw, hadd1, w30, hhit, beq_self_eq_true, if_pos rfl]
      exact pc_reloc pc 4116#64 36#64 56#64 (by decide)
    exact ⟨q, _, by simp [bitPrep.res, bitAdv.res]; omega, ((stP.trans stE).trans stS).trans stA, by rw [if_pos hhit]; exact qpc,
      q6, q5, q28, heQ, rSQ, mSQ⟩
  · have hne : BitVec.ofNat 64 (addr + 1) ≠ BitVec.ofNat 64 endAddr :=
      ofNat_ne hhit (by unfold MEMORY_BYTES at ha; omega) (by unfold MEMORY_BYTES at hend; omega)
    have qpc : q.pc = pc + 48#64 := by
      rw [hqpc_raw, hadd1, w30, beq_false_of_ne hne, if_neg (by decide)]
      exact pc_reloc pc 4108#64 36#64 48#64 (by decide)
    have stL := symRun_psteps_reloc bitLoop (by decide) (CodeAt.sub hcode 12 1 (by decide))
      (hP_sub (k := 12) (m := 1) hP (by decide)) q qpc trivial
    let t := bitLoop.res.st.toState q (bitLoop.res.pc.eval q + (pc + 48#64 - 0x1000#64))
    have rL : RegsPreserved [] q t := SymState.regsPreserved (by decide) q _
    have mL : ∀ a, t.getMem a = q.getMem a := fun _ => rfl
    refine ⟨t, _, by simp [bitPrep.res, bitAdv.res, bitLoop.res]; omega, (((stP.trans stE).trans stS).trans stA).trans stL, ?_,
      (rL _ (by simp)).trans q6, (rL _ (by simp)).trans q5, (rL _ (by simp)).trans q28,
      ⟨(rL _ (by simp)).trans heQ.1, (rL _ (by simp)).trans heQ.2⟩,
      rSQ.trans rL (fun _ h => h) (by decide),
      fun a => (mL a).trans (by rw [show t.getReg .x28 = q.getReg .x28 from rL _ (by simp)]; exact mSQ a)⟩
    have raw : t.pc = (if (q.getReg .x5 != q.getReg .x11) = true then 4048#64 else 4100#64) +
        (pc + 48#64 - 0x1000#64) := rfl
    rw [raw, q5, (rA _ (by decide)).trans w11, if_neg hhit]
    by_cases h1 : s.getReg .x5 >>> 1 = s.getReg .x11
    · rw [h1, bne_self_eq_false, if_neg (by decide), if_pos rfl]
      exact pc_reloc pc 4100#64 48#64 52#64 (by decide)
    · rw [if_pos (bne_iff_ne.mpr h1), if_neg h1]
      simpa using pc_reloc pc 4048#64 48#64 0#64 (by decide)

private theorem byteLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc bitCode)
    (hP : ∀ i < 13, P (pc + BitVec.ofNat 64 (4 * i)))
    (src base endAddr : Nat) (mask : Byte) (start : Word)
    (hslo : VM_HI ≤ src) (hblo : VM_HI ≤ base) (hs : src + 14 ≤ MEMORY_BYTES)
    (hb : base + 8 ≤ src) (hal : base % 8 = 0) (hend : endAddr < MEMORY_BYTES)
    (hSent : eventAddr 7 < base ∨ base + 8 ≤ eventAddr 7) :
    ∀ (n i : Nat) (s : MachineState), 0 < n → i + n ≤ 8 → base + i + n ≤ endAddr →
    (base + i + n = endAddr ∨ i + n = 8) →
    s.pc = pc → s.getReg .x6 = BitVec.ofNat 64 (base + i) → s.getReg .x5 = maskShift mask i →
    s.getReg .x11 = 1#64 → s.getReg .x30 = BitVec.ofNat 64 endAddr →
    s.getReg .x28 = byteAccum mask base start i →
    EventState src (base + i) s →
    (∀ j < 14, s.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8) →
    (∀ j < i, s.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum mask base start (j + 1)).truncate 8) →
    ∃ t k, k ≤ 14 * n ∧ PSteps img P s k k t ∧
      t.pc = (if base + i + n = endAddr then pc + 56#64 else pc + 52#64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + (i + n)) ∧
      t.getReg .x28 = byteAccum mask base start (i + n) ∧
      EventState src (base + (i + n)) t ∧ RegsPreserved clobBit s t ∧
      (∀ j < i + n, t.getByte (BitVec.ofNat 64 (base + j)) = (byteAccum mask base start (j + 1)).truncate 8) ∧
      (∀ a : Word, a.toNat < base + i ∨ base + (i + n) ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a, a.toNat < base ∨ base + 8 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro i s _ hle hleE hstop hp h6 h5 h11 h30 h28 he hd hout
    have ha : base + i < MEMORY_BYTES := by omega
    have sent : base + i ≠ eventAddr 7 := by rcases hSent with h | h <;> omega
    obtain ⟨u, k1, hk1, st, up, u6, u5, u28, eu, ru, mu⟩ :=
      bitStep hcode hP s hp src (base + i) endAddr hslo (by omega) hs ha hend sent h6 h30 he hd
    have a1 : base + i + 1 = base + (i + 1) := by omega
    rw [a1] at u6 eu
    have shift : maskShift mask i >>> 1 = maskShift mask (i + 1) := by
      unfold maskShift; rw [BitVec.shiftRight_add]
    rw [h5, shift, h11] at up
    rw [h5, shift] at u5
    rw [h28, h5] at u28
    change u.getReg .x28 = byteAccum mask base start (i + 1) at u28
    have uOut j (hj : j < i + 1) : u.getByte (BitVec.ofNat 64 (base + j)) =
        (byteAccum mask base start (j + 1)).truncate 8 := by
      rw [getByte_of_memEq mu]
      by_cases h : j = i
      · subst j; rw [getByte_setByte_eq, u28]
      · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by unfold MEMORY_BYTES at ha; omega)
          (by unfold MEMORY_BYTES at ha; omega))]
        exact hout j (by omega)
    have uBpres (a : Word) (hm : a.toNat < base + i ∨ base + (i + 1) ≤ a.toNat) : u.getByte a = s.getByte a := by
      rw [getByte_of_memEq mu]
      exact getByte_setByte_ne _ _ _ _ (fun h => by rw [h, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)] at hm; omega)
    have uMem (a : Word) (hm : a.toNat < base ∨ base + 8 ≤ a.toNat) : u.getMem a = s.getMem a := by
      rw [mu]; apply mem_outside_setByte hal (by omega) _ a hm
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ha; omega)]; omega
    have uData j (hj : j < 14) : u.getByte (BitVec.ofNat 64 (src + j)) = eventData.getD j 0#8 := by
      rw [← hd j hj]; unfold MachineState.getByte; rw [uMem]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega
    cases n with
    | zero =>
      by_cases heE : base + i + 1 = endAddr
      · rw [if_pos heE] at up
        exact ⟨u, k1, by omega, st, by rw [if_pos heE]; exact up, u6, u28, eu, ru, uOut, uBpres, uMem⟩
      · have hi8 : i + 1 = 8 := by omega
        have hh := (maskShift_marker mask (i + 1) (by omega)).2 hi8
        rw [if_neg heE, if_pos hh] at up
        exact ⟨u, k1, by omega, st, by rw [if_neg heE]; exact up, u6, u28, eu, ru, uOut, uBpres, uMem⟩
    | succ n =>
      have hneE : base + i + 1 ≠ endAddr := by omega
      have hne8 : maskShift mask (i + 1) ≠ 1#64 := fun h =>
        (by omega : i + 1 ≠ 8) ((maskShift_marker mask (i + 1) (by omega)).1 h)
      rw [if_neg hneE, if_neg hne8] at up
      obtain ⟨t, k2, hk2, stT, tp, t6, t28, te, tr, tout, tbpres, tm⟩ :=
        ih (i + 1) u (by omega) (by omega) (by omega) (by omega) up u6 u5
          ((ru _ (by decide)).trans h11) ((ru _ (by decide)).trans h30) u28 eu uData uOut
      have hadd : i + 1 + (n + 1) = i + (n + 1 + 1) := by omega
      rw [hadd] at t6 t28 te tout tbpres
      refine ⟨t, k1 + k2, by omega, st.trans stT, ?_, t6, t28, te,
        ru.trans tr (fun _ h => h) (fun _ h => h), tout,
        fun a ha => (tbpres a (by omega)).trans (uBpres a (by omega)),
        fun a ha => (tm a ha).trans (uMem a ha)⟩
      simpa [show base + (i + 1) + (n + 1) = base + i + (n + 1 + 1) by omega] using tp

private theorem tableLoop {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableCode)
    (hP : ∀ i < 17, P (pc + BitVec.ofNat 64 (4 * i)))
    (src masksBase base : Nat) (masks : Nat → Byte)
    (hblo : VM_HI ≤ base) (hs : src + 14 ≤ MEMORY_BYTES) (hm : masksBase + 32 ≤ MEMORY_BYTES)
    (hSrc : base + 256 ≤ src) (hMasks : base + 256 ≤ masksBase)
    (hal : base % 8 = 0) (hSent : eventAddr 7 < base ∨ base + 256 ≤ eventAddr 7) :
    ∀ n j (s : MachineState), 0 < n → j + n = 32 →
    s.pc = pc → s.getReg .x2 = BitVec.ofNat 64 (masksBase + j) →
    s.getReg .x6 = BitVec.ofNat 64 (base + 8 * j) → s.getReg .x11 = 1#64 →
    s.getReg .x28 = tableAccum masks base j → s.getReg .x30 = BitVec.ofNat 64 (base + 255) →
    EventState src (base + 8 * j) s →
    (∀ i < 14, s.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8) →
    (∀ i < 32, s.getByte (BitVec.ofNat 64 (masksBase + i)) = masks i) →
    (∀ k < j, ∀ i < 8, s.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i) →
    s.getByte (BitVec.ofNat 64 (base + 255)) = 0#8 →
    ∃ t k, k ≤ 120 * n ∧ PSteps img P s k k t ∧ t.pc = pc + 68#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (masksBase + 32) ∧ t.getReg .x6 = BitVec.ofNat 64 (base + 255) ∧
      EventState src (base + 255) t ∧ RegsPreserved clobTable s t ∧
      (∀ k < 32, ∀ i < 8, 8 * k + i < 255 →
        t.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i) ∧
      t.getByte (BitVec.ofNat 64 (base + 255)) = 0#8 ∧
      (∀ a, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro j s hn hj hpc h2 h6 h11 h28 h30 he hd hdata hout hz255
    have fL : fetch img s = some (.base (.LBU .x5 .x2 0#12)) := by
      rw [CodeAt.fetch_at hcode 0 _ rfl s (by simpa using hpc)]; rfl
    have hs2 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (masksBase + j) := by
      rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have vL : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
      rw [hs2]; apply accessValid_1; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega
    let a := (s.setReg .x5 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)
    have stL : PSteps img P s 1 1 a := PSteps.of_lbu (P := P) (by rw [hpc]; simpa using hP 0 (by decide)) fL vL
      (by rw [hs2]; exact safeRange_hi_1 (by omega) (by unfold MEMORY_BYTES at hm; omega))
    have ap : a.pc = pc + 4#64 := by simp [a, hpc]
    have a5 : a.getReg .x5 = (masks j).zeroExtend 64 := by simp [a, hs2, hdata j (by omega)]
    have ar : RegsPreserved [.x5] s a := fun r hr => by
      simp only [a, getReg_setPC_simp, getReg_setReg_simp, List.mem_singleton] at hr ⊢; simp [hr]
    have am : ∀ w, a.getMem w = s.getMem w := fun _ => rfl
    have stP := symRun_psteps_reloc readMask (by decide) (CodeAt.sub hcode 1 2 (by decide))
      (hP_sub (k := 1) (m := 2) hP (by decide)) a ap trivial
    let b := readMask.res.st.toState a (readMask.res.pc.eval a + (pc + 4#64 - 0x1000#64))
    have bp : b.pc = pc + 12#64 := pc_reloc pc 4104#64 4#64 12#64 (by decide)
    have b5 : b.getReg .x5 = maskShift (masks j) 0 := by change a.getReg .x5 ||| 256#64 = _; rw [a5, shift0]
    have b2 : b.getReg .x2 = BitVec.ofNat 64 (masksBase + (j + 1)) := by
      change a.getReg .x2 + 1#64 = _; rw [(ar _ (by decide)).trans h2, ← BitVec.ofNat_add]; congr 1
    have br : RegsPreserved [.x2, .x5] s b := ar.trans (SymState.regsPreserved (clob := [.x2, .x5]) (by decide) a _) (by decide) (by decide)
    have bm : ∀ w, b.getMem w = s.getMem w := fun _ => rfl
    let off := base + 8 * j
    have hbSent : eventAddr 7 < off ∨ off + 8 ≤ eventAddr 7 := by dsimp [off]; rcases hSent with h | h <;> omega
    have bE : EventState src off b := ⟨(br _ (by decide)).trans he.1, (br _ (by decide)).trans he.2⟩
    have bcode : CodeAt img (pc + 12#64) bitCode := CodeAt.sub hcode 3 13 (by decide)
    cases n with
    | zero =>
      obtain rfl : j = 31 := by omega
      obtain ⟨v, kB, hkB, stB, vp, v6, _, ve, vr, vout, vbpres, vm⟩ :=
        byteLoop bcode (hP_sub (k := 3) (m := 13) hP (by decide)) src off (base + 255) (masks 31)
          (tableAccum masks base 31) (by omega) (by omega) hs (by omega) (by omega)
          (by unfold MEMORY_BYTES at hs; omega) hbSent 7 0 b (by decide) (by decide) (by omega)
          (Or.inl (by omega)) bp (by simpa [off] using (br _ (by decide)).trans h6)
          b5 ((br _ (by decide)).trans h11) ((br _ (by decide)).trans h30)
          ((br _ (by decide)).trans h28) bE
          (fun i hi => (getByte_of_memEq bm _).trans (hd i hi)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      have vp' : v.pc = pc + 68#64 := by
        rw [if_pos (by omega)] at vp
        exact vp.trans (pc_add_const pc 12#64 56#64 68#64 rfl)
      have v255 : v.getByte (BitVec.ofNat 64 (base + 255)) = 0#8 := by
        rw [vbpres _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)])),
          getByte_of_memEq bm, hz255]
      refine ⟨v, 1 + 2 + kB, by omega, (stL.trans stP).trans stB, vp',
        (vr _ (by decide)).trans b2, by simpa [off] using v6, by simpa [off] using ve,
        br.trans vr (by decide) (by decide), ?_, v255, fun w hw => (vm w (by dsimp [off]; omega)).trans (bm w)⟩
      intro k hk i hi hlt255
      by_cases hk31 : k = 31
      · subst hk31; exact vout i (by omega)
      · rw [vbpres _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; dsimp [off]; omega)),
          getByte_of_memEq bm]
        exact hout k (by omega) i hi
    | succ n =>
      obtain ⟨v, kB, hkB, stB, vp, v6, v28, ve, vr, vout, vbpres, vm⟩ :=
        byteLoop bcode (hP_sub (k := 3) (m := 13) hP (by decide)) src off (base + 255) (masks j)
          (tableAccum masks base j) (by omega) (by omega) hs (by omega) (by omega)
          (by unfold MEMORY_BYTES at hs; omega) hbSent 8 0 b (by decide) (by decide) (by dsimp [off]; omega)
          (Or.inr rfl) bp (by simpa [off] using (br _ (by decide)).trans h6)
          b5 ((br _ (by decide)).trans h11) ((br _ (by decide)).trans h30)
          ((br _ (by decide)).trans h28) bE
          (fun i hi => (getByte_of_memEq bm _).trans (hd i hi)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      have vp' : v.pc = pc + 64#64 := by
        rw [if_neg (by dsimp [off]; omega)] at vp
        exact vp.trans (pc_add_const pc 12#64 52#64 64#64 rfl)
      have stJ := symRun_psteps_reloc tableJmp (by decide) (CodeAt.sub hcode 16 1 (by decide))
        (hP_sub (k := 16) (m := 1) hP (by decide)) v vp' trivial
      let w := tableJmp.res.st.toState v (tableJmp.res.pc.eval v + (pc + 64#64 - 0x1000#64))
      have wp : w.pc = pc := by
        change 4032#64 + (pc + 64#64 - 0x1000#64) = _; simpa using pc_reloc pc 4032#64 64#64 0#64 (by decide)
      have rw' : RegsPreserved [] v w := SymState.regsPreserved (by decide) v _
      have wm : ∀ x, w.getMem x = v.getMem x := fun _ => rfl
      have rSW : RegsPreserved clobTable s w :=
        (br.trans vr (c := clobTable) (by decide) (by decide)).trans rw' (fun _ h => h) (by decide)
      have wOut : ∀ k < j + 1, ∀ i < 8, w.getByte (BitVec.ofNat 64 (base + 8 * k + i)) = tableCell masks base k i := by
        intro k hk i hi
        rw [getByte_of_memEq wm]
        by_cases hkj : k = j
        · subst hkj; unfold tableCell; simpa [off, Nat.add_assoc] using vout i hi
        · rw [vbpres _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; dsimp [off]; omega)),
            getByte_of_memEq bm]
          exact hout k (by omega) i hi
      have wFrame : ∀ x, x.toNat < base ∨ base + 256 ≤ x.toNat → w.getMem x = s.getMem x := fun x hx =>
        (wm x).trans ((vm x (by dsimp [off]; omega)).trans (bm x))
      have wSrc : ∀ i < 14, w.getByte (BitVec.ofNat 64 (src + i)) = eventData.getD i 0#8 := fun i hi => by
        rw [← hd i hi]; unfold MachineState.getByte; rw [wFrame]; right
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; omega
      have wMasks : ∀ i < 32, w.getByte (BitVec.ofNat 64 (masksBase + i)) = masks i := fun i hi => by
        rw [← hdata i hi]; unfold MachineState.getByte; rw [wFrame]; right
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega
      have w255 : w.getByte (BitVec.ofNat 64 (base + 255)) = 0#8 := by
        rw [getByte_of_memEq wm, vbpres _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hs; omega)]; dsimp [off]; omega)),
          getByte_of_memEq bm, hz255]
      obtain ⟨t, kT, hkT, stT, tp, t2, t6, te, tr, tout, t255, tm⟩ :=
        ih (j + 1) w (by omega) (by omega) wp
          ((rw' _ (by simp)).trans ((vr _ (by decide)).trans b2))
          (by rw [rw' _ (by simp), v6]; congr 1)
          ((rSW _ (by decide)).trans h11)
          ((rw' _ (by simp)).trans v28)
          ((rSW _ (by decide)).trans h30)
          (by have hE : EventState src (off + (0 + 8)) w := ⟨(rw' _ (by simp)).trans ve.1, (rw' _ (by simp)).trans ve.2⟩
              simpa [EventState, show off + (0 + 8) = base + 8 * (j + 1) by dsimp [off]; omega] using hE)
          wSrc wMasks wOut w255
      exact ⟨t, 1 + 2 + kB + 1 + kT, by omega, (((stL.trans stP).trans stB).trans stJ).trans stT,
        tp, t2, t6, te, rSW.trans tr (fun _ h => h) (fun _ h => h), tout, t255,
        fun x hx => (tm x hx).trans (wFrame x hx)⟩

private theorem enterTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEntryCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h11 : s.getReg .x11 = 1#64)
    (h4 : s.getReg .x4 = 0x1000000#64) :
    ∃ t cyc, cyc ≤ 2 ∧ PSteps img P s cyc cyc t ∧ t.pc = pc + 8#64 ∧
      t.getReg .x6 = (if k = 1 then 0xfff970#64 else s.getReg .x6) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have selectCode : CodeAt img pc tableSelect := by simpa [tableSelect] using CodeAt.sub hcode 0 1 (by decide)
  have st := symRun_psteps_reloc selectTable (by decide) selectCode
    (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [tableSelect] at hi; omega)) s hpc trivial
  let u := selectTable.res.st.toState s (selectTable.res.pc.eval s + (pc - 0x1000#64))
  have ur : RegsPreserved [] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hcond : (s.getReg .x31 != s.getReg .x11) = decide (k ≠ 1) := by
    rw [h31, h11]; rcases kin with rfl | rfl | rfl | rfl <;> decide
  have up : u.pc = if k = 1 then pc + 4#64 else pc + 8#64 := by
    have raw : u.pc = (if (s.getReg .x31 != s.getReg .x11) = true then 4104#64 else 4100#64) + (pc - 0x1000#64) := rfl
    rw [raw, hcond]; by_cases h : k = 1 <;> (simp [h]; bv_omega)
  by_cases h : k = 1
  · rw [if_pos h] at up
    have stM := symRun_psteps_reloc loadMtBase (by decide) (CodeAt.sub hcode 1 1 (by decide))
      (hP_sub (k := 1) (m := 1) hP (by decide)) u up trivial
    let t := loadMtBase.res.st.toState u (loadMtBase.res.pc.eval u + (pc + 4#64 - 0x1000#64))
    refine ⟨t, 2, le_rfl, st.trans stM, by change 4100#64 + (pc + 4#64 - 0x1000#64) = _; bv_omega, ?_,
      ur.trans (SymState.regsPreserved (clob := [.x6]) (by decide) u _) (by decide) (by decide), fun a => um a⟩
    rw [if_pos h]; change u.getReg .x4 + 0xfffffffffffff970#64 = _; rw [ur _ (by decide), h4]; decide
  · rw [if_neg h] at up ⊢
    exact ⟨u, 1, by decide, st, up, ur _ (by decide), ur.mono (by decide), um⟩

private theorem setupTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableSetupCode)
    (hP : ∀ i < 2, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, PSteps img P s 2 2 t ∧ t.pc = pc + 8#64 ∧ t.getReg .x28 = 0#64 ∧
      t.getReg .x30 = s.getReg .x6 + 255#64 ∧ RegsPreserved [.x28, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_psteps_reloc tableSetup (by decide) hcode hP s hpc trivial
  let t := tableSetup.res.st.toState s (tableSetup.res.pc.eval s + (pc - 0x1000#64))
  refine ⟨t, st, ?_, rfl, rfl, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  change 4104#64 + (pc - 0x1000#64) = _; simpa using pc_reloc pc 4104#64 0#64 8#64 (by decide)

private theorem finishTable {img : Image} {P : Word → Prop} {pc : Word} (hcode : CodeAt img pc tableEndCode)
    (hP : ∀ i < 3, P (pc + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = pc) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, PSteps img P s 3 3 t ∧ t.pc = (if k = 1 then pc + 12#64 else pc - 84#64) ∧
      t.getReg .x6 = s.getReg .x6 + 1#64 ∧ t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧
      RegsPreserved [.x6, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_psteps_reloc countTable (by decide) hcode hP s hpc trivial
  let t := countTable.res.st.toState s (countTable.res.pc.eval s + (pc - 0x1000#64))
  have kin : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have u31 : s.getReg .x31 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
    rw [h31]; rcases kin with rfl | rfl | rfl | rfl <;> decide
  refine ⟨t, st, ?_, rfl, u31, SymState.regsPreserved (by decide) s _, fun _ => rfl⟩
  have raw : t.pc = (if (s.getReg .x31 + 0xffffffffffffffff#64 != 0#64) = true then 4012#64 else 4108#64) +
      (pc - 0x1000#64) := rfl
  rw [raw, u31]
  have yes : 4108#64 + (pc - 0x1000#64) = pc + 12#64 := by simpa only [BitVec.add_zero] using pc_reloc pc 4108#64 0#64 12#64 (by decide)
  have no : 4012#64 + (pc - 0x1000#64) = pc - 84#64 := by bv_omega
  rcases kin with rfl | rfl | rfl | rfl <;> first | exact yes | exact no

private abbrev PackedAt (s : MachineState) (src : Nat) : Prop :=
  ∀ i < 142, s.getByte (BitVec.ofNat 64 (src + i)) = mtPacked55.getD i 0#8

private abbrev TableAt (s : MachineState) (base : Nat) (bs : List Byte) : Prop :=
  ∀ k < 32, s.getMem (BitVec.ofNat 64 (base + 8 * k)) = bytesToWordLE ((bs.drop (8 * k)).take 8)

private def MatchesTable (base off : Nat) (bs : List Byte) : Prop :=
  ∀ k : Fin 32, ∀ b : Fin 8,
    (if 8 * k.val + b.val < 255 then tableCell (fun i => mtPacked55.getD (off + i) 0#8) base k b else 0#8) =
    extractByte (bytesToWordLE ((bs.drop (8 * k.val)).take 8)) b

private theorem packedEvents :
    ∀ i : Fin 14, mtPacked55.getD (128 + i.val) 0#8 = eventData.getD i 0#8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tableConstants :
    MatchesTable 0xffe4f0 0 r0Bytes ∧ MatchesTable 0xffe5f0 32 r1Bytes ∧
    MatchesTable 0xffe6f0 64 r14Bytes ∧ MatchesTable 0xfff970 96 mtBytes := by
  unfold MatchesTable; decide +kernel

private def nextBase (base k : Nat) : Nat := if k = 2 then 0xfff970 else base + 256

private theorem keepPacked {s t : MachineState} {src base : Nat} (hs : src + 142 ≤ MEMORY_BYTES)
    (hbase : base + 256 ≤ src) (hal : base % 8 = 0)
    (hm : ∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : PackedAt s src) : PackedAt t src := by
  intro i hi; rw [← hd i hi]; unfold MachineState.getByte; rw [hm]; right
  have ha := bv_ofNat_toNat_of_lt (n := src + i) (by unfold MEMORY_BYTES at hs; omega)
  rw [alignToDword_toNat, ha]; omega

private theorem keepTable {s t : MachineState} {base fresh : Nat} {bs : List Byte}
    (hb : base + 256 ≤ MEMORY_BYTES) (disjoint : base + 256 ≤ fresh ∨ fresh + 256 ≤ base)
    (hm : ∀ a : Word, a.toNat < fresh ∨ fresh + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : TableAt s base bs) : TableAt t base bs := by
  intro j hj; rw [hm, hd j hj]; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]; omega

private theorem runOne {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 26, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R + 8#64) (src base off k : Nat) (bs : List Byte)
    (hblo : VM_HI ≤ base) (hs : src + 142 ≤ MEMORY_BYTES) (hoff : off + 32 ≤ 142) (hbase : base + 256 ≤ src)
    (hal : base % 8 = 0) (hsent : eventAddr 7 < base ∨ base + 256 ≤ eventAddr 7)
    (hk : 1 ≤ k ∧ k ≤ 4) (hnext : cursor (base + 255) = cursor (nextBase base k))
    (hconstants : MatchesTable base off bs) (hmt : k = 1 → base = 0xfff970)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (src + off))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (if k = 1 then 0xffe7f0 else base))
    (h11 : s.getReg .x11 = 1#64) (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h4 : s.getReg .x4 = 0x1000000#64)
    (he : EventState (src + 128) base s) (hd : PackedAt s src)
    (hz255 : s.getByte (BitVec.ofNat 64 (base + 255)) = 0#8) :
    ∃ t cyc, cyc ≤ 3900 ∧ PSteps img P s cyc cyc t ∧
      t.pc = (if k = 1 then R + 104#64 else R + 8#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + (off + 32)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ EventState (src + 128) (nextBase base k) t ∧
      TableAt t base bs ∧
      (∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved clobAll s t := by
  have entry : CodeAt img (R + 8#64) tableEntryCode := CodeAt.sub hcode 2 2 (by decide)
  have init : CodeAt img (R + 16#64) tableSetupCode := CodeAt.sub hcode 4 2 (by decide)
  have loop : CodeAt img (R + 24#64) tableCode := CodeAt.sub hcode 6 17 (by decide)
  have tail : CodeAt img (R + 92#64) tableEndCode := CodeAt.sub hcode 23 3 (by decide)
  obtain ⟨p, cP, hcP, stP, pp, p6, pr, pm⟩ := enterTable entry (hP_sub (k := 2) (m := 2) hP (by decide)) s hpc k hk h31 h11 h4
  have pPC := pp.trans (pc_add_const R 8#64 8#64 16#64 rfl)
  have pBase : p.getReg .x6 = BitVec.ofNat 64 base := by
    by_cases h : k = 1
    · rw [p6, if_pos h, hmt h]
    · rw [p6, if_neg h, h6, if_neg h]
  obtain ⟨u, stU, up, u28, u30, rU, mU⟩ := setupTable init (hP_sub (k := 4) (m := 2) hP (by decide)) p pPC
  have ur := pr.trans rU (c := [.x6, .x28, .x30]) (by decide) (by decide)
  have um : ∀ a, u.getMem a = s.getMem a := fun a => (mU a).trans (pm a)
  have uPC := up.trans (pc_add_const R 16#64 8#64 24#64 rfl)
  let masks := fun i : Nat => mtPacked55.getD (off + i) 0#8
  have uE : EventState (src + 128) base u := ⟨(ur _ (by decide)).trans he.1, (ur _ (by decide)).trans he.2⟩
  have uEnd : u.getReg .x30 = BitVec.ofNat 64 (base + 255) := by rw [u30, pBase, ← BitVec.ofNat_add]
  obtain ⟨v, cV, hcV, stV, vp, v2, v6, ve, vr, vCells, v255, vm⟩ :=
    tableLoop loop (hP_sub (k := 6) (m := 17) hP (by decide)) (src + 128) (src + off) base masks hblo
      (by omega) (by omega) (by omega) (by omega) hal hsent 32 0 u (by decide) (by decide) uPC
      (by simpa using (ur _ (by decide)).trans h2) (by simpa using (rU _ (by decide)).trans pBase)
      ((ur _ (by decide)).trans h11) u28 uEnd (by simpa using uE)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)]; exact packedEvents ⟨i, hi⟩)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)])
      (by simp) ((getByte_of_memEq um _).trans hz255)
  have vPC := vp.trans (pc_add_const R 24#64 68#64 92#64 rfl)
  have bR : RegsPreserved clobAll s v := ur.trans vr (by decide) (by decide)
  obtain ⟨t, stT, tp, t6, t31, tr, tm⟩ := finishTable tail (hP_sub (k := 23) (m := 3) hP (by decide)) v vPC k hk
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans h31))
  refine ⟨t, cP + 2 + cV + 3, by omega, ((stP.trans stU).trans stV).trans stT, ?_,
    (tr _ (by decide)).trans (by rw [v2, Nat.add_assoc]),
    by rw [t6, v6, ← BitVec.ofNat_add], t31, ?_, ?_,
    fun a ha => (tm a).trans ((vm a ha).trans (um a)),
    bR.trans tr (fun _ h => h) (by decide)⟩
  · rw [tp]; split_ifs
    · exact pc_add_const R 92#64 12#64 104#64 rfl
    · rw [BitVec.sub_eq_add_neg]; exact pc_add_const R 92#64 (-84#64) 8#64 rfl
  · rw [EventState, ← hnext]; exact ⟨(tr _ (by decide)).trans ve.1, (tr _ (by decide)).trans ve.2⟩
  · intro j hj
    have hh : base + 8 * j + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at hs; omega
    refine wordOfBytes t (base + 8 * j) (by omega) hh _ fun b hb => ?_
    rw [getByte_of_memEq tm]
    have hconst := hconstants ⟨j, hj⟩ ⟨b, hb⟩
    by_cases hlt : 8 * j + b < 255
    · rw [if_pos hlt] at hconst; rw [vCells j hj b hb hlt, hconst]
    · have heq : 8 * j + b = 255 := by omega
      rw [if_neg hlt] at hconst
      rw [show base + 8 * j + b = base + 255 by omega, v255, hconst]

theorem run_body_psteps {img : Image} {P : Word → Prop} {R : Word} (hcode : CodeAt img R bodyWords)
    (hP : ∀ i < 26, P (R + BitVec.ofNat 64 (4 * i)))
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx11 : s.getReg .x11 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase)
    (hz0 : s.getByte (BitVec.ofNat 64 (0xffe4f0 + 255)) = 0#8)
    (hz1 : s.getByte (BitVec.ofNat 64 (0xffe5f0 + 255)) = 0#8)
    (hz14 : s.getByte (BitVec.ofNat 64 (0xffe6f0 + 255)) = 0#8)
    (hzmt : s.getByte (BitVec.ofNat 64 (0xfff970 + 255)) = 0#8) :
    ∃ t cyc, cyc ≤ 15700 ∧ PSteps img P s cyc cyc t ∧ t.pc = R + 104#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      TableAt t 0xffe4f0 r0Bytes ∧ TableAt t 0xffe5f0 r1Bytes ∧
      TableAt t 0xffe6f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  have ic : CodeAt img R eventInitCode := by
    have hc : CodeAt img (R + 0#64) eventInitCode := CodeAt.sub hcode 0 2 (by decide)
    simpa only [BitVec.add_zero] using hc
  have st := symRun_psteps_reloc initEvents (by decide) ic
    (fun i hi => by simpa [BitVec.add_zero] using hP i (by simp [eventInitCode] at hi; omega)) s hpc trivial
  let u := initEvents.res.st.toState s (initEvents.res.pc.eval s + (R - 0x1000#64))
  have up : u.pc = R + 8#64 := by change 4104#64 + (R - 0x1000#64) = _; simpa using pc_reloc R 4104#64 0#64 8#64 (by decide)
  have ur : RegsPreserved [.x10, .x29] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (srcBase + 0) := by rw [ur _ (by decide), hx2, Nat.add_zero]
  have ue : EventState (srcBase + 128) 0xffe4f0 u :=
    ⟨by have hcur0 : cursor 0xffe4f0 = 0 := by decide
        change s.getReg .x2 + 128#64 = _; rw [hx2, ← BitVec.ofNat_add, hcur0],
     by change s.getReg .x6 + 187#64 = _; rw [hx6]; decide⟩
  obtain ⟨q0, c0, hc0, st0, p0, q02, q06, q031, e0, h0, m0, r0⟩ :=
    runOne hcode hP u up srcBase 0xffe4f0 0 4 r0Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.1 (by decide)
      u2 ((ur _ (by decide)).trans hx6) ((ur _ (by decide)).trans hx11) ((ur _ (by decide)).trans hx31)
      ((ur _ (by decide)).trans hx4) ue (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
      ((getByte_of_memEq um _).trans hz0)
  have rq0 : RegsPreserved clobAll s q0 := ur.trans r0 (by decide) (fun _ h => h)
  have dq0 := keepPacked hsb_hi (by omega) (by decide) m0 (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  have kByte : ∀ {a b : MachineState} {lo hi p : Nat},
      (∀ w : Word, w.toNat < lo ∨ hi ≤ w.toNat → b.getMem w = a.getMem w) →
      (p < lo ∨ hi ≤ p) → lo % 8 = 0 → hi % 8 = 0 → p < 0x1000000 →
      b.getByte (BitVec.ofNat 64 p) = a.getByte (BitVec.ofNat 64 p) := fun hm hp hlo hhi hlt => by
    unfold MachineState.getByte; rw [hm]; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨q1, c1, hc1, st1, p1, q12, q16, q131, e1, h1, m1, r1⟩ :=
    runOne hcode hP q0 p0 srcBase 0xffe5f0 32 3 r1Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.1 (by decide)
      q02 q06 ((rq0 _ (by decide)).trans hx11) q031 ((rq0 _ (by decide)).trans hx4) e0 dq0
      ((kByte m0 (by decide) (by decide) (by decide) (by decide)).trans ((getByte_of_memEq um _).trans hz1))
  have rq1 := rq0.trans r1 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq1 := keepPacked hsb_hi (by omega) (by decide) m1 dq0
  obtain ⟨q14, c14, hc14, st14, p14, q142, q146, q1431, e14, h14, m14, r14⟩ :=
    runOne hcode hP q1 p1 srcBase 0xffe6f0 64 2 r14Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.1 (by decide)
      q12 q16 ((rq1 _ (by decide)).trans hx11) q131 ((rq1 _ (by decide)).trans hx4) e1 dq1
      ((kByte m1 (by decide) (by decide) (by decide) (by decide)).trans
        ((kByte m0 (by decide) (by decide) (by decide) (by decide)).trans ((getByte_of_memEq um _).trans hz14)))
  have rq14 := rq1.trans r14 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq14 := keepPacked hsb_hi (by omega) (by decide) m14 dq1
  obtain ⟨t, cMt, hcMt, stMt, pMt, _, t6, _, eMt, hMt, mMt, rMt⟩ :=
    runOne hcode hP q14 p14 srcBase 0xfff970 96 1 mtBytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.2 (by decide)
      q142 q146 ((rq14 _ (by decide)).trans hx11) q1431 ((rq14 _ (by decide)).trans hx4) e14 dq14
      ((kByte m14 (by decide) (by decide) (by decide) (by decide)).trans
        ((kByte m1 (by decide) (by decide) (by decide) (by decide)).trans
          ((kByte m0 (by decide) (by decide) (by decide) (by decide)).trans ((getByte_of_memEq um _).trans hzmt))))
  have tr := rq14.trans rMt (c := clobAll) (fun _ h => h) (fun _ h => h)
  have hcursor : 128 + 2 * cursor (nextBase 0xfff970 1) = 142 := by decide +kernel
  have tSrc : t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) := by
    have he := eMt.1
    change t.getReg .x10 = BitVec.ofNat 64 (srcBase + 128 + 2 * cursor (nextBase 0xfff970 1)) at he
    rw [Nat.add_assoc, hcursor] at he; exact he
  refine ⟨t, 2 + c0 + c1 + c14 + cMt, by omega, (((st.trans st0).trans st1).trans st14).trans stMt,
    pMt, tSrc, t6, (tr _ (by decide)).trans hx4,
    keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 (keepTable (by decide) (by decide) m1 h0)),
    keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 h1),
    keepTable (by decide) (by decide) mMt h14, hMt,
    fun a ha => (mMt a (by omega)).trans ((m14 a (by omega)).trans ((m1 a (by omega)).trans ((m0 a (by omega)).trans (um a)))), tr⟩

end ShrincsGolfCandidate.S2769.Machine.SgGen.MtExpand


namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgGen.NibbleTail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- All 656 bytes of `sgData656` sit at `SG_DB = 0xfffd70`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 656, s.getByte (BitVec.ofNat 64 (0xfffd70 + i)) = sgData656.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd70 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd70#64 sgData656) := by
  intro i hi
  have hlen := sgData656_len_eq
  have h := getByte_writeBytesAsWords_eq s 0xfffd70#64 sgData656 (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd70#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd70 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd70) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem lebAt_bootGuestInit (sk : SecretKey) (msg : Message) : LebAt (bootGuestInit sk msg) := by
  unfold bootGuestInit
  exact ((LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk)
    (by simp [bytes])).writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg) (by simp [bytes]) |>.setReg _ _

/-! ### Pure `s2755` `msWords` generator model (`mp144`, 7 trees, 560 dwords) -/

def treeHs : List Nat := [9, 10, 8, 9, 6, 7, 9]
def treeTrails : List Nat := [0, 0, 0, 0, 3, 2, 0]
def treeRs : List Nat := [8, 3, 5, 5, 5, 5, 8]
def treeTids : List Nat := [0, 1, 6, 3, 4, 5, 2]
def treeOffs : List Nat := [0, 22, 46, 66, 88, 104, 122, 144]
def treeWOffs : List Nat := [0, 80, 168, 240, 320, 400, 480, 560]

def treeH (t : Nat) : Nat := treeHs.getD t 0
def treeTrail (t : Nat) : Nat := treeTrails.getD t 0
def treeR (t : Nat) : Nat := treeRs.getD t 0
def treeTid (t : Nat) : Nat := treeTids.getD t 0
def treeOff (t : Nat) : Nat := treeOffs.getD t 0
def treeWOff (t : Nat) : Nat := treeWOffs.getD t 0
def rowOff (t r : Nat) : Nat := treeOff t + 2 + 2 * r

def rowPair (off : Nat) : Word :=
  (mp144.getD off 0#8).zeroExtend 64 ||| ((mp144.getD (off + 1) 0#8).zeroExtend 64 <<< 8)

def treeHasOff (t : Nat) : Word :=
  if (0#64 : Word).ult (BitVec.ofNat 64 (treeTid t) ^^^ 3#64) then 1#64 else 0#64

def rowC5 (t off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then (if treeHasOff t ≠ 0#64 then 9#64 else 22#64) else rowPair off &&& 15#64

def rowC2 (off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then rowPair off else rowPair off >>> 4

def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 := rowC5 t off (r = 1)
  let c2 := rowC2 off (r = 1)
  let tid : Word := BitVec.ofNat 64 (treeTid t)
  let isFts : Word := tid >>> 2
  let rw : Word := BitVec.ofNat 64 r
  let hw : Word := BitVec.ofNat 64 H
  let c1 : Word := if r = H then (c2 * 48#64) >>> 1 else c2 * 48#64
  let sh : Word := c1 <<< (rw.toNat % 64)
  let c0 : Word := cur0 - sh
  let cur0' : Word := cur0 + sh
  let c3 : Word := (1#64 <<< ((c5 + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  let d : Word := 1#64 <<< ((c5 + rw).toNat % 64)
  let c4 : Word := cur7 - d
  let c7 : Word := if r = 1 then c4 else cur7
  let cur7' : Word := if r = 1 then cur7 + d else cur7 + d + d
  let diff : Word := hw - rw
  let c6 : Word :=
    if isFts = 0#64 then
      let d' := if diff = 0#64 then diff else diff + 0xffffffffffffffff#64
      (((d' <<< 28) + (tid <<< 12)) + 0x200#64) - (0x10000#64 <<< (rw.toNat % 64))
    else
      let d2 := diff + 0xfffffffffffffffe#64
      if BitVec.slt 0#64 d2 = false then
        ((0#64 - d2) <<< 28) + 0x500#64
      else
        (((d2 + 0xffffffffffffffff#64) <<< 28) + 0x600#64) - (0x10000#64 <<< (rw.toNat % 64))
  ([c0, c1, c2, c3, c4, c5, c6, c7], cur0', cur7')

def rowState (t : Nat) : Nat → Word × Word
  | 0 => (0x190000#64, 0x5b8000#64)
  | k + 1 =>
    let (c0, c7) := rowState t k
    let (_, c0', c7') := genRow t (treeH t) (k + 1) c0 c7 (rowOff t (k + 1))
    (c0', c7')

def rowWords (t r : Nat) : List Word :=
  let (c0, c7) := rowState t (r - 1)
  (genRow t (treeH t) r c0 c7 (rowOff t r)).1

def hdrWords (t : Nat) : List Word :=
  let isFts : Word := BitVec.ofNat 64 (treeTid t) >>> 2
  [rowPair (treeOff t), BitVec.ofNat 64 (treeR t), (isFts <<< 7) - isFts, treeHasOff t]

def msWordRaw (k : Nat) : Word :=
  if k = 167 then msWords.getD 167 0 + 512#64
  else if k = 303 then msWords.getD 303 0 + 6000#64
  else if k = 308 then msWords.getD 308 0 + 12000#64
  else if k = 311 then msWords.getD 311 0 + 12000#64
  else if k = 316 then msWords.getD 316 0 + 12000#64
  else if k = 319 then msWords.getD 319 0 + 13600#64
  else msWords.getD k 0

theorem treeParam_ok : ∀ t < 7,
    1 ≤ treeH t ∧ treeH t + treeTrail t ≤ 10 ∧
    treeOff (t + 1) = treeOff t + 4 + 2 * treeH t ∧
    treeOff (t + 1) ≤ 144 ∧
    treeOff t % 2 = 0 ∧
    treeWOff (t + 1) = treeWOff t + 8 * (1 + treeH t + treeTrail t) ∧
    treeWOff (t + 1) ≤ 560 ∧
    ((mp144.getD (treeOff t + 2) 0#8).zeroExtend 64 &&& 15#64) = BitVec.ofNat 64 (treeH t) ∧
    ((mp144.getD (treeOff t + 2) 0#8).zeroExtend 64 >>> 4) = BitVec.ofNat 64 (treeTrail t) ∧
    ((mp144.getD (treeOff t + 3) 0#8).zeroExtend 64 &&& 15#64) = BitVec.ofNat 64 (treeR t) ∧
    ((mp144.getD (treeOff t + 3) 0#8).zeroExtend 64 >>> 4) = BitVec.ofNat 64 (treeTid t) := by decide +kernel

theorem treeOff_7 : treeOff 7 = 144 := by decide
theorem treeWOff_7 : treeWOff 7 = 560 := by decide

theorem slt_small : ∀ a < 16, ∀ b < 16,
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by decide

theorem hdrWords_eq : ∀ t < 7, ∀ j < 4,
    (hdrWords t).getD j 0 = msWordRaw (treeWOff t + j) := by decide +kernel

theorem hdrZero_eq : ∀ t < 7, ∀ j < 4,
    msWordRaw (treeWOff t + 4 + j) = 0#64 := by decide +kernel

theorem rowWords_eq : ∀ t < 7, ∀ r < 10, ∀ j < 8,
    r < treeH t → (rowWords t (r + 1)).getD j 0 = msWordRaw (treeWOff t + 8 * (r + 1) + j) := by decide +kernel

theorem trailZero_eq : ∀ t < 7, ∀ r < 10, ∀ j < 8,
    treeH t ≤ r → r < treeH t + treeTrail t → msWordRaw (treeWOff t + 8 * (r + 1) + j) = 0#64 := by decide +kernel

private theorem sgData_mp_all : ∀ i < 144, sgData656.getD (2 + i) 0#8 = mp144.getD i 0#8 := by decide +kernel
private theorem sgData_mt_all : ∀ i < 142, sgData656.getD (146 + i) 0#8 = mtPacked55.getD i 0#8 := by decide +kernel
private theorem sgData_rd_all : ∀ i < 252, sgData656.getD (288 + i) 0#8 = rodecBytes55.getD i 0#8 := by decide +kernel
private theorem sgData_lz_all : ∀ i < 116, sgData656.getD (540 + i) 0#8 = lzBytes55.getD i 0#8 := by decide +kernel

/-! ### `sgBootCode` slices (`180` words at `0x5104`) -/

def sgGenCore : List (BitVec 32) := sgBootCode.take 115
def sgMtPrep : List (BitVec 32) := (sgBootCode.drop 115).take 2
def sgRodecPrep : List (BitVec 32) := (sgBootCode.drop 143).take 1
def sgEpilogue : List (BitVec 32) := sgBootCode.drop 177

theorem sgBoot_len : sgBootCode.length = 180 := by decide
theorem sgBoot_mtBody : (sgBootCode.drop 117).take 26 = MtExpand.bodyWords := by decide +kernel
theorem sgBoot_rodec : (sgBootCode.drop 144).take 19 = Rodec.rodecCode := by decide +kernel
theorem sgBoot_vf : (sgBootCode.drop 163).take 14 = NibbleTail.vfWords := by decide +kernel

private theorem lbu_step {img : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0) (hP : P s.pc) (hlo : VM_HI ≤ A)
    (hf : fetch img s = some (.base (.LBU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (hlt : A + 1 ≤ 0x1000000) :
    ∃ t, PSteps img P s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := PSteps.of_lbu (P := P) hP hf hv (by rw [hA]; exact safeRange_hi_1 hlo (by omega))
  refine ⟨_, hst, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem getHalfword_eq_bytes (s : MachineState) (A : Nat) (ha : A % 2 = 0) (hlt : A + 1 < 2 ^ 64) :
    (s.getHalfword (BitVec.ofNat 64 A)).zeroExtend 64 =
      (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 |||
        ((s.getByte (BitVec.ofNat 64 (A + 1))).zeroExtend 64 <<< 8) := by
  have hx : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hy : (BitVec.ofNat 64 (A + 1)).toNat = A + 1 := bv_ofNat_toNat_of_lt hlt
  have hw : alignToDword (BitVec.ofNat 64 (A + 1)) = alignToDword (BitVec.ofNat 64 A) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, alignToDword_toNat, hx, hy]; omega
  have hcases : A % 8 = 0 ∨ A % 8 = 2 ∨ A % 8 = 4 ∨ A % 8 = 6 := by omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [hw, byteOffset_eq, byteOffset_eq, hx, hy, Nat.add_mod]
  generalize s.getMem (alignToDword (BitVec.ofNat 64 A)) = w
  rcases hcases with h | h | h | h <;> rw [h] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [extractHalfword, extractByte, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  all_goals
    by_cases h₁ : i < 8
    · simp [hi, h₁, show i < 16 by omega]
    · by_cases h₂ : i < 16
      · simp [hi, h₁, h₂, show i - 8 < 8 by omega, show i - 8 < 64 by omega]
        all_goals (congr 1; omega)
      · simp [hi, h₁, h₂, show ¬ i - 8 < 8 by omega]

private theorem lhu_step {img : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0) (hP : P s.pc) (hlo : VM_HI ≤ A)
    (hf : fetch img s = some (.base (.LHU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (ha : A % 2 = 0) (hlt : A + 2 ≤ 0x1000000) :
    ∃ t, PSteps img P s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = ((s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 |||
        ((s.getByte (BitVec.ofNat 64 (A + 1))).zeroExtend 64 <<< 8)) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rwa [bv_ofNat_toNat_of_lt (by omega)]
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .hu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, PSteps.step hf hs (by change SafeWord (s.getReg rs1 + signExtend12 off); rw [hA]; exact safeRange_hi_1 hlo (by omega)) hP (PSteps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA, getHalfword_eq_bytes s A ha (by omega)]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private def sgBlk (i n : Nat) : List (BitVec 32) := (sgGenCore.drop i).take n

shrincs_block symInit     := symRun {} (sgBlk 0 8)   0x1000#64 10
shrincs_block symHdr      := symRun {} (sgBlk 11 18) 0x1000#64 20
shrincs_block symRowBr    := symRun {} (sgBlk 30 2)  0x1000#64 4
shrincs_block symRowR1a   := symRun {} (sgBlk 32 2)  0x1000#64 4
shrincs_block symRowR1b   := symRun {} (sgBlk 34 2)  0x1000#64 4
shrincs_block symRowGt1   := symRun {} (sgBlk 36 2)  0x1000#64 4
shrincs_block symR1       := symRun {} (sgBlk 38 3)  0x1000#64 5
shrincs_block symLast     := symRun {} (sgBlk 41 1)  0x1000#64 3
shrincs_block symR2       := symRun {} (sgBlk 42 12) 0x1000#64 14
shrincs_block symRgt1     := symRun {} (sgBlk 54 2)  0x1000#64 4
shrincs_block symReq1     := symRun {} (sgBlk 56 1)  0x1000#64 3
shrincs_block symC6Br     := symRun {} (sgBlk 57 2)  0x1000#64 4
shrincs_block symC6HtChk  := symRun {} (sgBlk 59 1)  0x1000#64 3
shrincs_block symC6HtDec  := symRun {} (sgBlk 60 1)  0x1000#64 3
shrincs_block symC6HtEnd  := symRun {} (sgBlk 61 5)  0x1000#64 7
shrincs_block symC6FtsBr  := symRun {} (sgBlk 66 2)  0x1000#64 4
shrincs_block symC6FtsLo  := symRun {} (sgBlk 68 3)  0x1000#64 5
shrincs_block symC6Sub    := symRun {} (sgBlk 71 3)  0x1000#64 5
shrincs_block symC6Fhi    := symRun {} (sgBlk 74 3)  0x1000#64 5
shrincs_block symStore    := symRun {} (sgBlk 77 11) 0x1000#64 13
shrincs_block symNextTr   := symRun {} (sgBlk 88 4)  0x1000#64 6
shrincs_block symPatch    := symRun { noAlias := true } (sgBlk 92 23) 0x1000#64 26
shrincs_block symMtPrep   := symRun {} sgMtPrep 0x1000#64 4
shrincs_block symRdPrep   := symRun {} sgRodecPrep 0x1000#64 3
shrincs_block symEpi      := symRun {} sgEpilogue 0x53c8#64 5

private theorem row_load {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 116#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t r))
    (ha1 : s.getReg .x11 = 1#64) (hs2 : s.getReg .x18 = treeHasOff t)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r) (hdata : LebAt s) :
    ∃ u k, k ≤ 7 ∧ PSteps img P s k k u ∧ u.pc = R + 152#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t (r + 1)) ∧
      u.getReg .x26 = rowC5 t (rowOff t r) (r = 1) ∧ u.getReg .x30 = rowC2 (rowOff t r) (r = 1) ∧
      (∀ reg, reg ∉ [Reg.x2, .x26, .x30] → u.getReg reg = s.getReg reg) ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  set off := rowOff t r with hoff
  have hal' : (0xfffd72 + off) % 2 = 0 := by unfold rowOff at hoff; omega
  have hbound : off + 2 ≤ 144 := by unfold rowOff at hoff; omega
  obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (img := img) (P := P) (rd := .x30) (rs1 := .x2) (off := 0#12)
    (A := 0xfffd72 + off) (by decide) (by rw [hpc]; exact hP 29 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 29 0x00015f03#32 rfl s hpc]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) hal' (by omega)
  have px1 : x.pc = R + 120#64 := px.trans (by rw [hpc]; exact pc_add_const R 116#64 4#64 120#64 (by decide))
  have x30 : x.getReg .x30 = rowPair off := by
    rw [rx, show 0xfffd72 + off = 0xfffd70 + (2 + off) by omega,
      show 0xfffd70 + (2 + off) + 1 = 0xfffd70 + (2 + (off + 1)) by omega,
      hdata (2 + off) (by omega), hdata (2 + (off + 1)) (by omega),
      sgData_mp_all off (by omega), sgData_mp_all (off + 1) (by omega), rowPair]
  have stBr := symRun_psteps_reloc symRowBr (by decide) (CodeAt.sub hcode 30 2 (by decide))
    (hP_sub (k := 30) (m := 2) hP (by decide)) x px1 trivial
  let v := symRowBr.res.st.toState x (symRowBr.res.pc.eval x + (R + 120#64 - 0x1000#64))
  have vr : ∀ reg, reg ≠ .x2 → v.getReg reg = x.getReg reg := fun reg hne =>
    SymState.regsPreserved (clob := [.x2]) (by decide) x _ reg (by simpa using hne)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t (r + 1)) := by
    change x.getReg .x2 + 2#64 = _
    rw [rxne .x2 (by decide), hsp, bv_ofNat_add, hoff]
    congr 1
  have vp : v.pc = if r = 1 then R + 128#64 else R + 144#64 := by
    have raw : v.pc = (if x.getReg .x25 != x.getReg .x11 then 4120#64 else 4104#64) + (R + 120#64 - 0x1000#64) := rfl
    rw [raw, rxne .x25 (by decide), rxne .x11 (by decide), hs9, ha1]
    by_cases he : r = 1
    · subst he; simp [pc_reloc R 4104#64 120#64 128#64 (by decide)]
    · rw [bne_iff_ne.mpr (ofNat_ne he (by omega) (by decide))]
      simp [he, pc_reloc R 4120#64 120#64 144#64 (by decide)]
  by_cases he : r = 1
  · have vp1 : v.pc = R + 128#64 := by rw [vp, if_pos he]
    have stA := symRun_psteps_reloc symRowR1a (by decide) (CodeAt.sub hcode 32 2 (by decide))
      (hP_sub (k := 32) (m := 2) hP (by decide)) v vp1 trivial
    let w := symRowR1a.res.st.toState v (symRowR1a.res.pc.eval v + (R + 128#64 - 0x1000#64))
    have wr : ∀ reg, reg ≠ .x26 → w.getReg reg = v.getReg reg := fun reg hne =>
      SymState.regsPreserved (clob := [.x26]) (by decide) v _ reg (by simpa using hne)
    have wp : w.pc = if treeHasOff t ≠ 0#64 then R + 152#64 else R + 136#64 := by
      have raw : w.pc = (if v.getReg .x18 != 0#64 then 4120#64 else 4104#64) + (R + 128#64 - 0x1000#64) := rfl
      rw [raw, vr .x18 (by decide), rxne .x18 (by decide), hs2]
      by_cases h0 : treeHasOff t = 0#64
      · simp [h0, pc_reloc R 4104#64 128#64 136#64 (by decide)]
      · rw [bne_iff_ne.mpr h0]; simp [h0, pc_reloc R 4120#64 128#64 152#64 (by decide)]
    by_cases h0 : treeHasOff t ≠ 0#64
    · refine ⟨w, 5, by decide, (hx.trans stBr).trans stA, by rw [wp, if_pos h0],
        (wr .x2 (by decide)).trans v2,
        by change 9#64 = _; simp [rowC5, he, h0],
        by rw [wr .x30 (by decide), vr .x30 (by decide), x30, rowC2, if_pos he],
        fun reg hreg => by
          have h2 : reg ≠ .x2 := fun e => hreg (by simp [e])
          have h26 : reg ≠ .x26 := fun e => hreg (by simp [e])
          have h30 : reg ≠ .x30 := fun e => hreg (by simp [e])
          exact (wr reg h26).trans ((vr reg h2).trans (rxne reg h30)), mx⟩
    · have wp1 : w.pc = R + 136#64 := by rw [wp, if_neg h0]
      have stB := symRun_psteps_reloc symRowR1b (by decide) (CodeAt.sub hcode 34 2 (by decide))
        (hP_sub (k := 34) (m := 2) hP (by decide)) w wp1 trivial
      let u := symRowR1b.res.st.toState w (symRowR1b.res.pc.eval w + (R + 136#64 - 0x1000#64))
      have ur : ∀ reg, reg ≠ .x26 → u.getReg reg = w.getReg reg := fun reg hne =>
        SymState.regsPreserved (clob := [.x26]) (by decide) w _ reg (by simpa using hne)
      refine ⟨u, 7, le_rfl, ((hx.trans stBr).trans stA).trans stB,
        by change 4112#64 + (R + 136#64 - 0x1000#64) = _; exact pc_reloc R 4112#64 136#64 152#64 (by decide),
        (ur .x2 (by decide)).trans ((wr .x2 (by decide)).trans v2),
        by change w.getReg .x26 + 13#64 = _; change (9#64 : Word) + 13#64 = _; simp [rowC5, he, h0],
        by rw [ur .x30 (by decide), wr .x30 (by decide), vr .x30 (by decide), x30, rowC2, if_pos he],
        fun reg hreg => by
          have h2 : reg ≠ .x2 := fun e => hreg (by simp [e])
          have h26 : reg ≠ .x26 := fun e => hreg (by simp [e])
          have h30 : reg ≠ .x30 := fun e => hreg (by simp [e])
          exact (ur reg h26).trans ((wr reg h26).trans ((vr reg h2).trans (rxne reg h30))), mx⟩
  · have vp1 : v.pc = R + 144#64 := by rw [vp, if_neg he]
    have stG := symRun_psteps_reloc symRowGt1 (by decide) (CodeAt.sub hcode 36 2 (by decide))
      (hP_sub (k := 36) (m := 2) hP (by decide)) v vp1 trivial
    let u := symRowGt1.res.st.toState v (symRowGt1.res.pc.eval v + (R + 144#64 - 0x1000#64))
    have ur : ∀ reg, reg ∉ [Reg.x26, .x30] → u.getReg reg = v.getReg reg :=
      SymState.regsPreserved (clob := [.x26, .x30]) (by decide) v _
    refine ⟨u, 5, by decide, (hx.trans stBr).trans stG,
      by change 4104#64 + (R + 144#64 - 0x1000#64) = _; exact pc_reloc R 4104#64 144#64 152#64 (by decide),
      (ur .x2 (by decide)).trans v2,
      by change v.getReg .x30 &&& 15#64 = _; rw [vr .x30 (by decide), x30, rowC5, if_neg he],
      by change v.getReg .x30 >>> 4 = _; rw [vr .x30 (by decide), x30, rowC2, if_neg he],
      fun reg hreg => by
        have h2 : reg ≠ .x2 := fun e => hreg (by simp [e])
        have h30 : reg ≠ .x30 := fun e => hreg (by simp [e])
        exact (ur reg (fun h => hreg (by simp at h ⊢; tauto))).trans ((vr reg h2).trans (rxne reg h30)), mx⟩

set_option maxHeartbeats 1600000 in
private theorem row_step {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 116#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t r))
    (htp : s.getReg .x4 = 0x1000000#64)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * r))
    (hs0 : s.getReg .x8 = 0xffe4f0#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (7 - t))
    (ha1 : s.getReg .x11 = 1#64)
    (ha7 : s.getReg .x17 = 0x10000#64)
    (hs2 : s.getReg .x18 = treeHasOff t)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (treeTid t))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (treeTrail t))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (treeTid t) >>> 2)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (treeH t))
    (hs7 : s.getReg .x23 = (rowState t (r - 1)).1)
    (hs8 : s.getReg .x24 = (rowState t (r - 1)).2)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r)
    (hdata : LebAt s) :
    ∃ u k cyc, k ≤ 75 ∧ cyc ≤ 80 ∧ PSteps img P s k cyc u ∧
      u.pc = (if r < treeH t then R + 116#64 else R + 352#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t (r + 1)) ∧
      u.getReg .x4 = 0x1000000#64 ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * (r + 1)) ∧
      u.getReg .x8 = 0xffe4f0#64 ∧
      u.getReg .x9 = BitVec.ofNat 64 (7 - t) ∧
      u.getReg .x11 = 1#64 ∧
      u.getReg .x17 = 0x10000#64 ∧
      u.getReg .x18 = treeHasOff t ∧
      u.getReg .x19 = BitVec.ofNat 64 (treeTid t) ∧
      u.getReg .x20 = BitVec.ofNat 64 (treeTrail t) ∧
      u.getReg .x21 = BitVec.ofNat 64 (treeTid t) >>> 2 ∧
      u.getReg .x22 = BitVec.ofNat 64 (treeH t) ∧
      u.getReg .x23 = (rowState t r).1 ∧
      u.getReg .x24 = (rowState t r).2 ∧
      u.getReg .x25 = BitVec.ofNat 64 (r + 1) ∧
      (∀ j < 8, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * r + 8 * j)) = (rowWords t r).getD j 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 8 * treeWOff t + 64 * r ∨ 0xffe7f0 + 8 * treeWOff t + 64 * (r + 1) ≤ a.toNat →
        u.getMem a = s.getMem a) := by
  obtain ⟨hH1, hH10, ho_step, ho_le, ho_even, hwo_step, hwo_le, hmp2_lo, hmp2_hi, hmp3_lo, hmp3_hi⟩ := treeParam_ok t ht
  set off := rowOff t r
  set rowA := 0xffe7f0 + 8 * treeWOff t + 64 * r
  have hrow_hi : rowA + 64 ≤ 0xfff970 := by omega
  set cur0 := (rowState t (r - 1)).1
  set cur7 := (rowState t (r - 1)).2
  set c5w := rowC5 t off (r = 1)
  set c2w := rowC2 off (r = 1)
  set tidw : Word := BitVec.ofNat 64 (treeTid t)
  set isFts : Word := tidw >>> 2
  set c1w : Word := if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  set sh : Word := c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := cur0 + sh
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set cur7' : Word := if r = 1 then cur7 + dw else cur7 + dw + dw
  set diff : Word := BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r
  set c6w : Word :=
    if isFts = 0#64 then
      let d' := if diff = 0#64 then diff else diff + 0xffffffffffffffff#64
      (((d' <<< 28) + (tidw <<< 12)) + 0x200#64) - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
    else
      let d2 := diff + 0xfffffffffffffffe#64
      if BitVec.slt 0#64 d2 = false then ((0#64 - d2) <<< 28) + 0x500#64
      else (((d2 + 0xffffffffffffffff#64) <<< 28) + 0x600#64) - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  obtain ⟨s1, k1, hk1, st1, p1, s1_2, s1_26, s1_30, s1_reg, s1_mem⟩ :=
    row_load hcode hP t r ht hr1 hrH s hpc hsp ha1 hs2 hs9 hdata
  -- Step 1: c1 (`[38..42)`, `R + 152 -> R + 168`)
  have stR1 := symRun_psteps_reloc symR1 (by decide) (CodeAt.sub hcode 38 3 (by decide))
    (hP_sub (k := 38) (m := 3) hP (by decide)) s1 p1 trivial
  set u1 := symR1.res.st.toState s1 (symR1.res.pc.eval s1 + (R + 152#64 - 0x1000#64)) with hu1
  have r1p : ∀ reg, reg ≠ .x5 → u1.getReg reg = s1.getReg reg := fun reg hne =>
    SymState.regsPreserved (clob := [.x5]) (by decide) s1 _ reg (by simpa using hne)
  have u1_5 : u1.getReg .x5 = c2w * 48#64 := by
    rw [hu1, SymState.toState_getReg]; simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, s1_30, c2w, off]
  have u1_pc : u1.pc = if r ≠ treeH t then R + 168#64 else R + 164#64 := by
    have raw : u1.pc = (if s1.getReg .x25 != s1.getReg .x22 then 4112#64 else 4108#64) + (R + 152#64 - 0x1000#64) := rfl
    rw [raw, s1_reg .x25 (by decide), s1_reg .x22 (by decide), hs9, hs6]
    by_cases hl : r = treeH t
    · subst hl; simp [pc_reloc R 4108#64 152#64 164#64 (by decide)]
    · rw [bne_iff_ne.mpr (ofNat_ne hl (by omega) (by omega))]; simp [hl, pc_reloc R 4112#64 152#64 168#64 (by decide)]
  have h2_ex : ∃ s2 k2 cyc2, k2 ≤ 12 ∧ cyc2 ≤ 16 ∧ PSteps img P s k2 cyc2 s2 ∧
      s2.pc = R + 168#64 ∧ s2.getReg .x5 = c1w ∧
      (∀ reg, reg ≠ .x5 → s2.getReg reg = s1.getReg reg) ∧ (∀ a, s2.getMem a = s.getMem a) := by
    by_cases hl : r = treeH t
    · have p1' : u1.pc = R + 164#64 := by rw [u1_pc, if_neg (by simp [hl])]
      have stL := symRun_psteps_reloc symLast (by decide) (CodeAt.sub hcode 41 1 (by decide))
        (hP_sub (k := 41) (m := 1) hP (by decide)) u1 p1' trivial
      set s2 := symLast.res.st.toState u1 (symLast.res.pc.eval u1 + (R + 164#64 - 0x1000#64)) with hs2_d
      refine ⟨s2, _, _, by simp [symR1.res, symLast.res]; omega, by simp [symR1.res, symLast.res]; omega,
        (st1.trans stR1).trans stL,
        by change 4100#64 + (R + 164#64 - 0x1000#64) = _; exact pc_reloc R 4100#64 164#64 168#64 (by decide),
        by rw [hs2_d, SymState.toState_getReg]; simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, u1_5, c1w, if_pos hl]; rfl,
        fun reg hne => (SymState.regsPreserved (clob := [.x5]) (by decide) u1 _ reg (by simpa using hne)).trans (r1p reg hne), s1_mem⟩
    · exact ⟨u1, _, _, by simp [symR1.res]; omega, by simp [symR1.res]; omega, st1.trans stR1,
        by rw [u1_pc, if_pos hl], by dsimp only [c1w]; rw [u1_5, if_neg hl], r1p, s1_mem⟩
  obtain ⟨s2, k2, cyc2, hk2, hc2, st2, p2, s2_5, s2_ne, s2_mem⟩ := h2_ex
  -- Step 2: c0, cur0', c3, d, c4, c7, cur7' (`[42..57)`, `R + 168 -> R + 228`)
  have stR2 := symRun_psteps_reloc symR2 (by decide) (CodeAt.sub hcode 42 12 (by decide))
    (hP_sub (k := 42) (m := 12) hP (by decide)) s2 p2 trivial
  set u2 := symR2.res.st.toState s2 (symR2.res.pc.eval s2 + (R + 168#64 - 0x1000#64)) with hu2
  have u2p : ∀ reg, reg ∉ [Reg.x7, .x10, .x12, .x13, .x14, .x15, .x23, .x24] → u2.getReg reg = s2.getReg reg :=
    SymState.regsPreserved (clob := [.x7, .x10, .x12, .x13, .x14, .x15, .x23, .x24]) (by decide) s2 _
  have s2_11 : s2.getReg .x11 = 1#64 := (s2_ne .x11 (by decide)).trans ((s1_reg .x11 (by decide)).trans ha1)
  have s2_23 : s2.getReg .x23 = cur0 := (s2_ne .x23 (by decide)).trans ((s1_reg .x23 (by decide)).trans hs7)
  have s2_24 : s2.getReg .x24 = cur7 := (s2_ne .x24 (by decide)).trans ((s1_reg .x24 (by decide)).trans hs8)
  have s2_25 : s2.getReg .x25 = BitVec.ofNat 64 r := (s2_ne .x25 (by decide)).trans ((s1_reg .x25 (by decide)).trans hs9)
  have s2_26 : s2.getReg .x26 = c5w := (s2_ne .x26 (by decide)).trans s1_26
  have u2_10 : u2.getReg .x10 = c0w := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_23, s2_5, s2_25, c0w, sh]
  have u2_23 : u2.getReg .x23 = cur0' := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_23, s2_5, s2_25, cur0', sh]
  have u2_12 : u2.getReg .x12 = c3w := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_11, s2_26, c3w]
  have u2_13 : u2.getReg .x13 = dw := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_11, s2_26, s2_25, dw]
  have u2_14 : u2.getReg .x14 = c4w := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_24, s2_11, s2_26, s2_25, c4w, dw]
  have u2_15 : u2.getReg .x15 = cur7 := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_24]
  have u2_24 : u2.getReg .x24 = cur7 + dw := by
    rw [hu2, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, s2_24, s2_11, s2_26, s2_25, dw]
  have u2_pc : u2.pc = if r = 1 then R + 224#64 else R + 216#64 := by
    have raw : u2.pc = (if s2.getReg .x25 == s2.getReg .x11 then 4152#64 else 4144#64) + (R + 168#64 - 0x1000#64) := rfl
    rw [raw, s2_25, s2_11]
    by_cases h1 : r = 1
    · subst h1; simp [pc_reloc R 4152#64 168#64 224#64 (by decide)]
    · rw [beq_false_of_ne (ofNat_ne h1 (by omega) (by decide))]; simp [h1, pc_reloc R 4144#64 168#64 216#64 (by decide)]
  have h3_ex : ∃ s3 k3 cyc3, k3 ≤ 28 ∧ cyc3 ≤ 32 ∧ PSteps img P s k3 cyc3 s3 ∧
      s3.pc = R + 228#64 ∧ s3.getReg .x15 = c7w ∧ s3.getReg .x24 = cur7' ∧
      (∀ reg, reg ∉ [Reg.x15, .x24] → s3.getReg reg = u2.getReg reg) ∧ (∀ a, s3.getMem a = s.getMem a) := by
    by_cases h1 : r = 1
    · have p2' : u2.pc = R + 224#64 := by rw [u2_pc, if_pos h1]
      have stE := symRun_psteps_reloc symReq1 (by decide) (CodeAt.sub hcode 56 1 (by decide))
        (hP_sub (k := 56) (m := 1) hP (by decide)) u2 p2' trivial
      set s3 := symReq1.res.st.toState u2 (symReq1.res.pc.eval u2 + (R + 224#64 - 0x1000#64)) with hs3_d
      refine ⟨s3, _, _, by simp [symR2.res, symReq1.res]; omega, by simp [symR2.res, symReq1.res]; omega,
        (st2.trans stR2).trans stE,
        by change 4100#64 + (R + 224#64 - 0x1000#64) = _; exact pc_reloc R 4100#64 224#64 228#64 (by decide),
        by rw [hs3_d, SymState.toState_getReg]; simp only [symReq1.res, RegFile.get, E.eval, BinOp.eval, u2_14, c7w, if_pos h1],
        by dsimp only [cur7']; rw [SymState.regsPreserved (clob := [.x15]) (by decide) u2 _ .x24 (by decide), u2_24, if_pos h1],
        fun reg hne => SymState.regsPreserved (clob := [.x15]) (by decide) u2 _ reg (by intro hm; apply hne; simp at hm ⊢; left; exact hm), s2_mem⟩
    · have p2' : u2.pc = R + 216#64 := by rw [u2_pc, if_neg h1]
      have stG := symRun_psteps_reloc symRgt1 (by decide) (CodeAt.sub hcode 54 2 (by decide))
        (hP_sub (k := 54) (m := 2) hP (by decide)) u2 p2' trivial
      set s3 := symRgt1.res.st.toState u2 (symRgt1.res.pc.eval u2 + (R + 216#64 - 0x1000#64)) with hs3_d
      refine ⟨s3, _, _, by simp [symR2.res, symRgt1.res]; omega, by simp [symR2.res, symRgt1.res]; omega,
        (st2.trans stR2).trans stG,
        by change 4108#64 + (R + 216#64 - 0x1000#64) = _; exact pc_reloc R 4108#64 216#64 228#64 (by decide),
        by dsimp only [c7w]; rw [SymState.regsPreserved (clob := [.x24]) (by decide) u2 _ .x15 (by decide), u2_15, if_neg h1],
        by rw [hs3_d, SymState.toState_getReg]; simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, u2_24, u2_13, cur7', if_neg h1],
        fun reg hne => SymState.regsPreserved (clob := [.x24]) (by decide) u2 _ reg (by intro hm; apply hne; simp at hm ⊢; right; exact hm), s2_mem⟩
  obtain ⟨s3, k3, cyc3, hk3, hc3, st3, p3, s3_15, s3_24, s3_ne, s3_mem⟩ := h3_ex
  -- Helper: recover any non-clobbered register at s3
  have s3_orig : ∀ reg, reg ∉ [Reg.x2, .x5, .x7, .x10, .x12, .x13, .x14, .x15, .x23, .x24, .x26, .x30] → s3.getReg reg = s.getReg reg := fun reg hr => by
    rw [s3_ne reg (fun h => hr (by simp at h ⊢; tauto)), u2p reg (fun h => hr (by simp at h ⊢; tauto)),
      s2_ne reg (fun h => hr (by simp at h ⊢; tauto)), s1_reg reg (fun h => hr (by simp at h ⊢; tauto))]
  -- Step 3: c6 (`[57..77)`, `R + 228 -> R + 308`)
  have stC6 := symRun_psteps_reloc symC6Br (by decide) (CodeAt.sub hcode 57 2 (by decide))
    (hP_sub (k := 57) (m := 2) hP (by decide)) s3 p3 trivial
  set v0 := symC6Br.res.st.toState s3 (symC6Br.res.pc.eval s3 + (R + 228#64 - 0x1000#64)) with hv0
  have v0p : ∀ reg, reg ≠ .x7 → v0.getReg reg = s3.getReg reg := fun reg hne =>
    SymState.regsPreserved (clob := [.x7]) (by decide) s3 _ reg (by simpa using hne)
  have v0_7 : v0.getReg .x7 = diff := by
    rw [hv0, SymState.toState_getReg]; simp only [symC6Br.res, RegFile.get, E.eval, BinOp.eval,
      s3_orig .x22 (by decide), s3_orig .x25 (by decide), hs6, hs9, diff]
  have v0_pc : v0.pc = if isFts = 0#64 then R + 236#64 else R + 264#64 := by
    have raw : v0.pc = (if s3.getReg .x21 != 0#64 then 4132#64 else 4104#64) + (R + 228#64 - 0x1000#64) := rfl
    rw [raw, s3_orig .x21 (by decide), hs5]
    by_cases h0 : isFts = 0#64
    · simp [h0, pc_reloc R 4104#64 228#64 236#64 (by decide)]
    · rw [bne_iff_ne.mpr h0]; simp [h0, pc_reloc R 4132#64 228#64 264#64 (by decide)]
  have h4_ex : ∃ s4 k4 cyc4, k4 ≤ 55 ∧ cyc4 ≤ 60 ∧ PSteps img P s k4 cyc4 s4 ∧
      s4.pc = R + 308#64 ∧ s4.getReg .x16 = c6w ∧
      (∀ reg, reg ∉ [Reg.x7, .x16] → s4.getReg reg = s3.getReg reg) ∧ (∀ a, s4.getMem a = s.getMem a) := by
    have doSub : ∀ (w : MachineState) (kw cw : Nat) (val : Word),
        kw ≤ 45 → cw ≤ 50 → PSteps img P s kw cw w → w.pc = R + 284#64 →
        w.getReg .x16 = val → val - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64)) = c6w →
        (∀ reg, reg ∉ [Reg.x7, .x16] → w.getReg reg = s3.getReg reg) → (∀ a, w.getMem a = s.getMem a) →
        ∃ s4 k4 cyc4, k4 ≤ 55 ∧ cyc4 ≤ 60 ∧ PSteps img P s k4 cyc4 s4 ∧
          s4.pc = R + 308#64 ∧ s4.getReg .x16 = c6w ∧
          (∀ reg, reg ∉ [Reg.x7, .x16] → s4.getReg reg = s3.getReg reg) ∧ (∀ a, s4.getMem a = s.getMem a) := by
      intro w kw cw val hkw hcw stw pw w16 hval wr wm
      have stS := symRun_psteps_reloc symC6Sub (by decide) (CodeAt.sub hcode 71 3 (by decide))
        (hP_sub (k := 71) (m := 3) hP (by decide)) w pw trivial
      set s4 := symC6Sub.res.st.toState w (symC6Sub.res.pc.eval w + (R + 284#64 - 0x1000#64)) with hs4_d
      refine ⟨s4, _, _, by simp [symC6Sub.res]; omega, by simp [symC6Sub.res]; omega, stw.trans stS,
        by change 4120#64 + (R + 284#64 - 0x1000#64) = _; exact pc_reloc R 4120#64 284#64 308#64 (by decide),
        ?_, fun reg hreg => (SymState.regsPreserved (clob := [.x7, .x16]) (by decide) w _ reg hreg).trans (wr reg hreg), wm⟩
      rw [hs4_d, SymState.toState_getReg]
      simp only [symC6Sub.res, RegFile.get, E.eval, BinOp.eval, w16, wr .x17 (by decide), wr .x25 (by decide),
        s3_orig .x17 (by decide), s3_orig .x25 (by decide), ha7, hs9]
      exact hval
    by_cases h0 : isFts = 0#64
    · have pv0 : v0.pc = R + 236#64 := by rw [v0_pc, if_pos h0]
      have stHc := symRun_psteps_reloc symC6HtChk (by decide) (CodeAt.sub hcode 59 1 (by decide))
        (hP_sub (k := 59) (m := 1) hP (by decide)) v0 pv0 trivial
      set v1 := symC6HtChk.res.st.toState v0 (symC6HtChk.res.pc.eval v0 + (R + 236#64 - 0x1000#64)) with hv1
      have v1r : ∀ reg, v1.getReg reg = v0.getReg reg := fun reg => SymState.regsPreserved (clob := []) (by decide) v0 _ reg (by simp)
      have v1_pc : v1.pc = if diff = 0#64 then R + 244#64 else R + 240#64 := by
        have raw : v1.pc = (if v0.getReg .x7 == 0#64 then 4104#64 else 4100#64) + (R + 236#64 - 0x1000#64) := rfl
        rw [raw, v0_7]
        by_cases hd0 : diff = 0#64
        · simp [hd0, pc_reloc R 4104#64 236#64 244#64 (by decide)]
        · rw [beq_false_of_ne hd0]; simp [hd0, pc_reloc R 4100#64 236#64 240#64 (by decide)]
      have hHt2 : ∃ v2 kV cV, kV ≤ 35 ∧ cV ≤ 40 ∧ PSteps img P s kV cV v2 ∧
          v2.pc = R + 244#64 ∧ v2.getReg .x7 = (if diff = 0#64 then diff else diff + 0xffffffffffffffff#64) ∧
          (∀ reg, reg ≠ .x7 → v2.getReg reg = s3.getReg reg) ∧ (∀ a, v2.getMem a = s.getMem a) := by
        by_cases hd0 : diff = 0#64
        · exact ⟨v1, _, _, by simp [symC6Br.res, symC6HtChk.res]; omega, by simp [symC6Br.res, symC6HtChk.res]; omega,
            (st3.trans stC6).trans stHc, by rw [v1_pc, if_pos hd0], by rw [v1r .x7, v0_7, if_pos hd0],
            fun reg hne => (v1r reg).trans (v0p reg hne), s3_mem⟩
        · have pv1 : v1.pc = R + 240#64 := by rw [v1_pc, if_neg hd0]
          have stHd := symRun_psteps_reloc symC6HtDec (by decide) (CodeAt.sub hcode 60 1 (by decide))
            (hP_sub (k := 60) (m := 1) hP (by decide)) v1 pv1 trivial
          set v2 := symC6HtDec.res.st.toState v1 (symC6HtDec.res.pc.eval v1 + (R + 240#64 - 0x1000#64)) with hv2
          refine ⟨v2, _, _, by simp [symC6Br.res, symC6HtChk.res, symC6HtDec.res]; omega,
            by simp [symC6Br.res, symC6HtChk.res, symC6HtDec.res]; omega, ((st3.trans stC6).trans stHc).trans stHd,
            by change 4100#64 + (R + 240#64 - 0x1000#64) = _; exact pc_reloc R 4100#64 240#64 244#64 (by decide),
            by rw [hv2, SymState.toState_getReg]; simp only [symC6HtDec.res, RegFile.get, E.eval, BinOp.eval, v1r .x7, v0_7, if_neg hd0],
            fun reg hne => (SymState.regsPreserved (clob := [.x7]) (by decide) v1 _ reg (by simpa using hne)).trans ((v1r reg).trans (v0p reg hne)), s3_mem⟩
      obtain ⟨v2, kV, cV, hkV, hcV, stV, pv2, v2_7, v2_ne, v2_mem⟩ := hHt2
      have stHe := symRun_psteps_reloc symC6HtEnd (by decide) (CodeAt.sub hcode 61 5 (by decide))
        (hP_sub (k := 61) (m := 5) hP (by decide)) v2 pv2 trivial
      set w := symC6HtEnd.res.st.toState v2 (symC6HtEnd.res.pc.eval v2 + (R + 244#64 - 0x1000#64)) with hw_d
      refine doSub w _ _ _ (by simp [symC6HtEnd.res]; omega) (by simp [symC6HtEnd.res]; omega) (stV.trans stHe)
        (by change 4136#64 + (R + 244#64 - 0x1000#64) = _; exact pc_reloc R 4136#64 244#64 284#64 (by decide))
        rfl ?_ (fun reg hreg => (SymState.regsPreserved (clob := [.x7, .x16]) (by decide) v2 _ reg hreg).trans (v2_ne reg (fun h => hreg (by simp [h])))) v2_mem
      rw [hw_d, SymState.toState_getReg]
      simp only [symC6HtEnd.res, RegFile.get, E.eval, BinOp.eval, v2_7, v2_ne .x19 (by decide), s3_orig .x19 (by decide), hs3, c6w, if_pos h0]; rfl
    · have pv0 : v0.pc = R + 264#64 := by rw [v0_pc, if_neg h0]
      have stFb := symRun_psteps_reloc symC6FtsBr (by decide) (CodeAt.sub hcode 66 2 (by decide))
        (hP_sub (k := 66) (m := 2) hP (by decide)) v0 pv0 trivial
      set v1 := symC6FtsBr.res.st.toState v0 (symC6FtsBr.res.pc.eval v0 + (R + 264#64 - 0x1000#64)) with hv1
      have v1p : ∀ reg, reg ≠ .x7 → v1.getReg reg = s3.getReg reg := fun reg hne =>
        (SymState.regsPreserved (clob := [.x7]) (by decide) v0 _ reg (by simpa using hne)).trans (v0p reg hne)
      have v1_7 : v1.getReg .x7 = diff + 0xfffffffffffffffe#64 := by
        rw [hv1, SymState.toState_getReg]; simp only [symC6FtsBr.res, RegFile.get, E.eval, BinOp.eval, v0_7]
      have v1_pc : v1.pc = if BitVec.slt 0#64 (diff + 0xfffffffffffffffe#64) = false then R + 296#64 else R + 272#64 := by
        have raw : v1.pc = (if (!BitVec.slt 0#64 (v0.getReg .x7 + 0xfffffffffffffffe#64)) = true then 4128#64 else 4104#64) +
            (R + 264#64 - 0x1000#64) := rfl
        rw [raw, v0_7]
        by_cases hge : BitVec.slt 0#64 (diff + 0xfffffffffffffffe#64) = false
        · simp [hge, pc_reloc R 4128#64 264#64 296#64 (by decide)]
        · have hge' : BitVec.slt 0#64 (diff + 0xfffffffffffffffe#64) = true := by cases h : BitVec.slt 0#64 (diff + 0xfffffffffffffffe#64) <;> simp_all
          simp [hge', pc_reloc R 4104#64 264#64 272#64 (by decide)]
      by_cases hge : BitVec.slt 0#64 (diff + 0xfffffffffffffffe#64) = false
      · have pv1 : v1.pc = R + 296#64 := by rw [v1_pc, if_pos hge]
        have stFhi := symRun_psteps_reloc symC6Fhi (by decide) (CodeAt.sub hcode 74 3 (by decide))
          (hP_sub (k := 74) (m := 3) hP (by decide)) v1 pv1 trivial
        set s4 := symC6Fhi.res.st.toState v1 (symC6Fhi.res.pc.eval v1 + (R + 296#64 - 0x1000#64)) with hs4_d
        refine ⟨s4, _, _, by simp [symC6Br.res, symC6FtsBr.res, symC6Fhi.res]; omega,
          by simp [symC6Br.res, symC6FtsBr.res, symC6Fhi.res]; omega, ((st3.trans stC6).trans stFb).trans stFhi,
          by change 4108#64 + (R + 296#64 - 0x1000#64) = _; exact pc_reloc R 4108#64 296#64 308#64 (by decide),
          ?_, fun reg hreg => (SymState.regsPreserved (clob := [.x7, .x16]) (by decide) v1 _ reg hreg).trans (v1p reg (fun h => hreg (by simp [h]))), s3_mem⟩
        rw [hs4_d, SymState.toState_getReg]
        simp only [symC6Fhi.res, RegFile.get, E.eval, BinOp.eval, v1_7, c6w, if_neg h0, if_pos hge]; rfl
      · have pv1 : v1.pc = R + 272#64 := by rw [v1_pc, if_neg hge]
        have stFlo := symRun_psteps_reloc symC6FtsLo (by decide) (CodeAt.sub hcode 68 3 (by decide))
          (hP_sub (k := 68) (m := 3) hP (by decide)) v1 pv1 trivial
        set w := symC6FtsLo.res.st.toState v1 (symC6FtsLo.res.pc.eval v1 + (R + 272#64 - 0x1000#64)) with hw_d
        refine doSub w _ _ _ (by simp [symC6Br.res, symC6FtsBr.res, symC6FtsLo.res]; omega)
          (by simp [symC6Br.res, symC6FtsBr.res, symC6FtsLo.res]; omega) (((st3.trans stC6).trans stFb).trans stFlo)
          (by change 4108#64 + (R + 272#64 - 0x1000#64) = _; exact pc_reloc R 4108#64 272#64 284#64 (by decide))
          rfl ?_ (fun reg hreg => (SymState.regsPreserved (clob := [.x7, .x16]) (by decide) v1 _ reg hreg).trans (v1p reg (fun h => hreg (by simp [h])))) s3_mem
        rw [hw_d, SymState.toState_getReg]
        simp only [symC6FtsLo.res, RegFile.get, E.eval, BinOp.eval, v1_7, c6w, if_neg h0, if_neg hge]; rfl
  obtain ⟨s4, k4, cyc4, hk4, hc4, st4, p4, s4_16, s4_ne, s4_mem⟩ := h4_ex
  -- Step 4: Store 8 dwords & increment (`[77..88)`, `R + 308 -> R + 116 / R + 352`)
  have s4_6 : s4.getReg .x6 = BitVec.ofNat 64 rowA := (s4_ne .x6 (by decide)).trans ((s3_orig .x6 (by decide)).trans ht1)
  have hobl : symStore.res.obligsSafe s4 := by
    simp only [Result.obligsSafe, symStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, s4_6, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · (try rw [show BitVec.ofNat 64 rowA + _ = BitVec.ofNat 64 _ from bv_ofNat_add _ _])
      exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  have stSt := symRun_psteps_reloc symStore (by decide) (CodeAt.sub hcode 77 11 (by decide))
    (hP_sub (k := 77) (m := 11) hP (by decide)) s4 p4 hobl
  set u := symStore.res.st.toState s4 (symStore.res.pc.eval s4 + (R + 308#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x6, .x25] → u.getReg reg = s4.getReg reg :=
    SymState.regsPreserved (clob := [.x6, .x25]) (by decide) s4 _
  have hrow_eq : [c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w] = rowWords t r := by
    unfold rowWords genRow; simp only [c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w, sh, dw, diff, tidw, isFts, cur0, cur7, off]
  have hstate_eq : (cur0', cur7') = rowState t r := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr', rowState]
    simp only [genRow, cur0', cur7', cur0, cur7, c1w, c2w, c5w, sh, dw, off, ← hr']
  refine ⟨u, _, _, by simp [symStore.res]; omega, by simp [symStore.res]; omega, st4.trans stSt, ?_,
    (up .x2 (by decide)).trans ((s4_ne .x2 (by decide)).trans ((s3_ne .x2 (by decide)).trans ((u2p .x2 (by decide)).trans ((s2_ne .x2 (by decide)).trans s1_2)))),
    (up .x4 (by decide)).trans ((s4_ne .x4 (by decide)).trans ((s3_orig .x4 (by decide)).trans htp)),
    by rw [hu, SymState.toState_getReg]; simp only [symStore.res, RegFile.get, E.eval, BinOp.eval, s4_6, bv_ofNat_add]; congr 1,
    (up .x8 (by decide)).trans ((s4_ne .x8 (by decide)).trans ((s3_orig .x8 (by decide)).trans hs0)),
    (up .x9 (by decide)).trans ((s4_ne .x9 (by decide)).trans ((s3_orig .x9 (by decide)).trans hs1)),
    (up .x11 (by decide)).trans ((s4_ne .x11 (by decide)).trans ((s3_orig .x11 (by decide)).trans ha1)),
    (up .x17 (by decide)).trans ((s4_ne .x17 (by decide)).trans ((s3_orig .x17 (by decide)).trans ha7)),
    (up .x18 (by decide)).trans ((s4_ne .x18 (by decide)).trans ((s3_orig .x18 (by decide)).trans hs2)),
    (up .x19 (by decide)).trans ((s4_ne .x19 (by decide)).trans ((s3_orig .x19 (by decide)).trans hs3)),
    (up .x20 (by decide)).trans ((s4_ne .x20 (by decide)).trans ((s3_orig .x20 (by decide)).trans hs4)),
    (up .x21 (by decide)).trans ((s4_ne .x21 (by decide)).trans ((s3_orig .x21 (by decide)).trans hs5)),
    (up .x22 (by decide)).trans ((s4_ne .x22 (by decide)).trans ((s3_orig .x22 (by decide)).trans hs6)),
    by rw [up .x23 (by decide), s4_ne .x23 (by decide), s3_ne .x23 (by decide), u2_23, ← hstate_eq],
    by rw [up .x24 (by decide), s4_ne .x24 (by decide), s3_24, ← hstate_eq],
    by rw [hu, SymState.toState_getReg]; simp only [symStore.res, RegFile.get, E.eval, BinOp.eval, s4_ne .x25 (by decide), s3_orig .x25 (by decide), hs9, bv_ofNat_add],
    ?_, ?_⟩
  · have raw : u.pc = (if (!BitVec.slt (s4.getReg .x22) (s4.getReg .x25 + 1#64)) = true then 3904#64 else 4140#64) +
        (R + 308#64 - 0x1000#64) := rfl
    rw [raw, s4_ne .x22 (by decide), s4_ne .x25 (by decide), s3_orig .x22 (by decide), s3_orig .x25 (by decide),
      hs6, hs9, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, slt_small (treeH t) (by omega) (r + 1) (by omega)]
    by_cases hc : r < treeH t
    · have hnot : ¬ (treeH t < r + 1) := by omega
      simp [hc, hnot, pc_reloc R 3904#64 308#64 116#64 (by decide)]
    · have hlt : treeH t < r + 1 := by omega
      simp [hc, hlt, pc_reloc R 4140#64 308#64 352#64 (by decide)]
  · intro j hj
    rw [hu, SymState.toState_getMem, ← hrow_eq]
    simp only [symStore.res, memEval, Addr.eval, E.eval, s4_6, BitVec.add_zero,
      s4_ne .x10 (by decide), s3_ne .x10 (by decide), u2_10,
      s4_ne .x5 (by decide), s3_ne .x5 (by decide), u2p .x5 (by decide), s2_5,
      s4_ne .x30 (by decide), s3_ne .x30 (by decide), u2p .x30 (by decide), s2_ne .x30 (by decide), s1_30,
      s4_ne .x12 (by decide), s3_ne .x12 (by decide), u2_12,
      s4_ne .x14 (by decide), s3_ne .x14 (by decide), u2_14,
      s4_ne .x26 (by decide), s3_ne .x26 (by decide), u2p .x26 (by decide), s2_ne .x26 (by decide), s1_26,
      s4_16, s4_ne .x15 (by decide), s3_15]
    have hadd : ∀ c, BitVec.ofNat 64 rowA + BitVec.ofNat 64 c = BitVec.ofNat 64 (rowA + c) := fun c => bv_ofNat_add _ _
    simp only [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
      show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl,
      show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, hadd]
    have hneq : ∀ c₁ c₂, c₁ < 64 → c₂ < 64 → c₁ ≠ c₂ → BitVec.ofNat 64 (rowA + c₁) ≠ BitVec.ofNat 64 (rowA + c₂) :=
      fun c₁ c₂ h1 h2 h => ofNat_ne (by omega) (by omega) (by omega)
    have hneq0 : ∀ c, 0 < c → c < 64 → BitVec.ofNat 64 (rowA + c) ≠ BitVec.ofNat 64 rowA :=
      fun c h1 h2 => ofNat_ne (by omega) (by omega) (by omega)
    have hneq0' : ∀ c, 0 < c → c < 64 → BitVec.ofNat 64 rowA ≠ BitVec.ofNat 64 (rowA + c) :=
      fun c h1 h2 => ofNat_ne (by omega) (by omega) (by omega)
    interval_cases j <;> simp [hneq, hneq0, hneq0', c5w, c2w, off, show rowA + 0 = rowA by omega]
  · intro a ha
    rw [hu, SymState.toState_getMem]
    simp only [symStore.res, memEval, Addr.eval, E.eval, s4_6, BitVec.add_zero]
    have hne : ∀ c < 64, a ≠ BitVec.ofNat 64 rowA + BitVec.ofNat 64 c := fun c hc h => by
      rw [h, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have hne0 : a ≠ BitVec.ofNat 64 rowA := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 56 (by decide)), if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)),
      if_neg (hne 32 (by decide)), if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)),
      if_neg (hne 8 (by decide)), if_neg hne0, s4_mem a]

private theorem row_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) :
    ∀ n r (s : MachineState), 1 ≤ r → r + n = treeH t → s.pc = R + 116#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + rowOff t r) →
      s.getReg .x4 = 0x1000000#64 →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * r) →
      s.getReg .x8 = 0xffe4f0#64 → s.getReg .x9 = BitVec.ofNat 64 (7 - t) →
      s.getReg .x11 = 1#64 → s.getReg .x17 = 0x10000#64 →
      s.getReg .x18 = treeHasOff t → s.getReg .x19 = BitVec.ofNat 64 (treeTid t) →
      s.getReg .x20 = BitVec.ofNat 64 (treeTrail t) →
      s.getReg .x21 = BitVec.ofNat 64 (treeTid t) >>> 2 →
      s.getReg .x22 = BitVec.ofNat 64 (treeH t) →
      s.getReg .x23 = (rowState t (r - 1)).1 → s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r → LebAt s →
      (∀ r' < r - 1, ∀ j < 8, s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 75 * (n + 1) ∧ cyc ≤ 80 * (n + 1) ∧ PSteps img P s k cyc u ∧
        u.pc = R + 352#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + treeOff (t + 1)) ∧
        u.getReg .x4 = 0x1000000#64 ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * (1 + treeH t)) ∧
        u.getReg .x8 = 0xffe4f0#64 ∧ u.getReg .x9 = BitVec.ofNat 64 (7 - t) ∧
        u.getReg .x11 = 1#64 ∧ u.getReg .x17 = 0x10000#64 ∧
        u.getReg .x20 = BitVec.ofNat 64 (treeTrail t) ∧
        (∀ r' < treeH t, ∀ j < 8, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 8 * treeWOff t + 64 * r ∨ 0xffe7f0 + 8 * treeWOff t + 64 * (1 + treeH t) ≤ a.toNat → u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  intro n
  induction n with
  | zero =>
    intro r s hr1 hrH hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hdata hprev
    obtain rfl : r = treeH t := by omega
    obtain ⟨u, k, cyc, hk, hc, st, upc, u2, u4, u6, u8, u9, u11, u17, _, _, u20, _, _, _, _, _, uw, um⟩ :=
      row_step hcode hP t (treeH t) ht hr1 le_rfl s hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hdata
    refine ⟨u, k, cyc, by omega, by omega, st, by rw [upc, if_neg (by omega)],
      by rw [u2]; congr 1; unfold rowOff; omega, u4, by rw [u6]; congr 1; omega, u8, u9, u11, u17, u20, ?_,
      fun a ha => um a (by omega)⟩
    intro r' hr' j hj
    by_cases he : r' + 1 = treeH t
    · rw [he]; exact uw j hj
    · rw [um _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hr1 hrH hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hdata hprev
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r2, r4, r6, r8, r9, r11, r17, r18, r19, r20, r21, r22, r23, r24, r25, w1, m1⟩ :=
      row_step hcode hP t r ht hr1 (by omega) s hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hdata
    have hprev1 : ∀ r' < r, ∀ j < 8, s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
      intro r' hr' j hj
      by_cases he : r' + 1 = r
      · rw [he]; exact w1 j hj
      · rw [m1 _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hprev r' (by omega) j hj
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u4, u6, u8, u9, u11, u17, u20, uw, um⟩ :=
      ih (r + 1) s1 (by omega) (by omega) (by rw [p1, if_pos (by omega)]) r2 r4 r6 r8 r9 r11 r17 r18 r19 r20 r21 r22
        (by simpa using r23) (by simpa using r24) r25
        (hdata.of_getMem_eq fun a ha => m1 a (Or.inr (by omega))) (by simpa using hprev1)
    exact ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u4, u6, u8, u9, u11, u17, u20, uw,
      fun a ha => (um a (by omega)).trans (m1 a (by omega))⟩

private theorem tree_step {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = R + 32#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + treeOff t))
    (htp0 : s.getReg .x4 = 0x1000000#64)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t))
    (hs0 : s.getReg .x8 = 0xffe4f0#64) (hs1 : s.getReg .x9 = BitVec.ofNat 64 (7 - t))
    (ha1 : s.getReg .x11 = 1#64) (ha7 : s.getReg .x17 = 0x10000#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 + 8 * treeWOff t ≤ a.toNat → a.toNat < 0xffe7f0 + 8 * treeWOff (t + 1) → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 800 ∧ cyc ≤ 850 ∧ PSteps img P s k cyc u ∧
      u.pc = (if t + 1 < 7 then R + 32#64 else R + 368#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + treeOff (t + 1)) ∧
      u.getReg .x4 = 0x1000000#64 ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff (t + 1)) ∧
      u.getReg .x8 = 0xffe4f0#64 ∧ u.getReg .x9 = BitVec.ofNat 64 (7 - (t + 1)) ∧
      u.getReg .x11 = 1#64 ∧ u.getReg .x17 = 0x10000#64 ∧
      (∀ i < treeWOff (t + 1) - treeWOff t, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t + 8 * i)) = msWordRaw (treeWOff t + i)) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 8 * treeWOff t ∨ 0xffe7f0 + 8 * treeWOff (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  obtain ⟨hH1, hH10, ho_step, ho_le, ho_even, hwo_step, hwo_le, hmp2_lo, hmp2_hi, hmp3_lo, hmp3_hi⟩ := treeParam_ok t ht
  set off := treeOff t
  set baseA := 0xffe7f0 + 8 * treeWOff t
  have hbase_hi : baseA + 8 * (treeWOff (t + 1) - treeWOff t) ≤ 0xfff970 := by omega
  obtain ⟨s1, st1, p1, s1_18, s1_ne, m1⟩ := lhu_step (img := img) (P := P) (rd := .x18) (rs1 := .x2) (off := 0#12)
    (A := 0xfffd72 + off) (by decide) (by rw [hpc]; exact hP 8 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 8 0x00015903#32 rfl s hpc]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) (by omega) (by omega)
  have p1' : s1.pc = R + 36#64 := p1.trans (by rw [hpc]; exact pc_add_const R 32#64 4#64 36#64 (by decide))
  obtain ⟨s2, st2, p2, s2_20, s2_ne, m2⟩ := lbu_step (img := img) (P := P) (rd := .x20) (rs1 := .x2) (off := 2#12)
    (A := 0xfffd72 + off + 2) (by decide) (by rw [p1']; exact hP 9 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 9 0x00214a03#32 rfl s1 p1']; rfl)
    (by rw [s1_ne .x2 (by decide), hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]) (by omega)
  have p2' : s2.pc = R + 40#64 := p2.trans (by rw [p1']; exact pc_add_const R 36#64 4#64 40#64 (by decide))
  obtain ⟨s3, st3, p3, s3_19, s3_ne, m3⟩ := lbu_step (img := img) (P := P) (rd := .x19) (rs1 := .x2) (off := 3#12)
    (A := 0xfffd72 + off + 3) (by decide) (by rw [p2']; exact hP 10 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 10 0x00314983#32 rfl s2 p2']; rfl)
    (by rw [s2_ne .x2 (by decide), s1_ne .x2 (by decide), hsp, show signExtend12 3#12 = 3#64 from rfl, bv_ofNat_add]) (by omega)
  have p3' : s3.pc = R + 44#64 := p3.trans (by rw [p2']; exact pc_add_const R 40#64 4#64 44#64 (by decide))
  have m3eq : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have s3_reg : ∀ reg, reg ∉ [Reg.x18, .x19, .x20] → s3.getReg reg = s.getReg reg := fun reg hr => by
    exact (s3_ne reg (fun h => hr (by simp [h]))).trans ((s2_ne reg (fun h => hr (by simp [h]))).trans (s1_ne reg (fun h => hr (by simp [h]))))
  have s3_18 : s3.getReg .x18 = rowPair off := by
    rw [s3_ne .x18 (by decide), s2_ne .x18 (by decide), s1_18,
      show 0xfffd72 + off = 0xfffd70 + (2 + off) by omega,
      show 0xfffd70 + (2 + off) + 1 = 0xfffd70 + (2 + (off + 1)) by omega,
      hdata (2 + off) (by omega), hdata (2 + (off + 1)) (by omega),
      sgData_mp_all off (by omega), sgData_mp_all (off + 1) (by omega), rowPair]
  have s3_20 : s3.getReg .x20 = (mp144.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [s3_ne .x20 (by decide), s2_20, getByte_of_memEq m1, show 0xfffd72 + off + 2 = 0xfffd70 + (2 + (off + 2)) by omega,
      hdata (2 + (off + 2)) (by omega), sgData_mp_all (off + 2) (by omega)]
  have s3_19' : s3.getReg .x19 = (mp144.getD (off + 3) 0#8).zeroExtend 64 := by
    rw [s3_19, getByte_of_memEq (fun a => (m2 a).trans (m1 a)), show 0xfffd72 + off + 3 = 0xfffd70 + (2 + (off + 3)) by omega,
      hdata (2 + (off + 3)) (by omega), sgData_mp_all (off + 3) (by omega)]
  have s3_6 : s3.getReg .x6 = BitVec.ofNat 64 baseA := (s3_reg .x6 (by decide)).trans ht1
  have hoblH : symHdr.res.obligsSafe s3 := by
    simp only [Result.obligsSafe, symHdr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, s3_6, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · (try rw [show BitVec.ofNat 64 baseA + _ = BitVec.ofNat 64 _ from bv_ofNat_add _ _])
      exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  have stH := symRun_psteps_reloc symHdr (by decide) (CodeAt.sub hcode 11 18 (by decide))
    (hP_sub (k := 11) (m := 18) hP (by decide)) s3 p3' hoblH
  set s4 := symHdr.res.st.toState s3 (symHdr.res.pc.eval s3 + (R + 44#64 - 0x1000#64)) with hs4_d
  have s4p : ∀ reg, reg ∉ [Reg.x2, .x5, .x6, .x7, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] → s4.getReg reg = s3.getReg reg :=
    SymState.regsPreserved (clob := [.x2, .x5, .x6, .x7, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]) (by decide) s3 _
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have s4_hdr : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (baseA + 8 * j)) = (hdrWords t).getD j 0 := by
    intro j hj
    rw [hs4_d, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, s3_6, BitVec.add_zero, s3_18, s3_19',
      hsh4, off, hmp3_lo, hmp3_hi]
    have hadd : ∀ c, BitVec.ofNat 64 baseA + BitVec.ofNat 64 c = BitVec.ofNat 64 (baseA + c) := fun c => bv_ofNat_add _ _
    simp only [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hadd]
    have hneq : ∀ c₁ c₂, c₁ < 32 → c₂ < 32 → c₁ ≠ c₂ → BitVec.ofNat 64 (baseA + c₁) ≠ BitVec.ofNat 64 (baseA + c₂) :=
      fun c₁ c₂ h1 h2 h => ofNat_ne (by omega) (by omega) (by omega)
    have hneq0 : ∀ c, 0 < c → c < 32 → BitVec.ofNat 64 (baseA + c) ≠ BitVec.ofNat 64 baseA :=
      fun c h1 h2 => ofNat_ne (by omega) (by omega) (by omega)
    have hneq0' : ∀ c, 0 < c → c < 32 → BitVec.ofNat 64 baseA ≠ BitVec.ofNat 64 (baseA + c) :=
      fun c h1 h2 => ofNat_ne (by omega) (by omega) (by omega)
    interval_cases j <;> simp [hdrWords, treeHasOff, hneq, hneq0, hneq0', show baseA + 0 = baseA by omega]
  have s4_out : ∀ a : Word, a.toNat < baseA ∨ baseA + 32 ≤ a.toNat → s4.getMem a = s.getMem a := fun a ha => by
    rw [hs4_d, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, s3_6, BitVec.add_zero]
    have hne : ∀ c < 32, a ≠ BitVec.ofNat 64 baseA + BitVec.ofNat 64 c := fun c hc h => by
      rw [h, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have hne0 : a ≠ BitVec.ofNat 64 baseA := fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg hne0, m3eq a]
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_4, r5_6, r5_8, r5_9, r5_11, r5_17, r5_20, wR, mR⟩ :=
    row_loop hcode hP t ht (treeH t - 1) 1 s4 le_rfl (by omega)
      (by change 4168#64 + (R + 44#64 - 0x1000#64) = _; exact pc_reloc R 4168#64 44#64 116#64 (by decide))
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x2 (by decide), hsp, bv_ofNat_add]; congr 1)
      ((s4p .x4 (by decide)).trans ((s3_reg .x4 (by decide)).trans htp0))
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_6, bv_ofNat_add]; congr 1)
      ((s4p .x8 (by decide)).trans ((s3_reg .x8 (by decide)).trans hs0))
      ((s4p .x9 (by decide)).trans ((s3_reg .x9 (by decide)).trans hs1))
      ((s4p .x11 (by decide)).trans ((s3_reg .x11 (by decide)).trans ha1))
      ((s4p .x17 (by decide)).trans ((s3_reg .x17 (by decide)).trans ha7))
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_19', hsh4, off, hmp3_hi, treeHasOff]; rfl)
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_19', hsh4, off, hmp3_hi])
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_20, hsh4, off, hmp2_hi])
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_19', hsh4, off, hmp3_hi, show (2#64 : Word).toNat % 64 = 2 from rfl])
      (by rw [hs4_d, SymState.toState_getReg]; simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, s3_20, off, hmp2_lo])
      rfl rfl rfl (hdata.of_getMem_eq fun a ha => s4_out a (Or.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  have stN := symRun_psteps_reloc symNextTr (by decide) (CodeAt.sub hcode 88 4 (by decide))
    (hP_sub (k := 88) (m := 4) hP (by decide)) s5 p5 trivial
  set u := symNextTr.res.st.toState s5 (symNextTr.res.pc.eval s5 + (R + 352#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x6, .x7, .x9] → u.getReg reg = s5.getReg reg :=
    SymState.regsPreserved (clob := [.x6, .x7, .x9]) (by decide) s5 _
  have hdec9 : BitVec.ofNat 64 (7 - t) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (7 - (t + 1)) := by
    have h7 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨u, _, _, by simp [symHdr.res, symNextTr.res]; omega, by simp [symHdr.res, symNextTr.res]; omega,
    ((((st1.trans st2).trans st3).trans stH).trans stR).trans stN, ?_,
    (up .x2 (by decide)).trans r5_2, (up .x4 (by decide)).trans r5_4, ?_,
    (up .x8 (by decide)).trans r5_8, by rw [hu, SymState.toState_getReg]; simp only [symNextTr.res, RegFile.get, E.eval, BinOp.eval, r5_9]; exact hdec9,
    (up .x11 (by decide)).trans r5_11, (up .x17 (by decide)).trans r5_17, ?_, ?_⟩
  · have raw : u.pc = (if (s5.getReg .x9 + 0xffffffffffffffff#64 != 0#64) = true then 3776#64 else 4112#64) +
        (R + 352#64 - 0x1000#64) := rfl
    rw [raw, r5_9, hdec9]
    by_cases hc : t + 1 < 7
    · rw [if_pos (bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) (by decide))), if_pos hc]
      exact pc_reloc R 3776#64 352#64 32#64 (by decide)
    · have ht6 : 7 - (t + 1) = 0 := by omega
      rw [ht6, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, if_neg (by decide), if_neg hc]
      exact pc_reloc R 4112#64 352#64 368#64 (by decide)
  · rw [hu, SymState.toState_getReg]
    simp only [symNextTr.res, RegFile.get, E.eval, BinOp.eval, r5_6, r5_20]
    have hsh : BitVec.ofNat 64 (treeTrail t) <<< 6 = BitVec.ofNat 64 (64 * treeTrail t) := by
      have h7 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
      rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, hsh, bv_ofNat_add]; congr 1; omega
  · intro i hi
    change s5.getMem (BitVec.ofNat 64 (baseA + 8 * i)) = msWordRaw (treeWOff t + i)
    by_cases h4 : i < 4
    · rw [mR _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), s4_hdr i h4]
      exact hdrWords_eq t ht i h4
    · by_cases h8 : i < 8
      · rw [mR _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          s4_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have := (hdrZero_eq t ht (i - 4) (by omega)).symm
        rwa [show treeWOff t + 4 + (i - 4) = treeWOff t + i by omega] at this
      · set r' := (i - 8) / 8
        set j := (i - 8) % 8
        have hij : baseA + 8 * i = 0xffe7f0 + 8 * treeWOff t + 64 * (r' + 1) + 8 * j := by omega
        have hi2 : treeWOff t + i = treeWOff t + 8 * (r' + 1) + j := by omega
        rw [hij, hi2]
        by_cases hrH : r' < treeH t
        · rw [wR r' hrH j (by omega)]; exact rowWords_eq t ht r' (by omega) j (by omega) hrH
        · rw [mR _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            s4_out _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact (trailZero_eq t ht r' (by omega) j (by omega) (by omega) (by omega)).symm
  · intro a ha; change s5.getMem a = s.getMem a; rw [mR a (by omega), s4_out a (by omega)]

private theorem tree_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i))) :
    ∀ n t (s : MachineState), t + n = 6 → s.pc = R + 32#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd72 + treeOff t) →
      s.getReg .x4 = 0x1000000#64 →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * treeWOff t) →
      s.getReg .x8 = 0xffe4f0#64 → s.getReg .x9 = BitVec.ofNat 64 (7 - t) →
      s.getReg .x11 = 1#64 → s.getReg .x17 = 0x10000#64 → LebAt s →
      (∀ k < treeWOff t, s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) →
      (∀ a : Word, 0xffe7f0 + 8 * treeWOff t ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 800 * (n + 1) ∧ cyc ≤ 850 * (n + 1) ∧ PSteps img P s k cyc u ∧
        u.pc = R + 368#64 ∧ u.getReg .x2 = 0xfffe02#64 ∧ u.getReg .x4 = 0x1000000#64 ∧
        u.getReg .x8 = 0xffe4f0#64 ∧ u.getReg .x11 = 1#64 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 8 * treeWOff t ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    have hw6 : treeWOff 6 = 480 := by decide
    have hw7 : treeWOff (6 + 1) = 560 := treeWOff_7
    obtain ⟨u, k, cyc, hk, hc, st, upc, u2, u4, _, u8, _, u11, _, uw, um⟩ :=
      tree_step hcode hP 6 (by decide) s hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hdata (fun a h1 h2 => hzero a h1 (by omega))
    refine ⟨u, k, cyc, by omega, by omega, st, by rw [upc]; rfl, by rw [u2, treeOff_7], u4, u8, u11, fun i hi => ?_,
      fun a ha => um a (by omega)⟩
    by_cases hlt : i < treeWOff 6
    · rw [um _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev i hlt
    · have := uw (i - treeWOff 6) (by omega)
      rwa [show 0xffe7f0 + 8 * treeWOff 6 + 8 * (i - treeWOff 6) = 0xffe7f0 + 8 * i by omega,
        show treeWOff 6 + (i - treeWOff 6) = i by omega] at this
  | succ n ih =>
    intro t s htn hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hdata hprev hzero
    obtain ⟨_, _, _, _, _, hwo_step, hwo_le, _⟩ := treeParam_ok t (by omega)
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r2, r4, r6, r8, r9, r11, r17, w1, m1⟩ :=
      tree_step hcode hP t (by omega) s hpc hsp htp0 ht1 hs0 hs1 ha1 ha7 hdata (fun a h1 h2 => hzero a h1 (by omega))
    have hprev1 : ∀ k < treeWOff (t + 1), s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k := by
      intro k hk
      by_cases hlt : k < treeWOff t
      · rw [m1 _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev k hlt
      · have := w1 (k - treeWOff t) (by omega)
        rwa [show 0xffe7f0 + 8 * treeWOff t + 8 * (k - treeWOff t) = 0xffe7f0 + 8 * k by omega,
          show treeWOff t + (k - treeWOff t) = k by omega] at this
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u4, u8, u11, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r2 r4 r6 r8 r9 r11 r17
        (hdata.of_getMem_eq fun a ha => m1 a (Or.inr (by omega))) hprev1
        (fun a h1 h2 => (m1 a (Or.inr h1)).trans (hzero a (by omega) h2))
    exact ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u4, u8, u11, uw,
      fun a ha => (um a (by omega)).trans (m1 a (by omega))⟩

private theorem generate_psteps {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 115, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 5700 ∧ cyc ≤ 6050 ∧ PSteps img P s k cyc u ∧
      u.pc = R + 460#64 ∧ u.getReg .x2 = 0xfffe02#64 ∧ u.getReg .x4 = 0x1000000#64 ∧
      u.getReg .x8 = 0xffe4f0#64 ∧ u.getReg .x11 = 1#64 ∧
      (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  have st := symRun_psteps_reloc symInit (by decide) (CodeAt.sub hcode 0 8 (by decide))
    (hP_sub (k := 0) (m := 8) hP (by decide)) s (by rw [hpc]; exact (BitVec.add_zero R).symm) trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have s1_pc : s1.pc = R + 32#64 := by
    change 4128#64 + (R + 0#64 - 0x1000#64) = _; exact pc_reloc R 4128#64 0#64 32#64 (by decide)
  obtain ⟨u0, k, c, hk, hc, hrun, hp, r2, r4, r8, r11, table, mem⟩ :=
    tree_loop hcode hP 6 0 s1 rfl s1_pc rfl rfl rfl rfl rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero k)) hzero
  have hobP : symPatch.res.obligsSafe u0 := by
    simp only [Result.obligsSafe, symPatch.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
  have stP := symRun_psteps_reloc symPatch (by decide) (CodeAt.sub hcode 92 23 (by decide))
    (hP_sub (k := 92) (m := 23) hP (by decide)) u0 hp hobP
  set u := symPatch.res.st.toState u0 (symPatch.res.pc.eval u0 + (R + 368#64 - 0x1000#64)) with hu_d
  have up : ∀ reg, reg ∉ [Reg.x5, .x7, .x10] → u.getReg reg = u0.getReg reg :=
    SymState.regsPreserved (clob := [.x5, .x7, .x10]) (by decide) u0 _
  refine ⟨u, _, _, by simp [symInit.res, symPatch.res]; omega, by simp [symInit.res, symPatch.res]; omega,
    (st.trans hrun).trans stP,
    by change 4188#64 + (R + 368#64 - 0x1000#64) = _; exact pc_reloc R 4188#64 368#64 460#64 (by decide),
    (up .x2 (by decide)).trans r2, (up .x4 (by decide)).trans r4,
    (up .x8 (by decide)).trans r8, (up .x11 (by decide)).trans r11, ?_, ?_⟩
  · intro i hi
    rw [hu_d, SymState.toState_getMem]
    have ha167 : (16772392#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 167) := rfl
    have ha303 : (16773480#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 303) := rfl
    have ha308 : (16773520#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 308) := rfl
    have ha311 : (16773544#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := rfl
    have ha316 : (16773584#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 316) := rfl
    have ha319 : (16773608#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 319) := rfl
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, ha167, ha303, ha308, ha311, ha316, ha319]
    by_cases h319 : i = 319
    · subst h319; simp [table 319 (by decide)]; decide +kernel
    have n319 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 319) := ofNat_ne (by omega) (by omega) (by omega)
    by_cases h316 : i = 316
    · subst h316; simp [n319, table 316 (by decide)]; decide +kernel
    have n316 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 316) := ofNat_ne (by omega) (by omega) (by omega)
    by_cases h311 : i = 311
    · subst h311; simp [n319, n316, table 311 (by decide)]; decide +kernel
    have n311 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := ofNat_ne (by omega) (by omega) (by omega)
    by_cases h308 : i = 308
    · subst h308; simp [n319, n316, n311, table 308 (by decide)]; decide +kernel
    have n308 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 308) := ofNat_ne (by omega) (by omega) (by omega)
    by_cases h303 : i = 303
    · subst h303; simp [n319, n316, n311, n308, table 303 (by decide)]; decide +kernel
    have n303 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 303) := ofNat_ne (by omega) (by omega) (by omega)
    by_cases h167 : i = 167
    · subst h167; simp [n319, n316, n311, n308, n303, table 167 (by decide)]; decide +kernel
    have n167 : BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * 167) := ofNat_ne (by omega) (by omega) (by omega)
    simp [n319, n316, n311, n308, n303, n167, table i hi, msWordRaw, h167, h303, h308, h311, h316, h319]
  · intro a ha
    rw [hu_d, SymState.toState_getMem]
    have hne : ∀ c : Word, (0xffe7f0 ≤ c.toNat ∧ c.toNat < 0xfff970) → a ≠ c := fun c hc h => by subst h; omega
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hne 16773608#64 (by decide), hne 16773584#64 (by decide), hne 16773544#64 (by decide),
      hne 16773520#64 (by decide), hne 16773480#64 (by decide), hne 16772392#64 (by decide), ite_false]
    exact mem a ha

/-! ### Full 180-word `sgBootCode` Cold & Hybrid Execution -/

abbrev SG_BOOT_PC : Word := 0x5104#64

theorem codeAt_sgBoot : CodeAt sgGuestImage SG_BOOT_PC sgBootCode := by
  refine ⟨by decide, by decide, by rw [sgBoot_len]; decide, ?_⟩
  change sgBootCode <+: (signCode ++ sgBootCode).drop ((SG_BOOT_PC.toNat - 0x1000) / 4)
  have h1 : (SG_BOOT_PC.toNat - 0x1000) / 4 = signCode.length := by rw [signCode_len]; decide
  rw [h1, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]

theorem sgBoot_cold : ∀ i < 180, ColdPC (SG_BOOT_PC + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (pc := SG_BOOT_PC) (n := 180) (by decide)

/-- Complete 180-word cold table generator (`0x5104` -> `0x1004`, `sp = 0xffe4f0`, `a5 = 0x1000000`). -/
theorem sg_boot_gen_cold (s : MachineState) (hpc : s.pc = SG_BOOT_PC) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe4f0 ≤ a.toNat → a.toNat < 0xfffa70 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 27000 ∧ cyc ≤ 27500 ∧ ColdSteps s k cyc t ∧
      t.pc = 0x1004#64 ∧
      t.getReg .x2 = 0xffe4f0#64 ∧
      t.getReg .x15 = 0x1000000#64 ∧
      RodataAt t ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < 0xffe4f0 → t.getMem a = s.getMem a) := by
  have hcode := codeAt_sgBoot
  have hP := sgBoot_cold
  have hgenC : CodeAt sgGuestImage SG_BOOT_PC sgGenCore := by
    have h := CodeAt.sub hcode 0 115 (by decide); simpa [sgGenCore] using h
  have hprepC : CodeAt sgGuestImage (SG_BOOT_PC + 460#64) sgMtPrep := CodeAt.sub hcode 115 2 (by decide)
  have hmtC : CodeAt sgGuestImage (SG_BOOT_PC + 468#64) MtExpand.bodyWords := by
    have h := CodeAt.sub hcode 117 26 (by decide); rwa [sgBoot_mtBody] at h
  have hrdPC : CodeAt sgGuestImage (SG_BOOT_PC + 572#64) sgRodecPrep := CodeAt.sub hcode 143 1 (by decide)
  have hrdC : CodeAt sgGuestImage (SG_BOOT_PC + 576#64) Rodec.rodecCode := by
    have h := CodeAt.sub hcode 144 19 (by decide); rwa [sgBoot_rodec] at h
  have hntC : CodeAt sgGuestImage (SG_BOOT_PC + 652#64) NibbleTail.vfWords := by
    have h := CodeAt.sub hcode 163 14 (by decide); rwa [sgBoot_vf] at h
  have hepiC : CodeAt sgGuestImage (SG_BOOT_PC + 708#64) sgEpilogue := by
    have h := CodeAt.sub hcode 177 3 (by decide)
    have he : (sgBootCode.drop 177).take 3 = sgEpilogue := by decide +kernel
    rwa [he] at h
  obtain ⟨u1, k1, c1, hk1, hc1, st1, p1, u1_2, u1_4, u1_8, u1_11, hms, hm1⟩ :=
    generate_psteps hgenC (fun i hi => hP i (by omega)) s hpc hleb (fun a h1 h2 => hzero a (by omega) (by omega))
  have stP := symRun_psteps_reloc symMtPrep (by decide) hprepC (hP_sub (k := 115) (m := 2) hP (by decide)) u1 p1 trivial
  set u2 := symMtPrep.res.st.toState u1 (symMtPrep.res.pc.eval u1 + (SG_BOOT_PC + 460#64 - 0x1000#64)) with hu2
  have u2p : ∀ reg, reg ∉ [Reg.x6, .x31] → u2.getReg reg = u1.getReg reg :=
    SymState.regsPreserved (clob := [.x6, .x31]) (by decide) u1 _
  have p2 : u2.pc = SG_BOOT_PC + 468#64 := by
    change 4104#64 + (SG_BOOT_PC + 460#64 - 0x1000#64) = _; exact pc_reloc SG_BOOT_PC 4104#64 460#64 468#64 (by decide)
  have u2_6 : u2.getReg .x6 = 0xffe4f0#64 := by
    rw [hu2, SymState.toState_getReg]; simp only [symMtPrep.res, RegFile.get, E.eval, BinOp.eval, u1_8]
  have u2_leb : LebAt u2 := hleb.of_getMem_eq fun a ha => hm1 a (Or.inr (by omega))
  have u2_zb : ∀ addr : Nat, (0xffe4f0 ≤ addr ∧ addr < 0xffe7f0 ∨ 0xfff970 ≤ addr ∧ addr < 0xfffa70) →
      u2.getByte (BitVec.ofNat 64 addr) = 0#8 := fun addr ha => by
    unfold MachineState.getByte
    have hm : u2.getMem (alignToDword (BitVec.ofNat 64 addr)) = 0#64 := by
      change u1.getMem _ = 0#64
      rw [hm1 _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hzero _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hzb : ∀ k : Nat, (0#64 >>> k).truncate 8 = 0#8 := fun k => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
    rw [hm]; unfold extractByte; exact hzb _
  obtain ⟨u3, c3, hc3, st3, p3, u3_10, u3_6, u3_4, hr0, hr1, hr14, hmt, hm3, hreg3⟩ :=
    MtExpand.run_body_psteps hmtC (hP_sub (k := 117) (m := 26) hP (by decide))
      0xfffe02 (by decide) (by decide) u2 p2
      ((u2p .x2 (by decide)).trans u1_2) u2_6 ((u2p .x4 (by decide)).trans u1_4)
      ((u2p .x11 (by decide)).trans u1_11) rfl
      (fun i hi => by rw [show 0xfffe02 + i = 0xfffd70 + (146 + i) by omega, u2_leb _ (by omega), sgData_mt_all i hi])
      (u2_zb _ (by decide)) (u2_zb _ (by decide)) (u2_zb _ (by decide)) (u2_zb _ (by decide))
  have p3' : u3.pc = SG_BOOT_PC + 572#64 := p3.trans (pc_add_const SG_BOOT_PC 468#64 104#64 572#64 (by decide))
  have stRP := symRun_psteps_reloc symRdPrep (by decide) hrdPC (hP_sub (k := 143) (m := 1) hP (by decide)) u3 p3' trivial
  set u3' := symRdPrep.res.st.toState u3 (symRdPrep.res.pc.eval u3 + (SG_BOOT_PC + 572#64 - 0x1000#64)) with hu3'
  have u3'p : ∀ reg, reg ≠ .x29 → u3'.getReg reg = u3.getReg reg := fun reg hne =>
    SymState.regsPreserved (clob := [.x29]) (by decide) u3 _ reg (by simpa using hne)
  have p3'' : u3'.pc = SG_BOOT_PC + 576#64 := by
    change 4100#64 + (SG_BOOT_PC + 572#64 - 0x1000#64) = _; exact pc_reloc SG_BOOT_PC 4100#64 572#64 576#64 (by decide)
  have u3_rd : ∀ i < 252, u3'.getByte (BitVec.ofNat 64 (0xfffe90 + i)) = rodecBytes55.getD i 0#8 := fun i hi => by
    unfold MachineState.getByte
    change extractByte (u3.getMem _) _ = _
    rw [hm3 _ (Or.inr (Or.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    have hb := u2_leb (288 + i) (by omega)
    rw [show 0xfffd70 + (288 + i) = 0xfffe90 + i by omega, sgData_rd_all i hi] at hb
    exact hb
  obtain ⟨u4, st4, p4, u4_10, u4_6, hdw, hm4, hreg4⟩ :=
    Rodec.rd_run_psteps hrdC (hP_sub (k := 144) (m := 19) hP (by decide))
      0xfffe90 (by decide) (by decide) u3' p3''
      ((u3'p .x10 (by decide)).trans u3_10) ((u3'p .x6 (by decide)).trans u3_6)
      ((u3'p .x4 (by decide)).trans u3_4) rfl u3_rd
  have p4' : u4.pc = SG_BOOT_PC + 652#64 := p4.trans (pc_add_const SG_BOOT_PC 576#64 76#64 652#64 (by decide))
  have u4_4 : u4.getReg .x4 = 0x1000000#64 := (hreg4 .x4 (by decide)).trans ((u3'p .x4 (by decide)).trans u3_4)
  have u4_8 : u4.getReg .x8 = 0xffe4f0#64 :=
    (hreg4 .x8 (by decide)).trans ((u3'p .x8 (by decide)).trans ((hreg3 .x8 (by decide)).trans ((u2p .x8 (by decide)).trans u1_8)))
  have u4_src : ∀ j < 116, u4.getByte (BitVec.ofNat 64 (0xffff8c + j)) = NibbleTail.lzData j := fun j hj => by
    unfold MachineState.getByte
    rw [hm4 _ (Or.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    change extractByte (u3.getMem _) _ = _
    rw [hm3 _ (Or.inr (Or.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    have hb := u2_leb (540 + j) (by omega)
    rw [show 0xfffd70 + (540 + j) = 0xffff8c + j by omega, sgData_lz_all j hj] at hb
    exact hb
  obtain ⟨u5, st5, p5, hreg5, hro, hm5⟩ :=
    NibbleTail.run_vf_psteps hntC (hP_sub (k := 163) (m := 14) hP (by decide))
      0xffff8c (by decide) (by decide) u4 p4' u4_10 u4_6 u4_4 u4_src (NibbleTail.roPreBytes_of_words hdw)
  have p5' : u5.pc = 0x53c8#64 := p5.trans (pc_add_const SG_BOOT_PC 652#64 56#64 708#64 (by decide))
  have stEpi : ColdSteps u5 3 3 (symEpi.res.toState u5) :=
    symRun_cold_guest_sound symEpi (by simpa only [show SG_BOOT_PC + 708#64 = 0x53c8#64 from rfl] using hepiC) u5 p5' trivial (by decide)
  set t := symEpi.res.toState u5 with ht_d
  have hkeep3 : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = u3.getMem a := fun a ha => by
    change u5.getMem a = u3.getMem a
    exact (hm5 a (by omega)).trans (hm4 a (Or.inl ha))
  have hro_t : RodataAt t := hro
  refine ⟨t, _, _, by simp [symMtPrep.res, symRdPrep.res, symEpi.res]; omega,
    by simp [symMtPrep.res, symRdPrep.res, symEpi.res]; omega,
    (((((st1.trans stP).trans st3).trans stRP).trans st4).trans st5).trans stEpi,
    by rw [ht_d, Result.toState_pc]; simp [symEpi.res, E.eval],
    by rw [ht_d, Result.toState_getReg]; simp only [symEpi.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x8 (by decide), u4_8],
    by rw [ht_d, Result.toState_getReg]; simp only [symEpi.res, RegFile.get, E.eval, BinOp.eval, hreg5 .x4 (by decide), u4_4],
    hro_t, ?_, ?_, ?_⟩
  · intro k hk
    rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hm3 _ (Or.inr (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    exact hms k hk
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr0 i hi]; exact r0_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr1 i hi]; exact r1_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr14 i hi]; exact r14_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmt i hi]; exact mt_words i hi
  · intro a ha
    rw [hkeep3 a (by omega), hm3 a (Or.inl ha)]
    exact hm1 a (Or.inl (by omega))

/-- Zero-memory helper for `bootGuestInit` on `[0xffe4f0, 0xfffa70)` (below `SG_DB = 0xfffd70`). -/
theorem bootGuestInit_zero_tables (sk : SecretKey) (msg : Message) (a : Word)
    (hlo : 0xffe4f0 ≤ a.toNat) (hhi : a.toNat < 0xfffa70) :
    (bootGuestInit sk msg).getMem a = 0#64 := by
  unfold bootGuestInit
  rw [MachineState.getMem_setReg]
  have hne : ∀ (base : Word) (bs : List Byte) (n : Nat),
      bs.length = 8 * n → (∀ i < n, a ≠ base + BitVec.ofNat 64 (8 * i)) →
      ∀ s : MachineState, (s.writeBytesAsWords base bs).getMem a = s.getMem a := fun base bs n hlen hdisj s =>
    getMem_writeBytesAsWords_ne s base bs a fun k hk heq => hdisj k (by omega) heq
  rw [hne (BitVec.ofNat 64 48) (bytes msg) 4 (by simp [bytes]) (fun i hi h => by
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
  rw [hne (BitVec.ofNat 64 0) (bytes sk) 4 (by simp [bytes]) (fun i hi h => by
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
  rw [hne SG_DB sgData656 82 (by simp [sgData656_len_eq]) (fun i hi h => by
    have := congrArg BitVec.toNat h; simp [SG_DB, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
  rfl

/-- Full boot entry from `bootGuestInit sk msg` (`pc = 0x1000`) through stub 0 + 180w `sgBootCode`
    to `pc = 0x1004` (`CODE_sg_start[1]`) with all tables reconstructed (`≤ 600,000` host cycles)! -/
theorem sg_boot_to_start1 (sk : SecretKey) (msg : Message) :
    ∃ t, HybRun (bootGuestInit sk msg) (pure () : OracleComp HashSpec Unit) 600000 (fun u _ c =>
      u = t ∧ c.cycles ≤ 600000 ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = 0xffe4f0#64 ∧ t.getReg .x15 = 0x1000000#64 ∧
      RodataAt t ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < 0xffe4f0 → t.getMem a = (bootGuestInit sk msg).getMem a)) := by
  let g0 := bootGuestInit sk msg
  let g1 := g0.setPC SG_BOOT_PC
  have hg0_pc : g0.pc = 0x1000#64 := by
    simp only [g0, bootGuestInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h1_leb : LebAt g1 := (lebAt_bootGuestInit sk msg).of_getMem_eq fun _ _ => rfl
  have h1_zero : ∀ a : Word, 0xffe4f0 ≤ a.toNat → a.toNat < 0xfffa70 → g1.getMem a = 0#64 :=
    fun a h1 h2 => bootGuestInit_zero_tables sk msg a h1 h2
  obtain ⟨t, k, cyc, hk, hc, stC, tpc, tsp, ta5, hro, hms, hmt, hmem⟩ :=
    sg_boot_gen_cold g1 rfl h1_leb h1_zero
  have hrun := (HybRun.of_stub_0 hg0_pc).bind (m₂ := 21 * k) (ideal₂ := fun _ => (pure () : OracleComp HashSpec Unit))
    (P₂ := fun _ _ _ u _ c => u = t ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0)
    (fun g' _ _ h _ => by rcases h with ⟨rfl, _, _, _, _⟩; exact HybRun.of_cold_steps stC)
  rw [pure_bind] at hrun
  refine ⟨t, hrun.conseq (by omega) ?_⟩
  rintro u _ c ⟨g', _, c₁, c₂, ⟨rfl, _, hc1, _, _⟩, _, ⟨rfl, _, hc2, _, _⟩, _, rfl⟩ _
  exact ⟨rfl, by simp [ExecCost.add]; omega, tpc, tsp, ta5, hro, hms, hmt, hmem⟩

end ShrincsGolfCandidate.S2769.Machine.SgGen
