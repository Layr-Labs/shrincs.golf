import ShrincsGolfCandidate.Match.Machine.NibbleTail
import ShrincsGolfCandidate.Match.Machine.Rod

/-! # Unified Repeat-Prefix + Inline-Nibble Decoder for `roWords[0..177]` (`38` instructions, `400` bytes) -/

namespace ShrincsGolfCandidate.S2769.Machine.RodecNib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def roNibData : List Byte := [
  210#8, 4#8, 201#8, 201#8, 222#8, 255#8, 4#8, 132#8, 2#8, 111#8, 223#8, 37#8, 102#8, 238#8, 21#8, 76#8,
  72#8, 98#8, 159#8, 67#8, 22#8, 6#8, 18#8, 118#8, 41#8, 80#8, 119#8, 174#8, 47#8, 52#8, 76#8, 111#8,
  34#8, 21#8, 166#8, 1#8, 44#8, 100#8, 96#8, 18#8, 108#8, 39#8, 127#8, 100#8, 244#8, 10#8, 0#8, 201#8,
  170#8, 76#8, 169#8, 201#8, 211#8, 8#8, 169#8, 210#8, 223#8, 244#8, 3#8, 216#8, 3#8, 42#8, 206#8, 53#8,
  24#8, 222#8, 25#8, 7#8, 102#8, 61#8, 174#8, 108#8, 61#8, 13#8, 56#8, 2#8, 111#8, 112#8, 74#8, 237#8,
  40#8, 110#8, 6#8, 33#8, 50#8, 27#8, 228#8, 1#8, 72#8, 62#8, 103#8, 13#8, 34#8, 120#8, 44#8, 117#8,
  222#8, 4#8, 0#8, 201#8, 8#8, 137#8, 81#8, 201#8, 201#8, 157#8, 190#8, 220#8, 155#8, 190#8, 55#8, 90#8,
  168#8, 153#8, 190#8, 87#8, 137#8, 157#8, 174#8, 3#8, 229#8, 229#8, 155#8, 190#8, 78#8, 80#8, 185#8, 154#8,
  190#8, 3#8, 129#8, 92#8, 169#8, 201#8, 1#8, 127#8, 126#8, 6#8, 55#8, 52#8, 47#8, 233#8, 63#8, 127#8,
  108#8, 118#8, 7#8, 10#8, 8#8, 71#8, 206#8, 2#8, 69#8, 28#8, 42#8, 61#8, 184#8, 62#8, 65#8, 110#8,
  96#8, 59#8, 116#8, 202#8, 2#8, 6#8, 211#8, 1#8, 78#8, 30#8, 119#8, 137#8, 6#8, 91#8, 249#8, 127#8,
  127#8, 89#8, 108#8, 14#8, 20#8, 17#8, 14#8, 211#8, 155#8, 202#8, 213#8, 157#8, 211#8, 216#8, 235#8, 20#8,
  249#8, 2#8, 135#8, 1#8, 237#8, 157#8, 160#8, 217#8, 200#8, 1#8, 219#8, 147#8, 100#8, 136#8, 148#8, 16#8,
  147#8, 118#8, 71#8, 148#8, 84#8, 147#8, 136#8, 6#8, 147#8, 152#8, 148#8, 159#8, 45#8, 5#8, 69#8, 0#8,
  48#8, 0#8, 76#8, 28#8, 210#8, 35#8, 14#8, 5#8, 33#8, 112#8, 80#8, 24#8, 6#8, 202#8, 94#8, 243#8,
  157#8, 201#8, 147#8, 33#8, 67#8, 101#8, 135#8, 16#8, 210#8, 157#8, 201#8, 147#8, 17#8, 17#8, 17#8, 17#8,
  202#8, 157#8, 201#8, 202#8, 156#8, 201#8, 30#8, 12#8, 69#8, 1#8, 112#8, 80#8, 24#8, 6#8, 202#8, 68#8,
  234#8, 157#8, 201#8, 147#8, 33#8, 67#8, 85#8, 85#8, 6#8, 205#8, 157#8, 201#8, 16#8, 8#8, 4#8, 2#8,
  202#8, 201#8, 153#8, 174#8, 147#8, 33#8, 67#8, 101#8, 119#8, 12#8, 208#8, 157#8, 201#8, 147#8, 17#8, 17#8,
  17#8, 1#8, 152#8, 170#8, 198#8, 146#8, 169#8, 203#8, 237#8, 255#8, 255#8, 255#8, 14#8, 0#8, 157#8, 198#8,
  199#8, 8#8, 4#8, 2#8, 202#8, 154#8, 170#8, 130#8, 144#8, 105#8, 80#8, 101#8, 135#8, 104#8, 64#8, 68#8,
  118#8, 136#8, 6#8, 84#8, 118#8, 152#8, 5#8, 68#8, 100#8, 135#8, 64#8, 153#8, 6#8, 85#8, 118#8, 136#8,
  6#8, 68#8, 118#8, 136#8, 6#8, 84#8, 118#8, 152#8, 5#8, 68#8, 100#8, 135#8, 64#8, 153#8, 6#8, 85#8,
  118#8, 136#8, 6#8, 68#8, 100#8, 135#8, 104#8, 64#8, 101#8, 135#8, 89#8, 64#8, 100#8, 135#8, 64#8, 148#8,
  105#8, 80#8, 101#8, 135#8, 104#8, 64#8, 100#8, 135#8, 104#8, 64#8, 101#8, 135#8, 89#8, 64#8, 100#8, 135#8]

def rodecNibCode : List (BitVec 32) := [
  0x01000e37#32, 0xc0010313#32, 0x00300f93#32, 0x038f9f93#32, 0x00000893#32, 0x00000393#32, 0x00010e83#32, 0x00110113#32, 0x00739393#32, 0x01d383b3#32,
  0xfe0ed8e3#32, 0x03738293#32, 0x03d2e063#32, 0x00329293#32, 0x15028f13#32, 0x020f4263#32, 0x41e302b3#32, 0xff82b283#32, 0x000f1463#32, 0x01f282b3#32,
  0x00533023#32, 0x00830313#32, 0xfd136ae3#32, 0xfb9ff06f#32, 0x058f0393#32, 0x0003c663#32, 0x41e308b3#32, 0xfa9ff06f#32, 0x407303b3#32, 0x00014e83#32,
  0x00fef293#32, 0x00530023#32, 0x004ede93#32, 0x01d300a3#32, 0x00110113#32, 0x00230313#32, 0xfe7362e3#32, 0xf9c360e3#32]

def opDs : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 39, 40, 46, 47, 49,
  50, 51, 55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 79, 80,
  81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 103, 104, 105, 106, 108, 109, 110, 112, 113,
  114, 116, 117, 120, 121, 122, 124, 125, 126, 128, 129, 130, 136, 137, 138, 140, 141, 148, 149, 151,
  153, 154, 155, 160, 178]
def opSps : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 51, 52, 53, 55, 56,
  57, 58, 60, 63, 66, 71, 80, 87, 97, 100, 102, 104, 105, 107, 108, 110, 113, 115, 117, 119,
  121, 122, 124, 127, 129, 131, 133, 134, 142, 151, 157, 164, 167, 172, 175, 184, 186, 187, 189, 190,
  191, 193, 195, 197, 199, 200, 201, 203, 208, 213, 218, 220, 229, 238, 240, 242, 247, 249, 251, 256,
  257, 259, 260, 262, 271, 273, 275, 280, 282, 284, 289, 290, 292, 297, 299, 301, 306, 308, 309, 318,
  320, 321, 325, 327, 400]
def opKinds : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0,
  0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0,
  0, 0, 0, 3, 0, 1, 0, 4, 4, 4, 3, 0, 0, 0, 2, 4, 0, 2, 4, 0,
  2, 0, 2, 0, 0, 2, 4, 0, 2, 0, 0, 3, 4, 0, 2, 4, 3, 1, 4, 3,
  1, 0, 3, 4]
def opCps : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 32, 0, 32, 0, 16, 0,
  0, 32, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 42, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 12, 40, 0, 40,
  41, 0, 12, 0]

def opD (k : Nat) : Nat := opDs.getD k 0
def opSp (k : Nat) : Nat := opSps.getD k 0
def opKind (k : Nat) : Nat := opKinds.getD k 0
def opCp (k : Nat) : Nat := opCps.getD k 0

theorem roNibData_len : roNibData.length = 400 := by decide +kernel
theorem rodecNibCode_len : rodecNibCode.length = 38 := by decide +kernel

def sbyte (j : Nat) : Word := (roNibData.getD j 0#8).signExtend 64
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Steps of the header path `test; off; neg`: `15` in the verify layout, `14` in the sign layout (`14` in both on the way to the nibble loop). -/
def negC : Bool → Nat
  | true => 3
  | false => 4

def opSteps (isSg : Bool) (k : Nat) : Nat :=
  let kind := opKind k
  let n := opD (k + 1) - opD k
  let c := opSp (k + 1) - opSp k
  if kind = 0 then 1 + 5 * c + 6
  else if kind = 1 then 1 + 5 + 2 + (if opCp k = 1 then 7 else 6) + 4
  else if kind = 2 then (11 + negC isSg) + 1 + 5 * (c - 1) + 5 * n + 1
  else if kind = 3 then (11 + negC isSg) + 6 + n * (2 + (if opCp k = 1 then 7 else 6) + 3) + 1
  else (11 + 3) + 32 * n + 1

def opStepsFrom (isSg : Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => opSteps isSg k + opStepsFrom isSg (k + 1) m

theorem opStepsFrom_all : 5 + opStepsFrom false 0 104 = 3960 := by decide +kernel
theorem roNibData_eq_vfData : roNibData = vfNibData := by decide +kernel
theorem opD_0 : opD 0 = 0 := rfl
theorem opD_end : opD 104 = 178 := by decide
theorem opSp_0 : opSp 0 = 0 := rfl
theorem opSp_end : opSp 104 = 400 := by decide

private theorem accFrom_one (j : Nat) : accFrom 0#64 j 1 = sbyte j := by
  simp only [accFrom, accStep, BitVec.zero_shiftLeft, BitVec.zero_add]

private theorem rp_sub {cs1 cs2 : List Reg} {s1 s2 : MachineState}
    (h : RegsPreserved cs1 s1 s2) (hsub : ∀ r ∈ cs1, r ∈ cs2) : RegsPreserved cs2 s1 s2 :=
  fun r hr => h r (fun hm => hr (hsub r hm))

private theorem rp_chain {cs : List Reg} {s1 s2 s3 : MachineState}
    (h1 : RegsPreserved cs s1 s2) (h2 : RegsPreserved cs s2 s3) : RegsPreserved cs s1 s3 :=
  RegsPreserved.trans h1 h2 (fun _ h => h) (fun _ h => h)

private abbrev OpOkMeta (k : Nat) : Prop :=
  opD k < opD (k + 1) ∧ opD (k + 1) ≤ 178 ∧ opSp k < opSp (k + 1) ∧ opSp (k + 1) ≤ 400 ∧ opKind k ≤ 4 ∧
  (k + 1 = 104 → opKind k = 4 ∧ opD (k + 1) = 178 ∧ opSp (k + 1) = 400) ∧
  (k + 1 ≠ 104 → opD (k + 1) < 178)

private abbrev OpOk0 (k : Nat) : Prop :=
  opKind k = 0 →
    opD (k + 1) = opD k + 1 ∧
    (∀ j < opSp (k + 1) - opSp k - 1, BitVec.slt (sbyte (opSp k + j)) 0#64 = false) ∧
    BitVec.slt (sbyte (opSp (k + 1) - 1)) 0#64 = true ∧
    BitVec.ult (accFrom 0#64 (opSp k) (opSp (k + 1) - opSp k) + 55#64) (sbyte (opSp (k + 1) - 1)) = true ∧
    accFrom 0#64 (opSp k) (opSp (k + 1) - opSp k) + 55#64 = roWords.getD (opD k) 0 ∧
    0xfffa70 + 8 * opD (k + 1) ≤ 0xfffe70 + opSp (k + 1)

private abbrev OpOk1 (k : Nat) : Prop :=
  opKind k = 1 →
    opD (k + 1) = opD k + 1 ∧ opSp (k + 1) = opSp k + 1 ∧ 1 ≤ opCp k ∧ opCp k ≤ opD k ∧
    BitVec.slt (sbyte (opSp k)) 0#64 = true ∧
    BitVec.ult (sbyte (opSp k) + 55#64) (sbyte (opSp k)) = false ∧
    BitVec.slt (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) 0#64 = false ∧
    BitVec.ofNat 64 (0xfffa70 + 8 * opD k) - (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) + 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (0xfffa70 + 8 * (opD k - opCp k)) ∧
    (opCp k = 1 →
      ((sbyte (opSp k) + 55#64) <<< 3) + 336#64 = 0#64 ∧
      roWords.getD (opD k - 1) 0 + 0x0300000000000000#64 = roWords.getD (opD k) 0) ∧
    (opCp k ≠ 1 →
      ((sbyte (opSp k) + 55#64) <<< 3) + 336#64 ≠ 0#64 ∧
      roWords.getD (opD k - opCp k) 0 = roWords.getD (opD k) 0) ∧
    0xfffa70 + 8 * opD (k + 1) ≤ 0xfffe70 + opSp (k + 1)

private abbrev OpOk2 (k : Nat) : Prop :=
  opKind k = 2 →
    opSp k + 1 < opSp (k + 1) ∧ opD k + 2 ≤ opD (k + 1) ∧
    BitVec.slt (sbyte (opSp k)) 0#64 = true ∧
    BitVec.ult (sbyte (opSp k) + 55#64) (sbyte (opSp k)) = false ∧
    BitVec.slt (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) 0#64 = true ∧
    BitVec.slt ((((sbyte (opSp k) + 55#64) <<< 3) + 336#64) + 88#64) 0#64 = false ∧
    BitVec.ofNat 64 (0xfffa70 + 8 * opD k) - (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) =
      BitVec.ofNat 64 (0xfffa70 + 8 * opD (k + 1)) ∧
    (∀ j < opSp (k + 1) - (opSp k + 1) - 1, BitVec.slt (sbyte (opSp k + 1 + j)) 0#64 = false) ∧
    BitVec.slt (sbyte (opSp (k + 1) - 1)) 0#64 = true ∧
    BitVec.ult (accFrom 0#64 (opSp k + 1) (opSp (k + 1) - (opSp k + 1)) + 55#64) (sbyte (opSp (k + 1) - 1)) = true ∧
    (∀ r < opD (k + 1) - opD k, accFrom 0#64 (opSp k + 1) (opSp (k + 1) - (opSp k + 1)) + 55#64 = roWords.getD (opD k + r) 0) ∧
    0xfffa70 + 8 * opD (k + 1) ≤ 0xfffe70 + opSp (k + 1)

private abbrev OpOk3 (k : Nat) : Prop :=
  opKind k = 3 →
    opSp (k + 1) = opSp k + 2 ∧ opD k + 2 ≤ opD (k + 1) ∧ 1 ≤ opCp k ∧ opCp k ≤ opD k ∧
    BitVec.slt (sbyte (opSp k)) 0#64 = true ∧
    BitVec.ult (sbyte (opSp k) + 55#64) (sbyte (opSp k)) = false ∧
    BitVec.slt (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) 0#64 = true ∧
    BitVec.slt ((((sbyte (opSp k) + 55#64) <<< 3) + 336#64) + 88#64) 0#64 = false ∧
    BitVec.ofNat 64 (0xfffa70 + 8 * opD k) - (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) =
      BitVec.ofNat 64 (0xfffa70 + 8 * opD (k + 1)) ∧
    BitVec.slt (sbyte (opSp k + 1)) 0#64 = true ∧
    BitVec.ult (sbyte (opSp k + 1) + 55#64) (sbyte (opSp k + 1)) = false ∧
    BitVec.slt (((sbyte (opSp k + 1) + 55#64) <<< 3) + 336#64) 0#64 = false ∧
    (∀ r < opD (k + 1) - opD k,
      BitVec.ofNat 64 (0xfffa70 + 8 * (opD k + r)) - (((sbyte (opSp k + 1) + 55#64) <<< 3) + 336#64) + 0xfffffffffffffff8#64 =
        BitVec.ofNat 64 (0xfffa70 + 8 * (opD k + r - opCp k)) ∧
      (opCp k = 1 →
        ((sbyte (opSp k + 1) + 55#64) <<< 3) + 336#64 = 0#64 ∧
        roWords.getD (opD k + r - 1) 0 + 0x0300000000000000#64 = roWords.getD (opD k + r) 0) ∧
      (opCp k ≠ 1 →
        ((sbyte (opSp k + 1) + 55#64) <<< 3) + 336#64 ≠ 0#64 ∧
        roWords.getD (opD k + r - opCp k) 0 = roWords.getD (opD k + r) 0)) ∧
    0xfffa70 + 8 * opD (k + 1) ≤ 0xfffe70 + opSp (k + 1)

private abbrev OpOk4 (k : Nat) : Prop :=
  opKind k = 4 →
    opSp (k + 1) = opSp k + 1 + 4 * (opD (k + 1) - opD k) ∧
    BitVec.slt (sbyte (opSp k)) 0#64 = true ∧
    BitVec.ult (sbyte (opSp k) + 55#64) (sbyte (opSp k)) = false ∧
    BitVec.slt (((sbyte (opSp k) + 55#64) <<< 3) + 336#64) 0#64 = true ∧
    BitVec.slt ((((sbyte (opSp k) + 55#64) <<< 3) + 336#64) + 88#64) 0#64 = true ∧
    BitVec.ofNat 64 (0xfffa70 + 8 * opD k) - ((((sbyte (opSp k) + 55#64) <<< 3) + 336#64) + 88#64) =
      BitVec.ofNat 64 (0xfffa70 + 8 * opD (k + 1)) ∧
    (∀ r < opD (k + 1) - opD k, ∀ b < 4,
      NibbleTail.low (roNibData.getD (opSp k + 1 + 4 * r + b) 0#8) = extractByte (roWords.getD (opD k + r) 0) (2 * b) ∧
      NibbleTail.high (roNibData.getD (opSp k + 1 + 4 * r + b) 0#8) = extractByte (roWords.getD (opD k + r) 0) (2 * b + 1)) ∧
    (∀ j < 4 * (opD (k + 1) - opD k), 0xfffa70 + 8 * opD k + 2 * j + 2 ≤ 0xfffe70 + opSp k + 1 + j + 1)

abbrev OpOk (k : Nat) : Prop :=
  OpOkMeta k ∧ OpOk0 k ∧ OpOk1 k ∧ OpOk2 k ∧ OpOk3 k ∧ OpOk4 k

private theorem opOkMeta_all : ∀ k < 104, OpOkMeta k := by decide +kernel
private theorem opOk0_all : ∀ k < 104, OpOk0 k := by decide +kernel
private theorem opOk1_all : ∀ k < 104, OpOk1 k := by decide +kernel
private theorem opOk2_all : ∀ k < 104, OpOk2 k := by decide +kernel
private theorem opOk3_all : ∀ k < 104, OpOk3 k := by decide +kernel
private theorem opOk4_all : ∀ k < 104, OpOk4 k := by decide +kernel

theorem opOk_all : ∀ k < 104, OpOk k := fun k hk =>
  ⟨opOkMeta_all k hk, opOk0_all k hk, opOk1_all k hk, opOk2_all k hk, opOk3_all k hk, opOk4_all k hk⟩

/-! ### Symbolic blocks (`38` instructions) -/

private def rnBlkInit    : List (BitVec 32) := (rodecNibCode.drop 0).take 5
private def rnBlkZero    : List (BitVec 32) := (rodecNibCode.drop 5).take 1
private def rnBlkAcc     : List (BitVec 32) := (rodecNibCode.drop 7).take 4
private def rnBlkTest    : List (BitVec 32) := (rodecNibCode.drop 11).take 2
private def rnBlkOff     : List (BitVec 32) := (rodecNibCode.drop 13).take 3
private def rnBlkSub     : List (BitVec 32) := (rodecNibCode.drop 16).take 1
private def rnBlkBne     : List (BitVec 32) := (rodecNibCode.drop 18).take 1
private def rnBlkStep    : List (BitVec 32) := (rodecNibCode.drop 19).take 1
private def rnBlkSt      : List (BitVec 32) := (rodecNibCode.drop 20).take 3
private def rnBlkJ5      : List (BitVec 32) := (rodecNibCode.drop 23).take 1
private def rnBlkNeg     : List (BitVec 32) := (rodecNibCode.drop 24).take 2
private def rnBlkRep     : List (BitVec 32) := (rodecNibCode.drop 26).take 2
private def rnBlkNibInit : List (BitVec 32) := (rodecNibCode.drop 28).take 1
private def rnBlkNibAnd  : List (BitVec 32) := (rodecNibCode.drop 30).take 1
private def rnBlkNibSh   : List (BitVec 32) := (rodecNibCode.drop 32).take 1
private def rnBlkNibBack : List (BitVec 32) := (rodecNibCode.drop 34).take 3
private def rnBlkNibEnd  : List (BitVec 32) := (rodecNibCode.drop 37).take 1

-- Split-layout blocks for verify (`isSg = false`) and sign (`isSg = true`)
-- sign layout (this tree): `blt t5, x0` back to `Rneg = R1 + 8`; `bltz t2` to `RnibLoop - 4`, then `sub a7` falls into `R1 + 20`
def rnBlkOffSg     : List (BitVec 32) := [0x00329293#32, 0x15028f13#32, 0xfc0f46e3#32]
def rnBlkNegSg     : List (BitVec 32) := [0x058f0393#32, 0x5203c4e3#32]
def rnBlkNegSgJ    : List (BitVec 32) := [0x1c40106f#32]
def rnBlkRepSg     : List (BitVec 32) := [0x41e308b3#32]
def rnBlkNibInitVf : List (BitVec 32) := [0x407303b3#32]
def rnBlkNibEndVf  : List (BitVec 32) := [0xf9c360e3#32]
def rnBlkNibEndSg  : List (BitVec 32) := [0xabc36e63#32]
def rnBlkNibLoop   : List (BitVec 32) := (rodecNibCode.drop 29).take 8

shrincs_block rnSymOffSg     := symRun {} rnBlkOffSg     0x1000#64 4
shrincs_block rnSymNegSg     := symRun {} rnBlkNegSg     0x1000#64 3
shrincs_block rnSymNegSgJ    := symRun {} rnBlkNegSgJ    0x1000#64 2
shrincs_block rnSymRepSg     := symRun {} rnBlkRepSg     0x1000#64 2
shrincs_block rnSymNibInitVf := symRun {} rnBlkNibInitVf 0x1000#64 3
shrincs_block rnSymNibEndVf  := symRun {} rnBlkNibEndVf  0x1000#64 2
shrincs_block rnSymNibEndSg  := symRun {} rnBlkNibEndSg  0x1000#64 2

private theorem rnIndepOffSg     : allPcIndep rnBlkOffSg     = true := rfl
private theorem rnIndepNegSg     : allPcIndep rnBlkNegSg     = true := rfl
private theorem rnIndepNegSgJ    : allPcIndep rnBlkNegSgJ    = true := rfl
private theorem rnIndepRepSg     : allPcIndep rnBlkRepSg     = true := rfl
private theorem rnIndepNibInitVf : allPcIndep rnBlkNibInitVf = true := rfl
private theorem rnIndepNibEndVf  : allPcIndep rnBlkNibEndVf  = true := rfl
private theorem rnIndepNibEndSg  : allPcIndep rnBlkNibEndSg  = true := rfl

private theorem rnPresOffSg     : regFilePreserved [.x5, .x30] rnSymOffSg.res.st.regs = true := rfl
private theorem rnPresNegSg     : regFilePreserved [.x7] rnSymNegSg.res.st.regs = true := rfl
private theorem rnPresNegSgJ    : regFilePreserved [] rnSymNegSgJ.res.st.regs = true := rfl
private theorem rnPresRepSg     : regFilePreserved [.x17] rnSymRepSg.res.st.regs = true := rfl
private theorem rnPresNibInitVf : regFilePreserved [.x7] rnSymNibInitVf.res.st.regs = true := rfl
private theorem rnPresNibEndVf  : regFilePreserved [] rnSymNibEndVf.res.st.regs = true := rfl
private theorem rnPresNibEndSg  : regFilePreserved [] rnSymNibEndSg.res.st.regs = true := rfl

private theorem rnMemOffSg     : rnSymOffSg.res.st.mem = [] := rfl
private theorem rnMemNegSg     : rnSymNegSg.res.st.mem = [] := rfl
private theorem rnMemNegSgJ    : rnSymNegSgJ.res.st.mem = [] := rfl
private theorem rnMemRepSg     : rnSymRepSg.res.st.mem = [] := rfl
private theorem rnMemNibInitVf : rnSymNibInitVf.res.st.mem = [] := rfl
private theorem rnMemNibEndVf  : rnSymNibEndVf.res.st.mem = [] := rfl
private theorem rnMemNibEndSg  : rnSymNibEndSg.res.st.mem = [] := rfl

/-- Split code placement for verify (`isSg = false`) and sign (`isSg = true`). -/
structure SplitCode (image : Image) (R1 Rneg RnibLoop RnibEnd : Word) (isSg : Bool) : Prop where
  init    : CodeAt image R1 (rodecNibCode.take 13)
  off     : CodeAt image (R1 + 52#64) (if isSg then rnBlkOffSg else (rodecNibCode.drop 13).take 3)
  emit    : CodeAt image (R1 + 64#64) ((rodecNibCode.drop 16).take 8)
  neg     : CodeAt image Rneg (if isSg then rnBlkNegSg ++ rnBlkNegSgJ ++ rnBlkRepSg else (rodecNibCode.drop 24).take 4)
  nibInit : CodeAt image (if isSg then RnibLoop - 4#64 else R1 + 112#64) (if isSg then (rodecNibCode.drop 28).take 1 else rnBlkNibInitVf)
  nibLoop : CodeAt image RnibLoop rnBlkNibLoop
  nibEnd  : CodeAt image RnibEnd (if isSg then rnBlkNibEndSg else rnBlkNibEndVf)
  hRneg     : Rneg = if isSg then R1 - 0x4fc#64 else R1 + 96#64
  hRnibLoop : RnibLoop = if isSg then R1 + 0xcd4#64 else R1 - 0xffffffffffffff8c#64
  hRnibEnd  : RnibEnd = RnibLoop + 32#64

/-- Split code placement with the loop head at `R1 + 20` (the start-up words are run by the caller in the sign layout). -/
structure SplitCodeG (image : Image) (R1 Rneg RnibLoop RnibEnd : Word) (isSg : Bool) : Prop where
  head    : CodeAt image (R1 + 20#64) ((rodecNibCode.take 13).drop 5)
  off     : CodeAt image (R1 + 52#64) (if isSg then rnBlkOffSg else (rodecNibCode.drop 13).take 3)
  emit    : CodeAt image (R1 + 64#64) ((rodecNibCode.drop 16).take 8)
  neg     : CodeAt image Rneg (if isSg then rnBlkNegSg ++ rnBlkRepSg else (rodecNibCode.drop 24).take 4)
  nibInit : CodeAt image (if isSg then RnibLoop - 4#64 else R1 + 112#64) (if isSg then (rodecNibCode.drop 28).take 1 else rnBlkNibInitVf)
  nibLoop : CodeAt image RnibLoop rnBlkNibLoop
  nibEnd  : CodeAt image RnibEnd (if isSg then rnBlkNibEndSg else rnBlkNibEndVf)
  hRneg     : Rneg = if isSg then R1 + 8#64 else R1 + 96#64
  hRnibLoop : RnibLoop = if isSg then R1 + 0xd38#64 else R1 - 0xffffffffffffff8c#64
  hRnibEnd  : RnibEnd = RnibLoop + 32#64

shrincs_block rnSymInit    := symRun {} rnBlkInit    0x1000#64 6
shrincs_block rnSymZero    := symRun {} rnBlkZero    0x1000#64 2
shrincs_block rnSymAcc     := symRun {} rnBlkAcc     0x1000#64 5
shrincs_block rnSymTest    := symRun {} rnBlkTest    0x1000#64 3
shrincs_block rnSymOff     := symRun {} rnBlkOff     0x1000#64 4
shrincs_block rnSymSub     := symRun {} rnBlkSub     0x1000#64 2
shrincs_block rnSymBne     := symRun {} rnBlkBne     0x1000#64 2
shrincs_block rnSymStep    := symRun {} rnBlkStep    0x1000#64 2
shrincs_block rnSymSt      := symRun {} rnBlkSt      0x1000#64 4
shrincs_block rnSymJ5      := symRun {} rnBlkJ5      0x1000#64 2
shrincs_block rnSymNeg     := symRun {} rnBlkNeg     0x1000#64 3
shrincs_block rnSymRep     := symRun {} rnBlkRep     0x1000#64 3
shrincs_block rnSymNibInit := symRun {} rnBlkNibInit 0x1000#64 2
shrincs_block rnSymNibAnd  := symRun {} rnBlkNibAnd  0x1000#64 2
shrincs_block rnSymNibSh   := symRun {} rnBlkNibSh   0x1000#64 2
shrincs_block rnSymNibBack := symRun {} rnBlkNibBack 0x1000#64 4
shrincs_block rnSymNibEnd  := symRun {} rnBlkNibEnd  0x1000#64 2

private theorem rnIndepInit    : allPcIndep rnBlkInit    = true := rfl
private theorem rnIndepZero    : allPcIndep rnBlkZero    = true := rfl
private theorem rnIndepAcc     : allPcIndep rnBlkAcc     = true := rfl
private theorem rnIndepTest    : allPcIndep rnBlkTest    = true := rfl
private theorem rnIndepOff     : allPcIndep rnBlkOff     = true := rfl
private theorem rnIndepSub     : allPcIndep rnBlkSub     = true := rfl
private theorem rnIndepBne     : allPcIndep rnBlkBne     = true := rfl
private theorem rnIndepStep    : allPcIndep rnBlkStep    = true := rfl
private theorem rnIndepSt      : allPcIndep rnBlkSt      = true := rfl
private theorem rnIndepJ5      : allPcIndep rnBlkJ5      = true := rfl
private theorem rnIndepNeg     : allPcIndep rnBlkNeg     = true := rfl
private theorem rnIndepRep     : allPcIndep rnBlkRep     = true := rfl
private theorem rnIndepNibInit : allPcIndep rnBlkNibInit = true := rfl
private theorem rnIndepNibAnd  : allPcIndep rnBlkNibAnd  = true := rfl
private theorem rnIndepNibSh   : allPcIndep rnBlkNibSh   = true := rfl
private theorem rnIndepNibBack : allPcIndep rnBlkNibBack = true := rfl
private theorem rnIndepNibEnd  : allPcIndep rnBlkNibEnd  = true := rfl

abbrev rnClob : List Reg := [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31]

private theorem rnPresInit    : regFilePreserved [.x6, .x17, .x28, .x31] rnSymInit.res.st.regs = true := rfl
private theorem rnPresZero    : regFilePreserved [.x7] rnSymZero.res.st.regs = true := rfl
private theorem rnPresAcc     : regFilePreserved [.x2, .x7] rnSymAcc.res.st.regs = true := rfl
private theorem rnPresTest    : regFilePreserved [.x5] rnSymTest.res.st.regs = true := rfl
private theorem rnPresOff     : regFilePreserved [.x5, .x30] rnSymOff.res.st.regs = true := rfl
private theorem rnPresSub     : regFilePreserved [.x5] rnSymSub.res.st.regs = true := rfl
private theorem rnPresBne     : regFilePreserved [] rnSymBne.res.st.regs = true := rfl
private theorem rnPresStep    : regFilePreserved [.x5] rnSymStep.res.st.regs = true := rfl
private theorem rnPresSt      : regFilePreserved [.x6] rnSymSt.res.st.regs = true := rfl
private theorem rnPresJ5      : regFilePreserved [] rnSymJ5.res.st.regs = true := rfl
private theorem rnPresNeg     : regFilePreserved [.x7] rnSymNeg.res.st.regs = true := rfl
private theorem rnPresRep     : regFilePreserved [.x17] rnSymRep.res.st.regs = true := rfl
private theorem rnPresNibInit : regFilePreserved [.x7] rnSymNibInit.res.st.regs = true := rfl
private theorem rnPresNibAnd  : regFilePreserved [.x5] rnSymNibAnd.res.st.regs = true := rfl
private theorem rnPresNibSh   : regFilePreserved [.x29] rnSymNibSh.res.st.regs = true := rfl
private theorem rnPresNibBack : regFilePreserved [.x2, .x6] rnSymNibBack.res.st.regs = true := rfl
private theorem rnPresNibEnd  : regFilePreserved [] rnSymNibEnd.res.st.regs = true := rfl

private theorem rnMemInit    : rnSymInit.res.st.mem = [] := rfl
private theorem rnMemZero    : rnSymZero.res.st.mem = [] := rfl
private theorem rnMemAcc     : rnSymAcc.res.st.mem = [] := rfl
private theorem rnMemTest    : rnSymTest.res.st.mem = [] := rfl
private theorem rnMemOff     : rnSymOff.res.st.mem = [] := rfl
private theorem rnMemSub     : rnSymSub.res.st.mem = [] := rfl
private theorem rnMemBne     : rnSymBne.res.st.mem = [] := rfl
private theorem rnMemStep    : rnSymStep.res.st.mem = [] := rfl
private theorem rnMemJ5      : rnSymJ5.res.st.mem = [] := rfl
private theorem rnMemNeg     : rnSymNeg.res.st.mem = [] := rfl
private theorem rnMemRep     : rnSymRep.res.st.mem = [] := rfl
private theorem rnMemNibInit : rnSymNibInit.res.st.mem = [] := rfl
private theorem rnMemNibAnd  : rnSymNibAnd.res.st.mem = [] := rfl
private theorem rnMemNibSh   : rnSymNibSh.res.st.mem = [] := rfl
private theorem rnMemNibBack : rnSymNibBack.res.st.mem = [] := rfl
private theorem rnMemNibEnd  : rnSymNibEnd.res.st.mem = [] := rfl

/-! ### Low-level helpers -/

private theorem bv_reloc (R a b c : Word) (h : a + (b - 0x1000#64) = c) :
    a + ((R + b) - 0x1000#64) = R + c := by rw [← h]; bv_omega

private theorem hsub {image : Image} {R : Word} (h : CodeAt image (R + 20#64) ((rodecNibCode.take 13).drop 5))
    (i n : Nat) (hi : 5 ≤ i) (hn : i + n ≤ 13) :
    CodeAt image (R + BitVec.ofNat 64 (4 * i)) (((rodecNibCode.take 13).drop i).take n) := by
  have h2 := CodeAt.sub h (i - 5) n (by simp [rodecNibCode_len]; omega)
  have e1 : R + 20#64 + BitVec.ofNat 64 (4 * (i - 5)) = R + BitVec.ofNat 64 (4 * i) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : ((rodecNibCode.take 13).drop 5).drop (i - 5) = (rodecNibCode.take 13).drop i := by
    rw [List.drop_drop, show 5 + (i - 5) = i by omega]
  rw [e1, e2] at h2; exact h2

private theorem getByte_mem_congr {s t : MachineState} (hm : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    s.getByte a = t.getByte a := by unfold MachineState.getByte; rw [hm]

private theorem apart {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun hab => h (congrArg BitVec.toNat hab)

private theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0)
    (hra : a + 8 < 2 ^ 64) (w : Word)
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

private theorem lb_step {image : Image} {s : MachineState} {A : Nat}
    (hf : fetch image s = some (.base (.LB .x29 .x2 0#12)))
    (hA : s.getReg .x2 = BitVec.ofNat 64 A) (hlt : A < 0x1000000) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg .x29 = (s.getByte (BitVec.ofNat 64 A)).signExtend 64 ∧
      RegsPreserved [.x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [hA']; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by omega)
  have hs : ordinaryStep s (.base (.LB .x29 .x2 0#12)) =
      some ((s.setReg .x29 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b .x29 .x2 (signExtend12 0#12)) rfl s]; simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun _ => rfl⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]

private theorem ld_m8_step {image : Image} {s : MachineState} {A : Nat}
    (hf : fetch image s = some (.base (.LD .x5 .x5 0xff8#12)))
    (hA : s.getReg .x5 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 A)
    (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg .x5 = s.getMem (BitVec.ofNat 64 A) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg .x5 + signExtend12 0xff8#12 = BitVec.ofNat 64 A := by
    rw [show signExtend12 0xff8#12 = 0xfffffffffffffff8#64 from rfl]; exact hA
  have hv : accessValid (s.getReg .x5 + signExtend12 0xff8#12) 8 = true := by
    rw [hA']; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
  have hs : ordinaryStep s (.base (.LD .x5 .x5 0xff8#12)) =
      some ((s.setReg .x5 (s.getMem (s.getReg .x5 + signExtend12 0xff8#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d .x5 .x5 (signExtend12 0xff8#12)) rfl s]; simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun _ => rfl⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]

/-- Read `n ≥ 1` SLEB bytes starting at `j` from `pc = R + 4 * 6`, reaching `pc = R + 4 * 11`. -/
private theorem byte_loop {image : Image} {R : Word} (hcode : CodeAt image (R + 20#64) ((rodecNibCode.take 13).drop 5)) :
    ∀ (n j : Nat) (acc : Word) (s : MachineState), 0 < n → j + n ≤ 400 →
      (∀ k < n - 1, BitVec.slt (sbyte (j + k)) 0#64 = false) →
      BitVec.slt (sbyte (j + n - 1)) 0#64 = true →
      s.pc = R + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j) →
      s.getReg .x7 = acc →
      (∀ i, j ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) →
      ∃ t, Steps image s (5 * n) (5 * n) t ∧
        t.pc = R + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j + n) ∧
        t.getReg .x7 = accFrom acc j n ∧
        t.getReg .x29 = sbyte (j + n - 1) ∧
        (∀ a, t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x7, .x29] s t
  | 0, _, _, _, hpos, _, _, _, _, _, _, _ => absurd hpos (Nat.not_lt_zero _)
  | n + 1, j, acc, s, _, hle, hmid, hlast, hpc, hsp, hacc, hin => by
    have hf6 : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
      rw [CodeAt.fetch_at (hsub hcode 6 1 (by decide) (by decide)) 0 0x00010e83#32 rfl s (by rw [hpc]; bv_omega)]; rfl
    obtain ⟨s1, st1, hp1, h1_29, hr1, hm1⟩ := lb_step hf6 hsp (by omega)
    have hsb : s1.getReg .x29 = sbyte j := by rw [h1_29, hin j le_rfl (by omega)]; rfl
    have hp1' : s1.pc = R + BitVec.ofNat 64 (4 * 7) := by rw [hp1, hpc]; bv_omega
    have st2 := symRun_reloc rnSymAcc rnIndepAcc (hsub hcode 7 4 (by decide) (by decide)) s1 hp1' trivial
    set s2 := rnSymAcc.res.st.toState s1 (rnSymAcc.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs2
    have hr2 : RegsPreserved [.x2, .x7] s1 s2 := SymState.regsPreserved rnPresAcc s1 _
    have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rnMemAcc s1 _ a).trans (hm1 a)
    have h2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + (j + 1)) := by
      rw [hs2, SymState.toState_getReg]; simp only [rnSymAcc.res, RegFile.get, E.eval, BinOp.eval, hr1 .x2 (by decide), hsp, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h2_7 : s2.getReg .x7 = accStep acc j := by
      rw [hs2, SymState.toState_getReg]; simp only [rnSymAcc.res, RegFile.get, E.eval, BinOp.eval, hr1 .x7 (by decide), hacc, hsb]; rfl
    have h2_29 : s2.getReg .x29 = sbyte j := (hr2 .x29 (by decide)).trans hsb
    have hr12 : RegsPreserved [.x2, .x7, .x29] s s2 := RegsPreserved.trans hr1 hr2 (by decide) (by decide)
    cases n with
    | zero =>
      have hslt : BitVec.slt (sbyte j) 0#64 = true := by simpa using hlast
      have hp2 : s2.pc = R + BitVec.ofNat 64 (4 * 11) := by
        rw [hs2, SymState.toState_pc]; simp only [rnSymAcc.res, E.eval, CmpOp.eval, BinOp.eval, hsb, hslt, Bool.not_true, Bool.false_eq_true, ite_false]
        exact bv_reloc _ _ _ _ (by decide)
      refine ⟨s2, Steps.of_eq (st1.trans st2) (by decide) (by decide), hp2, h2_2, h2_7, h2_29, hm2, hr12⟩
    | succ n' =>
      have hslt : BitVec.slt (sbyte j) 0#64 = false := by simpa using hmid 0 (by omega)
      have hp2 : s2.pc = R + BitVec.ofNat 64 (4 * 6) := by
        rw [hs2, SymState.toState_pc]; simp only [rnSymAcc.res, E.eval, CmpOp.eval, BinOp.eval, hsb, hslt, Bool.not_false, ite_true]
        exact bv_reloc _ _ _ _ (by decide)
      obtain ⟨t, stR, hpt, ht2, ht7, ht29, hmt, hrt⟩ :=
        byte_loop hcode (n' + 1) (j + 1) (accStep acc j) s2 (by omega) (by omega)
          (fun k hk => by rw [show j + 1 + k = j + (k + 1) by omega]; exact hmid (k + 1) (by omega))
          (by rw [show j + 1 + (n' + 1) - 1 = j + (n' + 1 + 1) - 1 by omega]; exact hlast)
          hp2 h2_2 h2_7 (fun i hi1 hi2 => (getByte_mem_congr hm2 _).trans (hin i (by omega) hi2))
      refine ⟨t, Steps.of_eq ((st1.trans st2).trans stR) (by change 1 + 4 + _ = _; omega) (by change 1 + 4 + _ = _; omega), hpt,
        by rw [ht2]; exact congrArg (BitVec.ofNat 64) (by omega),
        by rw [ht7]; rfl, by rw [ht29]; congr 1; omega,
        fun a => (hmt a).trans (hm2 a), rp_chain hr12 hrt⟩

/-- Start from `pc = R + 4 * 5` (`addi t2, x0, 0`) and read `n ≥ 1` SLEB bytes, reaching `pc = R + 4 * 11`. -/
private theorem read_code {image : Image} {R : Word} (hcode : CodeAt image (R + 20#64) ((rodecNibCode.take 13).drop 5))
    (n j : Nat) (s : MachineState) (hn : 0 < n) (hle : j + n ≤ 400)
    (hmid : ∀ k < n - 1, BitVec.slt (sbyte (j + k)) 0#64 = false)
    (hlast : BitVec.slt (sbyte (j + n - 1)) 0#64 = true)
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * 5))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j))
    (hin : ∀ i, j ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) :
    ∃ t, Steps image s (1 + 5 * n) (1 + 5 * n) t ∧
      t.pc = R + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + j + n) ∧
      t.getReg .x7 = accFrom 0#64 j n ∧
      t.getReg .x29 = sbyte (j + n - 1) ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x7, .x29] s t := by
  have st0 := symRun_reloc rnSymZero rnIndepZero (hsub hcode 5 1 (by decide) (by decide)) s hpc trivial
  set s0 := rnSymZero.res.st.toState s (rnSymZero.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs0
  have hp0 : s0.pc = R + BitVec.ofNat 64 (4 * 6) := by rw [hs0, SymState.toState_pc]; simp only [rnSymZero.res, E.eval]; exact bv_reloc _ _ _ _ (by decide)
  have hr0 : RegsPreserved [.x7] s s0 := SymState.regsPreserved rnPresZero s _
  have hm0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rnMemZero s _
  obtain ⟨t, stL, hpt, ht2, ht7, ht29, hmt, hrt⟩ :=
    byte_loop hcode n j 0#64 s0 hn hle hmid hlast hp0 ((hr0 .x2 (by decide)).trans hsp) (by rw [hs0, SymState.toState_getReg]; rfl)
      (fun i hi1 hi2 => (getByte_mem_congr hm0 _).trans (hin i hi1 hi2))
  exact ⟨t, Steps.of_eq (st0.trans stL) rfl rfl, hpt, ht2, ht7, ht29, fun a => (hmt a).trans (hm0 a), RegsPreserved.trans hr0 hrt (by decide) (by decide)⟩

/-- Execute one dword emit from `pc = R + 4 * 11` (either literal or copy/step), storing `roWords[d]` and stepping `t1 += 8`. -/
private theorem emit_word {image : Image} {R : Word} {isSg : Bool}
    (hinit : CodeAt image (R + 20#64) ((rodecNibCode.take 13).drop 5))
    (hoff : CodeAt image (R + 52#64) (if isSg then rnBlkOffSg else rnBlkOff))
    (hemit : CodeAt image (R + 64#64) ((rodecNibCode.drop 16).take 8))
    (d cp : Nat) (acc sb : Word) (a7v : Nat) (s : MachineState)
    (hd : d < 178) (ha7 : a7v ≤ 0x1000000)
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * 11))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d))
    (h7 : s.getReg .x7 = acc) (h29 : s.getReg .x29 = sb)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v) (h31 : s.getReg .x31 = 0x0300000000000000#64)
    (hprev : ∀ i < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0)
    (hspec : if cp = 0 then
        BitVec.ult (acc + 55#64) sb = true ∧ acc + 55#64 = roWords.getD d 0
      else
        1 ≤ cp ∧ cp ≤ d ∧
        BitVec.ult (acc + 55#64) sb = false ∧
        BitVec.slt (((acc + 55#64) <<< 3) + 336#64) 0#64 = false ∧
        BitVec.ofNat 64 (0xfffa70 + 8 * d) - (((acc + 55#64) <<< 3) + 336#64) + 0xfffffffffffffff8#64 =
          BitVec.ofNat 64 (0xfffa70 + 8 * (d - cp)) ∧
        (if cp = 1 then
          ((acc + 55#64) <<< 3) + 336#64 = 0#64 ∧ roWords.getD (d - 1) 0 + 0x0300000000000000#64 = roWords.getD d 0
        else
          ((acc + 55#64) <<< 3) + 336#64 ≠ 0#64 ∧ roWords.getD (d - cp) 0 = roWords.getD d 0)) :
    let kW := 2 + (if cp = 0 then 0 else if cp = 1 then 7 else 6) + 3
    ∃ t, Steps image s kW kW t ∧
      t.pc = (if 0xfffa70 + 8 * (d + 1) < a7v then R + BitVec.ofNat 64 (4 * 11) else R + BitVec.ofNat 64 (4 * 23)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * d)) = roWords.getD d 0 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfffa70 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x30] s t := by
  have stT := symRun_reloc rnSymTest rnIndepTest (hsub hinit 11 2 (by decide) (by decide)) s hpc trivial
  set s1 := rnSymTest.res.st.toState s (rnSymTest.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs1
  have hr1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved rnPresTest s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rnMemTest s _
  have h1_5 : s1.getReg .x5 = acc + 55#64 := by rw [hs1, SymState.toState_getReg]; simp only [rnSymTest.res, RegFile.get, E.eval, BinOp.eval, h7]
  -- Reach pc = R + 4 * 20 with x5 = roWords[d]
  have hPrep : ∃ u, Steps image s1 (if cp = 0 then 0 else if cp = 1 then 7 else 6) (if cp = 0 then 0 else if cp = 1 then 7 else 6) u ∧
      u.pc = R + BitVec.ofNat 64 (4 * 20) ∧ u.getReg .x5 = roWords.getD d 0 ∧
      (∀ a, u.getMem a = s1.getMem a) ∧ RegsPreserved [.x5, .x30] s1 u := by
    by_cases hcp0 : cp = 0
    · rw [if_pos hcp0] at hspec ⊢
      have hp1 : s1.pc = R + BitVec.ofNat 64 (4 * 20) := by
        rw [hs1, SymState.toState_pc]; simp only [rnSymTest.res, E.eval, CmpOp.eval, BinOp.eval, h7, h29, hspec.1, ite_true]
        exact bv_reloc _ _ _ _ (by decide)
      exact ⟨s1, Steps.refl _, hp1, h1_5.trans hspec.2, fun _ => rfl, fun _ _ => rfl⟩
    · rw [if_neg hcp0] at hspec ⊢
      obtain ⟨hcp1, hcple, hult, hslt, haddr, hval⟩ := hspec
      have hp1 : s1.pc = R + BitVec.ofNat 64 (4 * 13) := by
        rw [hs1, SymState.toState_pc]; simp only [rnSymTest.res, E.eval, CmpOp.eval, BinOp.eval, h7, h29, hult, Bool.false_eq_true, ite_false]
        exact bv_reloc _ _ _ _ (by decide)
      have hOffRun : ∃ s2, Steps image s1 3 3 s2 ∧ s2.pc = R + BitVec.ofNat 64 (4 * 16) ∧
          s2.getReg .x30 = ((acc + 55#64) <<< 3) + 336#64 ∧
          (∀ a, s2.getMem a = s1.getMem a) ∧ RegsPreserved [.x5, .x30] s1 s2 := by
        cases isSg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hoff
          have stO := symRun_reloc rnSymOff rnIndepOff hoff s1 hp1 trivial
          refine ⟨_, stO, ?_, ?_, SymState.memEq_of_nil rnMemOff s1 _, SymState.regsPreserved rnPresOff s1 _⟩
          · rw [SymState.toState_pc]; simp only [rnSymOff.res, E.eval, CmpOp.eval, BinOp.eval, h1_5, show (3#64 : Word).toNat % 64 = 3 from rfl, hslt, Bool.false_eq_true, ite_false]
            exact bv_reloc _ _ _ _ (by decide)
          · rw [SymState.toState_getReg]; simp only [rnSymOff.res, RegFile.get, E.eval, BinOp.eval, h1_5]; rfl
        · simp only [↓reduceIte] at hoff
          have stO := symRun_reloc rnSymOffSg rnIndepOffSg hoff s1 hp1 trivial
          refine ⟨_, stO, ?_, ?_, SymState.memEq_of_nil rnMemOffSg s1 _, SymState.regsPreserved rnPresOffSg s1 _⟩
          · rw [SymState.toState_pc]; simp only [rnSymOffSg.res, E.eval, CmpOp.eval, BinOp.eval, h1_5, show (3#64 : Word).toNat % 64 = 3 from rfl, hslt, Bool.false_eq_true, ite_false]
            exact bv_reloc _ _ _ _ (by decide)
          · rw [SymState.toState_getReg]; simp only [rnSymOffSg.res, RegFile.get, E.eval, BinOp.eval, h1_5]; rfl
      obtain ⟨s2, stO, hp2, h2_30, hm2, hr2⟩ := hOffRun
      have stSub := symRun_reloc rnSymSub rnIndepSub (CodeAt.sub hemit 0 1 (by decide)) s2 (by rw [hp2]; bv_omega) trivial
      set s3 := rnSymSub.res.st.toState s2 (rnSymSub.res.pc.eval s2 + (((R + 64#64) + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs3
      have hr3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved rnPresSub s2 _
      have hm3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rnMemSub s2 _
      have hp3 : s3.pc = R + BitVec.ofNat 64 (4 * 17) := by rw [hs3, SymState.toState_pc]; simp only [rnSymSub.res, E.eval]; bv_omega
      have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xfffa70 + 8 * d) - (((acc + 55#64) <<< 3) + 336#64) := by
        rw [hs3, SymState.toState_getReg]; simp only [rnSymSub.res, RegFile.get, E.eval, BinOp.eval, (hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans h6), h2_30]
      have hf17 : fetch image s3 = some (.base (.LD .x5 .x5 0xff8#12)) := by
        rw [CodeAt.fetch_at hemit 1 0xff82b283#32 rfl s3 (by rw [hp3]; bv_omega)]; rfl
      obtain ⟨s4, stLd, hp4, h4_5, hr4, hm4⟩ := ld_m8_step hf17 (by rw [h3_5]; exact haddr) (by omega) (by omega)
      have h4_5' : s4.getReg .x5 = roWords.getD (d - cp) 0 := by rw [h4_5, hm3, hm2, hm1]; exact hprev (d - cp) (by omega)
      have hp4' : s4.pc = R + BitVec.ofNat 64 (4 * 18) := by rw [hp4, hp3]; bv_omega
      have stBne := symRun_reloc rnSymBne rnIndepBne (CodeAt.sub hemit 2 1 (by decide)) s4 (by rw [hp4']; bv_omega) trivial
      set s5 := rnSymBne.res.st.toState s4 (rnSymBne.res.pc.eval s4 + (((R + 64#64) + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs5
      have hr5 : ∀ r, s5.getReg r = s4.getReg r := fun r => SymState.regsPreserved rnPresBne s4 _ r (by simp)
      have hm5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rnMemBne s4 _
      have h4_30 : s4.getReg .x30 = ((acc + 55#64) <<< 3) + 336#64 := (hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans h2_30)
      have hr25 : RegsPreserved [.x5, .x30] s1 s5 :=
        rp_chain (rp_chain (rp_chain hr2 (rp_sub hr3 (by decide))) (rp_sub hr4 (by decide))) (fun r _ => hr5 r)
      have hm25 : ∀ a, s5.getMem a = s1.getMem a := fun a => (hm5 a).trans ((hm4 a).trans ((hm3 a).trans (hm2 a)))
      by_cases hcp1e : cp = 1
      · rw [if_pos hcp1e] at hval ⊢
        have hp5 : s5.pc = R + BitVec.ofNat 64 (4 * 19) := by
          rw [hs5, SymState.toState_pc]; simp only [rnSymBne.res, E.eval, CmpOp.eval, BinOp.eval, h4_30, hval.1, bne_self_eq_false, Bool.false_eq_true, ite_false]
          bv_omega
        have stAdd := symRun_reloc rnSymStep rnIndepStep (CodeAt.sub hemit 3 1 (by decide)) s5 (by rw [hp5]; bv_omega) trivial
        set s6 := rnSymStep.res.st.toState s5 (rnSymStep.res.pc.eval s5 + (((R + 64#64) + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs6
        have hr6 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved rnPresStep s5 _
        have hm6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil rnMemStep s5 _
        refine ⟨s6, Steps.of_eq ((((stO.trans stSub).trans stLd).trans stBne).trans stAdd) rfl rfl,
          by rw [hs6, SymState.toState_pc]; simp only [rnSymStep.res, E.eval]; bv_omega,
          ?_, fun a => (hm6 a).trans (hm25 a), RegsPreserved.trans hr25 hr6 (by decide) (by decide)⟩
        have h5_5 : s5.getReg .x5 = roWords.getD (d - 1) 0 := by rw [hr5, h4_5', hcp1e]
        have h5_31 : s5.getReg .x31 = 0x0300000000000000#64 := (hr25 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans h31)
        rw [hs6, SymState.toState_getReg]; simp only [rnSymStep.res, RegFile.get, E.eval, BinOp.eval, h5_5, h5_31]
        exact hval.2
      · rw [if_neg hcp1e] at hval ⊢
        have hbne : ((((acc + 55#64) <<< 3) + 336#64) != 0#64) = true := bne_iff_ne.mpr hval.1
        have hp5 : s5.pc = R + BitVec.ofNat 64 (4 * 20) := by
          rw [hs5, SymState.toState_pc]; simp only [rnSymBne.res, E.eval, CmpOp.eval, BinOp.eval, h4_30, hbne, ite_true]
          bv_omega
        exact ⟨s5, Steps.of_eq (((stO.trans stSub).trans stLd).trans stBne) rfl rfl, hp5, (hr5 .x5).trans (h4_5'.trans hval.2), hm25, hr25⟩
  obtain ⟨u, stP, hpu, hu5, hmu, hru⟩ := hPrep
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) := (hru .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans h6)
  have hu17 : u.getReg .x17 = BitVec.ofNat 64 a7v := (hru .x17 (by decide)).trans ((hr1 .x17 (by decide)).trans h17)
  have stSt := symRun_reloc rnSymSt rnIndepSt (CodeAt.sub hemit 4 3 (by decide)) u (by rw [hpu]; bv_omega) (by
    simp only [Result.obligs, rnSymSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t := rnSymSt.res.st.toState u (rnSymSt.res.pc.eval u + (((R + 64#64) + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have hrt : RegsPreserved [.x6] u t := SymState.regsPreserved rnPresSt u _
  have hult : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + 8 * d) + 8#64) (BitVec.ofNat 64 a7v) = decide (0xfffa70 + 8 * (d + 1) < a7v) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  refine ⟨t, Steps.of_eq ((stT.trans stP).trans stSt) rfl rfl, ?_, ?_, ?_, ?_,
    rp_chain (rp_chain (rp_sub hr1 (by decide)) (rp_sub hru (by decide))) (rp_sub hrt (by decide))⟩
  · rw [ht, SymState.toState_pc]; simp only [rnSymSt.res, E.eval, CmpOp.eval, BinOp.eval, hu6, hu17, hult]
    by_cases hlt : 0xfffa70 + 8 * (d + 1) < a7v
    · simp only [hlt, decide_true, ite_true]; bv_omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rnSymSt.res, RegFile.get, E.eval, BinOp.eval, hu6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [ht, SymState.toState_getMem]; simp only [rnSymSt.res, memEval, Addr.eval, E.eval, hu6, hu5, BitVec.add_zero, ite_true]
  · intro a hne; rw [ht, SymState.toState_getMem]; simp only [rnSymSt.res, memEval, Addr.eval, E.eval, hu6, BitVec.add_zero, if_neg hne, hmu, hm1]

/-- Repeat loop: emit `rem ≥ 1` copies from `pc = R + 4 * 11`, ending at `pc = R + 4 * 23` with `t1 = 0xfffa70 + 8 * dEnd`. -/
private theorem rep_loop {image : Image} {R : Word} {isSg : Bool}
    (hinit : CodeAt image (R + 20#64) ((rodecNibCode.take 13).drop 5))
    (hoff : CodeAt image (R + 52#64) (if isSg then rnBlkOffSg else rnBlkOff))
    (hemit : CodeAt image (R + 64#64) ((rodecNibCode.drop 16).take 8)) :
    ∀ (rem d dEnd cp : Nat) (acc sb : Word) (s : MachineState), rem + d = dEnd → 0 < rem → dEnd ≤ 178 →
      s.pc = R + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d) →
      s.getReg .x7 = acc → s.getReg .x29 = sb →
      s.getReg .x17 = BitVec.ofNat 64 (0xfffa70 + 8 * dEnd) →
      s.getReg .x31 = 0x0300000000000000#64 →
      (∀ i < d, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) →
      (∀ k, d ≤ k → k < dEnd → if cp = 0 then
          BitVec.ult (acc + 55#64) sb = true ∧ acc + 55#64 = roWords.getD k 0
        else
          1 ≤ cp ∧ cp ≤ k ∧ BitVec.ult (acc + 55#64) sb = false ∧
          BitVec.slt (((acc + 55#64) <<< 3) + 336#64) 0#64 = false ∧
          BitVec.ofNat 64 (0xfffa70 + 8 * k) - (((acc + 55#64) <<< 3) + 336#64) + 0xfffffffffffffff8#64 =
            BitVec.ofNat 64 (0xfffa70 + 8 * (k - cp)) ∧
          (if cp = 1 then
            ((acc + 55#64) <<< 3) + 336#64 = 0#64 ∧ roWords.getD (k - 1) 0 + 0x0300000000000000#64 = roWords.getD k 0
          else
            ((acc + 55#64) <<< 3) + 336#64 ≠ 0#64 ∧ roWords.getD (k - cp) 0 = roWords.getD k 0)) →
      let stepK := 2 + (if cp = 0 then 0 else if cp = 1 then 7 else 6) + 3
      ∃ t, Steps image s (rem * stepK) (rem * stepK) t ∧
        t.pc = R + BitVec.ofNat 64 (4 * 23) ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * dEnd) ∧
        (∀ i < dEnd, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
        (∀ a : Word, a.toNat < 0xfffa70 + 8 * d ∨ 0xfffa70 + 8 * dEnd ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x30] s t
  | 0, _, _, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.not_lt_zero _)
  | rem + 1, d, dEnd, cp, acc, sb, s, hsum, _, hdE, hpc, h6, h7, h29, h17, h31, hprev, hsp => by
    obtain ⟨u, st1, hpu, hu6, hmw, hmo, hru⟩ :=
      emit_word hinit hoff hemit d cp acc sb (0xfffa70 + 8 * dEnd) s (by omega) (by omega) hpc h6 h7 h29 h17 h31 hprev (hsp d le_rfl (by omega))
    have hprev1 : ∀ i < d + 1, u.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0 := fun i hi => by
      by_cases hid : i = d
      · subst hid; exact hmw
      · rw [hmo _ (apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev i (by omega)
    cases rem with
    | zero =>
      have hd1 : d + 1 = dEnd := by omega
      rw [if_neg (by omega)] at hpu
      refine ⟨u, Steps.of_eq st1 (by omega) (by omega), hpu, by rw [hu6, hd1], by rwa [← hd1],
        fun a ha => hmo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hru⟩
    | succ rem' =>
      rw [if_pos (by omega)] at hpu
      obtain ⟨t, stR, hpt, ht6, hmt, hmoR, hrR⟩ :=
        rep_loop hinit hoff hemit (rem' + 1) (d + 1) dEnd cp acc sb u (by omega) (by omega) hdE hpu hu6
          ((hru .x7 (by decide)).trans h7) ((hru .x29 (by decide)).trans h29)
          ((hru .x17 (by decide)).trans h17) ((hru .x31 (by decide)).trans h31)
          hprev1 (fun k hk1 hk2 => hsp k (by omega) hk2)
      refine ⟨t, Steps.of_eq (st1.trans stR) (by ring) (by ring), hpt, ht6, hmt, ?_, RegsPreserved.trans hru hrR (fun _ h => h) (fun _ h => h)⟩
      intro a ha
      rw [hmoR a (by omega), hmo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]

/-- Single nibble-unpack iteration (`8` steps at `pc = RN`), unpacking 1 byte into 2 bytes. -/
private theorem nib_one {image : Image} {RN : Word} (hcode : CodeAt image RN rnBlkNibLoop)
    (src dst dstEnd : Nat) (b : BitVec 8) (s : MachineState)
    (hsrc : src < 0x1000000) (hdst : dst + 2 ≤ dstEnd) (hdE : dstEnd ≤ 0x1000000)
    (hpc : s.pc = RN)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 src)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 dst)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 dstEnd)
    (hb : s.getByte (BitVec.ofNat 64 src) = b) :
    ∃ t, Steps image s 8 8 t ∧
      t.pc = (if dst + 2 < dstEnd then RN else RN + 32#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + 1) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dst + 2) ∧
      t.getByte (BitVec.ofNat 64 dst) = NibbleTail.low b ∧
      t.getByte (BitVec.ofNat 64 (dst + 1)) = NibbleTail.high b ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 dst → a ≠ BitVec.ofNat 64 (dst + 1) → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < dst - dst % 8 ∨ dst + 2 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x29] s t := by
  have av (a : Word) (ha : a.toNat < 0x1000000) : accessValid a 1 = true :=
    accessValid_of_nat a 1 (by unfold MEMORY_BYTES; omega) (by omega)
  have hf0 : fetch image s = some (.base (.LBU .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 0 0x00014e83#32 rfl s (by rw [hpc]; bv_omega)]; rfl
  have hs0 := Steps.of_lbu hf0 (by rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact av _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  let s1 := (s.setReg .x29 (b.zeroExtend 64)).setPC (s.pc + 4#64)
  have hst0 : Steps image s 1 1 s1 := by
    have hsb : s.getByte (s.getReg .x2 + signExtend12 0#12) = b := by rw [h2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact hb
    simpa [s1, hsb] using hs0
  have hp1 : s1.pc = RN + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have hr1 : RegsPreserved [.x29] s s1 := fun r hr => by
    change ((s.setReg .x29 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have h1_29 : s1.getReg .x29 = b.zeroExtend 64 := by change ((s.setReg .x29 _).setPC _).getReg .x29 = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have st1 := symRun_reloc rnSymNibAnd rnIndepNibAnd (CodeAt.sub hcode 1 1 (by decide)) s1 hp1 trivial
  set s2 := rnSymNibAnd.res.st.toState s1 (rnSymNibAnd.res.pc.eval s1 + ((RN + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs2
  have hp2 : s2.pc = RN + BitVec.ofNat 64 (4 * 2) := by rw [hs2, SymState.toState_pc]; simp only [rnSymNibAnd.res, E.eval]; exact bv_reloc _ _ _ _ (by decide)
  have hr2 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved rnPresNibAnd s1 _
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rnMemNibAnd s1 _ a).trans rfl
  have h2_6 : s2.getReg .x6 = BitVec.ofNat 64 dst := ((hr2 .x6 (by decide)).trans (hr1 .x6 (by decide))).trans h6
  have h2_5 : (s2.getReg .x5).truncate 8 = NibbleTail.low b := by
    rw [hs2, SymState.toState_getReg]; simp only [rnSymNibAnd.res, RegFile.get, E.eval, BinOp.eval, h1_29]; exact NibbleTail.low_eq b
  have hf2 : fetch image s2 = some (.base (.SB .x6 .x5 0#12)) := by rw [CodeAt.fetch_at hcode 2 0x00530023#32 rfl s2 hp2]; rfl
  have hs2' := Steps.of_sb hf2 (by rw [h2_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact av _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  let s3 := (s2.setByte (BitVec.ofNat 64 dst) (NibbleTail.low b)).setPC (s2.pc + 4#64)
  have hst2 : Steps image s2 1 1 s3 := by simpa [s3, h2_6, h2_5, signExtend12] using hs2'
  have hp3 : s3.pc = RN + BitVec.ofNat 64 (4 * 3) := by change s2.pc + 4#64 = _; rw [hp2]; bv_omega
  have hr3 : ∀ r, s3.getReg r = s2.getReg r := fun _ => rfl
  have st3 := symRun_reloc rnSymNibSh rnIndepNibSh (CodeAt.sub hcode 3 1 (by decide)) s3 hp3 trivial
  set s4 := rnSymNibSh.res.st.toState s3 (rnSymNibSh.res.pc.eval s3 + ((RN + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs4
  have hp4 : s4.pc = RN + BitVec.ofNat 64 (4 * 4) := by rw [hs4, SymState.toState_pc]; simp only [rnSymNibSh.res, E.eval]; exact bv_reloc _ _ _ _ (by decide)
  have hr4 : RegsPreserved [.x29] s3 s4 := SymState.regsPreserved rnPresNibSh s3 _
  have hm4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rnMemNibSh s3 _
  have h4_6 : s4.getReg .x6 = BitVec.ofNat 64 dst := ((hr4 .x6 (by decide)).trans (hr3 .x6)).trans h2_6
  have h4_29 : (s4.getReg .x29).truncate 8 = NibbleTail.high b := by
    rw [hs4, SymState.toState_getReg]; simp only [rnSymNibSh.res, RegFile.get, E.eval, BinOp.eval, hr3, hr2 .x29 (by decide), h1_29]; exact NibbleTail.high_eq b
  have hf4 : fetch image s4 = some (.base (.SB .x6 .x29 1#12)) := by rw [CodeAt.fetch_at hcode 4 0x01d300a3#32 rfl s4 hp4]; rfl
  have hdst1 : BitVec.ofNat 64 dst + signExtend12 1#12 = BitVec.ofNat 64 (dst + 1) := by
    rw [show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hs4' := Steps.of_sb hf4 (by rw [h4_6, hdst1]; exact av _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  let s5 := (s4.setByte (BitVec.ofNat 64 (dst + 1)) (NibbleTail.high b)).setPC (s4.pc + 4#64)
  have hst4 : Steps image s4 1 1 s5 := by simpa [s5, h4_6, hdst1, h4_29] using hs4'
  have hp5 : s5.pc = RN + BitVec.ofNat 64 (4 * 5) := by change s4.pc + 4#64 = _; rw [hp4]; bv_omega
  have hr5 : ∀ r, s5.getReg r = s4.getReg r := fun _ => rfl
  have hr15 : RegsPreserved [.x5, .x29] s s5 :=
    rp_chain (rp_chain (rp_chain (rp_chain (rp_sub hr1 (by decide)) (rp_sub hr2 (by decide))) (fun r _ => hr3 r)) (rp_sub hr4 (by decide))) (fun r _ => hr5 r)
  have st5 := symRun_reloc rnSymNibBack rnIndepNibBack (CodeAt.sub hcode 5 3 (by decide)) s5 hp5 trivial
  set t := rnSymNibBack.res.st.toState s5 (rnSymNibBack.res.pc.eval s5 + ((RN + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with ht
  have hr6 : RegsPreserved [.x2, .x6] s5 t := SymState.regsPreserved rnPresNibBack s5 _
  have hm6 : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rnMemNibBack s5 _
  have h5_2 : s5.getReg .x2 = BitVec.ofNat 64 src := (hr15 .x2 (by decide)).trans h2
  have h5_6 : s5.getReg .x6 = BitVec.ofNat 64 dst := (hr15 .x6 (by decide)).trans h6
  have h5_7 : s5.getReg .x7 = BitVec.ofNat 64 dstEnd := (hr15 .x7 (by decide)).trans h7
  have hult : BitVec.ult (BitVec.ofNat 64 dst + 2#64) (BitVec.ofNat 64 dstEnd) = decide (dst + 2 < dstEnd) := by
    rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
    unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hne01 : BitVec.ofNat 64 dst ≠ BitVec.ofNat 64 (dst + 1) := apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)
  have h5_b : ∀ a, s5.getByte a = (s4.setByte (BitVec.ofNat 64 (dst + 1)) (NibbleTail.high b)).getByte a := fun _ => rfl
  have h3_b : ∀ a, s3.getByte a = (s2.setByte (BitVec.ofNat 64 dst) (NibbleTail.low b)).getByte a := fun _ => rfl
  have h5_m : ∀ a, s5.getMem a = (s4.setByte (BitVec.ofNat 64 (dst + 1)) (NibbleTail.high b)).getMem a := fun _ => rfl
  have h3_m : ∀ a, s3.getMem a = (s2.setByte (BitVec.ofNat 64 dst) (NibbleTail.low b)).getMem a := fun _ => rfl
  refine ⟨t, Steps.of_eq (((((hst0.trans st1).trans hst2).trans st3).trans hst4).trans st5) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    RegsPreserved.trans hr15 hr6 (by decide) (by decide)⟩
  · rw [ht, SymState.toState_pc]; simp only [rnSymNibBack.res, E.eval, CmpOp.eval, BinOp.eval, h5_6, h5_7, hult]
    by_cases hlt : dst + 2 < dstEnd
    · simp only [hlt, decide_true, ite_true]; bv_omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; exact bv_reloc _ _ _ _ (by decide)
  · rw [ht, SymState.toState_getReg]; simp only [rnSymNibBack.res, RegFile.get, E.eval, BinOp.eval, h5_2, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [ht, SymState.toState_getReg]; simp only [rnSymNibBack.res, RegFile.get, E.eval, BinOp.eval, h5_6, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
  · rw [getByte_mem_congr hm6, h5_b, getByte_setByte_ne _ _ _ _ hne01, getByte_mem_congr hm4, h3_b, getByte_setByte_eq]
  · rw [getByte_mem_congr hm6, h5_b, getByte_setByte_eq]
  · intro a hne0 hne1
    rw [getByte_mem_congr hm6, h5_b, getByte_setByte_ne _ _ _ _ hne1, getByte_mem_congr hm4, h3_b, getByte_setByte_ne _ _ _ _ hne0, getByte_mem_congr hm2]
  · intro a ha
    rw [hm6, h5_m,
        getMem_setByte_ne _ _ _ _ (apart (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        hm4, h3_m,
        getMem_setByte_ne _ _ _ _ (apart (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hm2]

/-- Nibble-unpack `rem ≥ 1` bytes from `src` to `dst` ending at `dstEnd = dst + 2 * rem`. -/
private theorem nib_loop {image : Image} {RN : Word} (hcode : CodeAt image RN rnBlkNibLoop) :
    ∀ (rem j dst0 src0 n : Nat) (s : MachineState), rem + j = 4 * n → 0 < rem →
      dst0 % 8 = 0 → dst0 + 8 * n ≤ 0x1000000 → src0 + 4 * n ≤ 0x1000000 →
      (∀ q, j ≤ q → q < 4 * n → dst0 + 2 * q + 2 ≤ src0 + q + 1) →
      s.pc = RN →
      s.getReg .x2 = BitVec.ofNat 64 (src0 + j) →
      s.getReg .x6 = BitVec.ofNat 64 (dst0 + 2 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (dst0 + 8 * n) →
      (∀ q, j ≤ q → q < 4 * n → s.getByte (BitVec.ofNat 64 (src0 + q)) = roNibData.getD (src0 - 0xfffe70 + q) 0#8) →
      0xfffe70 ≤ src0 →
      ∃ t, Steps image s (8 * rem) (8 * rem) t ∧
        t.pc = RN + 32#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (src0 + 4 * n) ∧
        t.getReg .x6 = BitVec.ofNat 64 (dst0 + 8 * n) ∧
        (∀ q, j ≤ q → q < 4 * n →
          t.getByte (BitVec.ofNat 64 (dst0 + 2 * q)) = NibbleTail.low (roNibData.getD (src0 - 0xfffe70 + q) 0#8) ∧
          t.getByte (BitVec.ofNat 64 (dst0 + 2 * q + 1)) = NibbleTail.high (roNibData.getD (src0 - 0xfffe70 + q) 0#8)) ∧
        (∀ a : Word, a.toNat < dst0 + 2 * j ∨ dst0 + 8 * n ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < dst0 ∨ dst0 + 8 * n ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x29] s t
  | 0, _, _, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.not_lt_zero _)
  | rem + 1, j, dst0, src0, n, s, hsum, _, hal, hdE, hsE, hmar, hpc, h2, h6, h7, hin, hlo => by
    obtain ⟨u, st1, hpu, hu2, hu6, hbl, hbh, hbo, hmo, hru⟩ :=
      nib_one hcode (src0 + j) (dst0 + 2 * j) (dst0 + 8 * n) (roNibData.getD (src0 - 0xfffe70 + j) 0#8) s
        (by omega) (by omega) hdE hpc h2 h6 h7 (hin j le_rfl (by omega))
    have hmo' : ∀ a : Word, a.toNat < dst0 ∨ dst0 + 8 * n ≤ a.toNat → u.getMem a = s.getMem a := fun a ha =>
      hmo a (by omega)
    cases rem with
    | zero =>
      have hj1 : j + 1 = 4 * n := by omega
      rw [if_neg (by omega)] at hpu
      refine ⟨u, Steps.of_eq st1 (by omega) (by omega), hpu,
        by rw [hu2]; exact congrArg (BitVec.ofNat 64) (by omega),
        by rw [hu6]; exact congrArg (BitVec.ofNat 64) (by omega), ?_, ?_, hmo', hru⟩
      · intro q hq1 hq2
        have hqj : q = j := by omega
        subst hqj; exact ⟨hbl, hbh⟩
      · intro a ha; exact hbo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)) (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    | succ rem' =>
      rw [if_pos (by omega)] at hpu
      have hin1 : ∀ q, j + 1 ≤ q → q < 4 * n → u.getByte (BitVec.ofNat 64 (src0 + q)) = roNibData.getD (src0 - 0xfffe70 + q) 0#8 := fun q hq1 hq2 => by
        have hm := hmar j le_rfl (by omega)
        rw [hbo _ (apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega))
                  (apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hin q (by omega) hq2
      obtain ⟨t, stR, hpt, ht2, ht6, hbt, hboR, hmoR, hrR⟩ :=
        nib_loop hcode (rem' + 1) (j + 1) dst0 src0 n u (by omega) (by omega) hal hdE hsE
          (fun q hq1 hq2 => hmar q (by omega) hq2) hpu
          (by rw [hu2]; exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hu6]; exact congrArg (BitVec.ofNat 64) (by omega))
          ((hru .x7 (by decide)).trans h7) hin1 hlo
      refine ⟨t, Steps.of_eq (st1.trans stR) (by omega) (by omega), hpt, ht2, ht6, ?_, ?_,
        fun a ha => (hmoR a ha).trans (hmo' a ha), RegsPreserved.trans hru hrR (fun _ h => h) (fun _ h => h)⟩
      · intro q hq1 hq2
        by_cases hqj : q = j
        · subst hqj
          constructor
          · rw [hboR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hbl
          · rw [hboR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hbh
        · exact hbt q (by omega) hq2
      · intro a ha
        rw [hboR a (by omega), hbo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)) (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]

/-- Execute `j loop` at `pc = R1 + 4 * 23`, returning to `pc = R1 + 4 * 5`. -/
private theorem j5_step {image : Image} {R1 : Word} (hemit : CodeAt image (R1 + 64#64) ((rodecNibCode.drop 16).take 8))
    (s : MachineState) (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 23)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = R1 + BitVec.ofNat 64 (4 * 5) ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have stJ := symRun_reloc rnSymJ5 rnIndepJ5 (CodeAt.sub hemit 7 1 (by decide)) s (by rw [hpc]; bv_omega) trivial
  refine ⟨_, stJ, ?_, fun r => SymState.regsPreserved rnPresJ5 s _ r (by simp), SymState.memEq_of_nil rnMemJ5 s _⟩
  rw [SymState.toState_pc]; simp only [rnSymJ5.res, E.eval]; bv_omega

/-- Execute `test + off` from `pc = R1 + 4 * 11` into `Rneg` when `ult = false` and `slt = true`. -/
private theorem to_neg {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg) (s : MachineState) (sb : Word)
    (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 11))
    (h7 : s.getReg .x7 = sb) (h29 : s.getReg .x29 = sb)
    (hult : BitVec.ult (sb + 55#64) sb = false)
    (hslt : BitVec.slt (((sb + 55#64) <<< 3) + 336#64) 0#64 = true) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = Rneg ∧
      t.getReg .x30 = ((sb + 55#64) <<< 3) + 336#64 ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x5, .x30] s t := by
  have stT := symRun_reloc rnSymTest rnIndepTest (hsub hc.head 11 2 (by decide) (by decide)) s hpc trivial
  set r2 := rnSymTest.res.st.toState s (rnSymTest.res.pc.eval s + ((R1 + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hr2
  have hp2 : r2.pc = R1 + 52#64 := by
    rw [hr2, SymState.toState_pc]; simp only [rnSymTest.res, E.eval, CmpOp.eval, BinOp.eval, h7, h29, hult, Bool.false_eq_true, ite_false]; bv_omega
  have hr2_5 : r2.getReg .x5 = sb + 55#64 := by rw [hr2, SymState.toState_getReg]; simp only [rnSymTest.res, RegFile.get, E.eval, BinOp.eval, h7]
  have hrr2 : RegsPreserved [.x5] s r2 := SymState.regsPreserved rnPresTest s _
  have hmr2 : ∀ a, r2.getMem a = s.getMem a := SymState.memEq_of_nil rnMemTest s _
  have hOff := hc.off; have hRn := hc.hRneg
  cases isSg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOff hRn
    have stO := symRun_reloc rnSymOff rnIndepOff hOff r2 hp2 trivial
    refine ⟨_, Steps.of_eq (stT.trans stO) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemOff r2 _ a).trans (hmr2 a),
      rp_chain (rp_sub hrr2 (by decide)) (SymState.regsPreserved rnPresOff r2 _)⟩
    · rw [SymState.toState_pc, hRn]; simp only [rnSymOff.res, E.eval, CmpOp.eval, BinOp.eval, hr2_5, show (3#64 : Word).toNat % 64 = 3 from rfl, hslt, ite_true]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymOff.res, RegFile.get, E.eval, BinOp.eval, hr2_5]; rfl
  · simp only [↓reduceIte] at hOff hRn
    have stO := symRun_reloc rnSymOffSg rnIndepOffSg hOff r2 hp2 trivial
    refine ⟨_, Steps.of_eq (stT.trans stO) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemOffSg r2 _ a).trans (hmr2 a),
      rp_chain (rp_sub hrr2 (by decide)) (SymState.regsPreserved rnPresOffSg r2 _)⟩
    · rw [SymState.toState_pc, hRn]; simp only [rnSymOffSg.res, E.eval, CmpOp.eval, BinOp.eval, hr2_5, show (3#64 : Word).toNat % 64 = 3 from rfl, hslt, ite_true]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymOffSg.res, RegFile.get, E.eval, BinOp.eval, hr2_5]; rfl

/-- Execute repeat header from `Rneg` to `R1 + 4 * 5` (`4` steps), setting `x17 = x6 - x30`. -/
private theorem neg_to_rep {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg) (s : MachineState) (offv : Word)
    (hpc : s.pc = Rneg) (h30 : s.getReg .x30 = offv) (hge : BitVec.slt (offv + 88#64) 0#64 = false) :
    ∃ t, Steps image s (negC isSg) (negC isSg) t ∧ t.pc = R1 + BitVec.ofNat 64 (4 * 5) ∧
      t.getReg .x17 = s.getReg .x6 - offv ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x7, .x17] s t := by
  have hNeg := hc.neg; have hRn := hc.hRneg
  cases isSg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hNeg hRn
    have stN := symRun_reloc rnSymNeg rnIndepNeg (CodeAt.sub hNeg 0 2 (by decide)) s (by rw [hpc]; bv_omega) trivial
    set r4 := rnSymNeg.res.st.toState s (rnSymNeg.res.pc.eval s + ((Rneg + 0#64) - 0x1000#64)) with hr4
    have hp4 : r4.pc = Rneg + 8#64 := by
      rw [hr4, SymState.toState_pc]; simp only [rnSymNeg.res, E.eval, CmpOp.eval, BinOp.eval, h30, hge, Bool.false_eq_true, ite_false]; bv_omega
    have hrr4 : RegsPreserved [.x7] s r4 := SymState.regsPreserved rnPresNeg s _
    have hmr4 : ∀ a, r4.getMem a = s.getMem a := SymState.memEq_of_nil rnMemNeg s _
    have stRp := symRun_reloc rnSymRep rnIndepRep (CodeAt.sub hNeg 2 2 (by decide)) r4 hp4 trivial
    refine ⟨_, Steps.of_eq (stN.trans stRp) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemRep r4 _ a).trans (hmr4 a),
      rp_chain (rp_sub hrr4 (by decide)) (rp_sub (SymState.regsPreserved rnPresRep r4 _) (by decide))⟩
    · rw [SymState.toState_pc, hRn]; simp only [rnSymRep.res, E.eval]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymRep.res, RegFile.get, E.eval, BinOp.eval, hrr4 .x6 (by decide), hrr4 .x30 (by decide), h30]
  · simp only [↓reduceIte] at hNeg hRn
    have stN := symRun_reloc rnSymNegSg rnIndepNegSg (CodeAt.sub hNeg 0 2 (by decide)) s (by rw [hpc]; bv_omega) trivial
    set r4 := rnSymNegSg.res.st.toState s (rnSymNegSg.res.pc.eval s + ((Rneg + 0#64) - 0x1000#64)) with hr4
    have hp4 : r4.pc = Rneg + 8#64 := by
      rw [hr4, SymState.toState_pc]; simp only [rnSymNegSg.res, E.eval, CmpOp.eval, BinOp.eval, h30, hge, Bool.false_eq_true, ite_false]; bv_omega
    have hrr4 : RegsPreserved [.x7] s r4 := SymState.regsPreserved rnPresNegSg s _
    have hmr4 : ∀ a, r4.getMem a = s.getMem a := SymState.memEq_of_nil rnMemNegSg s _
    have stRp := symRun_reloc rnSymRepSg rnIndepRepSg (CodeAt.sub hNeg 2 1 (by decide)) r4 hp4 trivial
    refine ⟨_, Steps.of_eq (stN.trans stRp) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemRepSg r4 _ a).trans (hmr4 a),
      rp_chain (rp_sub hrr4 (by decide)) (rp_sub (SymState.regsPreserved rnPresRepSg r4 _) (by decide))⟩
    · rw [SymState.toState_pc, hRn]; simp only [rnSymRepSg.res, E.eval]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymRepSg.res, RegFile.get, E.eval, BinOp.eval, hrr4 .x6 (by decide), hrr4 .x30 (by decide), h30]

/-- Execute nibble-run entry from `Rneg` to `RnibLoop` (`4` steps), setting `x7 = x6 - (offv + 88#64)`. -/
private theorem neg_to_nib {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg) (s : MachineState) (offv : Word)
    (hpc : s.pc = Rneg) (h30 : s.getReg .x30 = offv) (hlt : BitVec.slt (offv + 88#64) 0#64 = true) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = RnibLoop ∧
      t.getReg .x7 = s.getReg .x6 - (offv + 88#64) ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x7] s t := by
  have hNeg := hc.neg; have hNI := hc.nibInit; have hRn := hc.hRneg; have hRL := hc.hRnibLoop
  cases isSg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hNeg hNI hRn hRL
    have stN := symRun_reloc rnSymNeg rnIndepNeg (CodeAt.sub hNeg 0 2 (by decide)) s (by rw [hpc]; bv_omega) trivial
    set r4 := rnSymNeg.res.st.toState s (rnSymNeg.res.pc.eval s + ((Rneg + 0#64) - 0x1000#64)) with hr4
    have hp4 : r4.pc = R1 + 112#64 := by
      rw [hr4, SymState.toState_pc, hRn]; simp only [rnSymNeg.res, E.eval, CmpOp.eval, BinOp.eval, h30, hlt, ite_true]; bv_omega
    have hrr4 : RegsPreserved [.x7] s r4 := SymState.regsPreserved rnPresNeg s _
    have hmr4 : ∀ a, r4.getMem a = s.getMem a := SymState.memEq_of_nil rnMemNeg s _
    have hr4_7 : r4.getReg .x7 = offv + 88#64 := by rw [hr4, SymState.toState_getReg]; simp only [rnSymNeg.res, RegFile.get, E.eval, BinOp.eval, h30]
    have stNI := symRun_reloc rnSymNibInitVf rnIndepNibInitVf hNI r4 hp4 trivial
    refine ⟨_, Steps.of_eq (stN.trans stNI) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemNibInitVf r4 _ a).trans (hmr4 a),
      rp_chain hrr4 (SymState.regsPreserved rnPresNibInitVf r4 _)⟩
    · rw [SymState.toState_pc, hRL]; simp only [rnSymNibInitVf.res, E.eval]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymNibInitVf.res, RegFile.get, E.eval, BinOp.eval, hrr4 .x6 (by decide), hr4_7]
  · simp only [↓reduceIte] at hNeg hNI hRn hRL
    have stN := symRun_reloc rnSymNegSg rnIndepNegSg (CodeAt.sub hNeg 0 2 (by decide)) s (by rw [hpc]; bv_omega) trivial
    set r4 := rnSymNegSg.res.st.toState s (rnSymNegSg.res.pc.eval s + ((Rneg + 0#64) - 0x1000#64)) with hr4
    have hp4 : r4.pc = RnibLoop - 4#64 := by
      rw [hr4, SymState.toState_pc, hRn, hRL]; simp only [rnSymNegSg.res, E.eval, CmpOp.eval, BinOp.eval, h30, hlt, ite_true]; bv_omega
    have hrr4 : RegsPreserved [.x7] s r4 := SymState.regsPreserved rnPresNegSg s _
    have hmr4 : ∀ a, r4.getMem a = s.getMem a := SymState.memEq_of_nil rnMemNegSg s _
    have hr4_7 : r4.getReg .x7 = offv + 88#64 := by rw [hr4, SymState.toState_getReg]; simp only [rnSymNegSg.res, RegFile.get, E.eval, BinOp.eval, h30]
    have stNI := symRun_reloc rnSymNibInit rnIndepNibInit hNI r4 hp4 trivial
    refine ⟨_, Steps.of_eq (stN.trans stNI) rfl rfl, ?_, ?_, fun a => (SymState.memEq_of_nil rnMemNibInit r4 _ a).trans (hmr4 a),
      rp_chain hrr4 (SymState.regsPreserved rnPresNibInit r4 _)⟩
    · rw [SymState.toState_pc]; simp only [rnSymNibInit.res, E.eval]; bv_omega
    · rw [SymState.toState_getReg]; simp only [rnSymNibInit.res, RegFile.get, E.eval, BinOp.eval, hrr4 .x6 (by decide), hr4_7]

/-- Execute `bltu t1, t3, loop` at `RnibEnd` (`1` step). -/
private theorem nib_end_step {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg) (d1 : Nat) (s : MachineState)
    (hdle : d1 ≤ 178) (hpc : s.pc = RnibEnd)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d1))
    (h28 : s.getReg .x28 = 0x1000000#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if d1 < 178 then R1 + BitVec.ofNat 64 (4 * 5) else RnibEnd + 4#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hultE : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + 8 * d1)) 0x1000000#64 = decide (d1 < 178) := by
    unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt (by omega), show (0x1000000#64).toNat = 0x1000000 from rfl]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hNE := hc.nibEnd; have hRL := hc.hRnibLoop; have hRE := hc.hRnibEnd
  cases isSg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hNE hRL
    have stE := symRun_reloc rnSymNibEndVf rnIndepNibEndVf hNE s hpc trivial
    refine ⟨_, stE, ?_, fun r => SymState.regsPreserved rnPresNibEndVf s _ r (by simp), SymState.memEq_of_nil rnMemNibEndVf s _⟩
    rw [SymState.toState_pc]; simp only [rnSymNibEndVf.res, E.eval, CmpOp.eval, BinOp.eval, h6, h28, hultE]
    by_cases hlt : d1 < 178
    · simp only [hlt, decide_true, ite_true]; rw [hRE, hRL]; bv_omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; bv_omega
  · simp only [↓reduceIte] at hNE hRL
    have stE := symRun_reloc rnSymNibEndSg rnIndepNibEndSg hNE s hpc trivial
    refine ⟨_, stE, ?_, fun r => SymState.regsPreserved rnPresNibEndSg s _ r (by simp), SymState.memEq_of_nil rnMemNibEndSg s _⟩
    rw [SymState.toState_pc]; simp only [rnSymNibEndSg.res, E.eval, CmpOp.eval, BinOp.eval, h6, h28, hultE]
    by_cases hlt : d1 < 178
    · simp only [hlt, decide_true, ite_true]; rw [hRE, hRL]; bv_omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]; bv_omega

/-- Execute a single op `idx` (`idx < 104`), advancing `(d0, s0)` to `(d1, s1)`. -/
private theorem op_kind0 {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg)
    (idx a7v : Nat) (s : MachineState) (hidx : idx < 104) (hk0 : opKind idx = 0)
    (ha7 : a7v ≤ 0xfffa70 + 8 * opD idx)
    (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 5))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp idx))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD idx))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v)
    (h28 : s.getReg .x28 = 0x1000000#64)
    (h31 : s.getReg .x31 = 0x0300000000000000#64)
    (hprev : ∀ i < opD idx, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0)
    (hin : ∀ i, opSp idx ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) :
    ∃ a7v' u, a7v' ≤ 0xfffa70 + 8 * opD (idx + 1) ∧
      Steps image s (opSteps isSg idx) (opSteps isSg idx) u ∧
      u.pc = (if idx + 1 = 104 then RnibEnd + 4#64 else R1 + BitVec.ofNat 64 (4 * 5)) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp (idx + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD (idx + 1)) ∧
      u.getReg .x17 = BitVec.ofNat 64 a7v' ∧
      u.getReg .x28 = 0x1000000#64 ∧
      u.getReg .x31 = 0x0300000000000000#64 ∧
      (∀ i < opD (idx + 1), u.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
      (∀ i, opSp (idx + 1) ≤ i → i < 400 → u.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → u.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s u := by
  have hok := opOk_all idx hidx; dsimp only [OpOk, OpOkMeta, OpOk0] at hok
  obtain ⟨⟨hdlt, hdle, hslt, hsle, _, hend104, _⟩, h0, _, _, _, _⟩ := hok
  set d0 := opD idx; set d1 := opD (idx + 1); set s0 := opSp idx; set s1 := opSp (idx + 1)
  obtain ⟨hd1, hmid, hlast, hult, hval, hinp⟩ := h0 hk0
  have hne104 : idx + 1 ≠ 104 := fun h => by have := (hend104 h).1; omega
  obtain ⟨u1, stR, hp1, hu1_2, hu1_7, hu1_29, hmu1, hru1⟩ :=
    read_code hc.head (s1 - s0) s0 s (by omega) (by omega) hmid (by rw [show s0 + (s1 - s0) - 1 = s1 - 1 by omega]; exact hlast) hpc h2 hin
  have hu1_29' : u1.getReg .x29 = sbyte (s1 - 1) := by rwa [show s0 + (s1 - s0) - 1 = s1 - 1 by omega] at hu1_29
  obtain ⟨u2, stE, hp2, hu2_6, hmw, hmo, hru2⟩ :=
    emit_word hc.head hc.off hc.emit d0 0 (accFrom 0#64 s0 (s1 - s0)) (sbyte (s1 - 1)) a7v u1 (by omega) (by omega) hp1
      ((hru1 .x6 (by decide)).trans h6) hu1_7 hu1_29' ((hru1 .x17 (by decide)).trans h17) ((hru1 .x31 (by decide)).trans h31)
      (fun i hi => (hmu1 _).trans (hprev i hi)) (by rw [if_pos rfl]; exact ⟨hult, hval⟩)
  rw [if_neg (by omega)] at hp2
  obtain ⟨u, stJ, hpu, hru, hmu⟩ := j5_step hc.emit u2 hp2
  have hstepEq : 1 + 5 * (s1 - s0) + (2 + 0 + 3) + 1 = opSteps isSg idx := by unfold opSteps; dsimp only; rw [if_pos hk0]
  have hruAll : RegsPreserved rnClob s u :=
    rp_chain (rp_chain (rp_sub hru1 (by decide)) (rp_sub hru2 (by decide))) (fun r _ => hru r)
  refine ⟨a7v, u, by omega, Steps.of_eq ((stR.trans stE).trans stJ) hstepEq hstepEq,
    by rw [if_neg hne104]; exact hpu,
    by rw [hru, hru2 .x2 (by decide), hu1_2]; exact congrArg (BitVec.ofNat 64) (by omega),
    by rw [hru, hu2_6, hd1],
    by rw [hru, hru2 .x17 (by decide), hru1 .x17 (by decide), h17],
    by rw [hru, hru2 .x28 (by decide), hru1 .x28 (by decide), h28],
    by rw [hru, hru2 .x31 (by decide), hru1 .x31 (by decide), h31], ?_, ?_, ?_, hruAll⟩
  · intro i hi; rw [hmu]
    by_cases hid : i = d0
    · subst hid; exact hmw
    · rw [hmo _ (apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]; exact hprev i (by omega)
  · intro i hi1 hi2; unfold MachineState.getByte; rw [hmu, hmo _ (apart (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]; exact hin i (by omega) hi2
  · intro a ha; rw [hmu, hmo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]

private theorem op_kind1 {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg)
    (idx a7v : Nat) (s : MachineState) (hidx : idx < 104) (hk1 : opKind idx = 1)
    (ha7 : a7v ≤ 0xfffa70 + 8 * opD idx)
    (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 5))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp idx))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD idx))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v)
    (h28 : s.getReg .x28 = 0x1000000#64)
    (h31 : s.getReg .x31 = 0x0300000000000000#64)
    (hprev : ∀ i < opD idx, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0)
    (hin : ∀ i, opSp idx ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) :
    ∃ a7v' u, a7v' ≤ 0xfffa70 + 8 * opD (idx + 1) ∧
      Steps image s (opSteps isSg idx) (opSteps isSg idx) u ∧
      u.pc = (if idx + 1 = 104 then RnibEnd + 4#64 else R1 + BitVec.ofNat 64 (4 * 5)) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp (idx + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD (idx + 1)) ∧
      u.getReg .x17 = BitVec.ofNat 64 a7v' ∧
      u.getReg .x28 = 0x1000000#64 ∧
      u.getReg .x31 = 0x0300000000000000#64 ∧
      (∀ i < opD (idx + 1), u.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
      (∀ i, opSp (idx + 1) ≤ i → i < 400 → u.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → u.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s u := by
  have hok := opOk_all idx hidx; dsimp only [OpOk, OpOkMeta, OpOk1] at hok
  obtain ⟨⟨hdlt, hdle, hslt, hsle, _, hend104, _⟩, _, h1, _, _, _⟩ := hok
  set d0 := opD idx; set d1 := opD (idx + 1); set s0 := opSp idx; set s1 := opSp (idx + 1); set cp := opCp idx
  obtain ⟨hd1, hs1e, hcp1, hcple, hsb, hult, hslt, haddr, hval1, hval2, hinp⟩ := h1 hk1
  have hne104 : idx + 1 ≠ 104 := fun h => by have := (hend104 h).1; omega
  obtain ⟨u1, stR, hp1, hu1_2, hu1_7, hu1_29, hmu1, hru1⟩ :=
    read_code hc.head 1 s0 s (by decide) (by omega) (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hsb) hpc h2 hin
  have hu1_7' : u1.getReg .x7 = sbyte s0 := hu1_7.trans (accFrom_one s0)
  obtain ⟨u2, stE, hp2, hu2_6, hmw, hmo, hru2⟩ :=
    emit_word hc.head hc.off hc.emit d0 cp (sbyte s0) (sbyte s0) a7v u1 (by omega) (by omega) hp1
      ((hru1 .x6 (by decide)).trans h6) hu1_7' (by simpa using hu1_29) ((hru1 .x17 (by decide)).trans h17) ((hru1 .x31 (by decide)).trans h31)
      (fun i hi => (hmu1 _).trans (hprev i hi))
      (by rw [if_neg (by omega)]; refine ⟨hcp1, hcple, hult, hslt, haddr, ?_⟩; split <;> [exact hval1 ‹_›; exact hval2 ‹_›])
  rw [if_neg (by omega)] at hp2
  obtain ⟨u, stJ, hpu, hru, hmu⟩ := j5_step hc.emit u2 hp2
  have hstepEq : 1 + 5 * 1 + (2 + (if cp = 0 then 0 else if cp = 1 then 7 else 6) + 3) + 1 = opSteps isSg idx := by
    have hk0 : opKind idx ≠ 0 := by omega
    have hcp0 : cp ≠ 0 := by omega
    unfold opSteps; dsimp only; rw [if_neg hcp0, if_neg hk0, if_pos hk1]; split <;> omega
  have hruAll : RegsPreserved rnClob s u :=
    rp_chain (rp_chain (rp_sub hru1 (by decide)) (rp_sub hru2 (by decide))) (fun r _ => hru r)
  refine ⟨a7v, u, by omega, Steps.of_eq ((stR.trans stE).trans stJ) hstepEq hstepEq,
    by rw [if_neg hne104]; exact hpu,
    by rw [hru, hru2 .x2 (by decide), hu1_2, hs1e]; exact congrArg (BitVec.ofNat 64) (by omega),
    by rw [hru, hu2_6, hd1],
    by rw [hru, hru2 .x17 (by decide), hru1 .x17 (by decide), h17],
    by rw [hru, hru2 .x28 (by decide), hru1 .x28 (by decide), h28],
    by rw [hru, hru2 .x31 (by decide), hru1 .x31 (by decide), h31], ?_, ?_, ?_, hruAll⟩
  · intro i hi; rw [hmu]
    by_cases hid : i = d0
    · subst hid; exact hmw
    · rw [hmo _ (apart (by rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]; exact hprev i (by omega)
  · intro i hi1 hi2; unfold MachineState.getByte; rw [hmu, hmo _ (apart (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]; exact hin i (by omega) hi2
  · intro a ha; rw [hmu, hmo a (apart (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1]

private theorem op_kind23 {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg)
    (idx a7v : Nat) (s : MachineState) (hidx : idx < 104) (hk23 : opKind idx = 2 ∨ opKind idx = 3)
    (ha7 : a7v ≤ 0xfffa70 + 8 * opD idx)
    (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 5))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp idx))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD idx))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v)
    (h28 : s.getReg .x28 = 0x1000000#64)
    (h31 : s.getReg .x31 = 0x0300000000000000#64)
    (hprev : ∀ i < opD idx, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0)
    (hin : ∀ i, opSp idx ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) :
    ∃ a7v' u, a7v' ≤ 0xfffa70 + 8 * opD (idx + 1) ∧
      Steps image s (opSteps isSg idx) (opSteps isSg idx) u ∧
      u.pc = (if idx + 1 = 104 then RnibEnd + 4#64 else R1 + BitVec.ofNat 64 (4 * 5)) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp (idx + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD (idx + 1)) ∧
      u.getReg .x17 = BitVec.ofNat 64 a7v' ∧
      u.getReg .x28 = 0x1000000#64 ∧
      u.getReg .x31 = 0x0300000000000000#64 ∧
      (∀ i < opD (idx + 1), u.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
      (∀ i, opSp (idx + 1) ≤ i → i < 400 → u.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → u.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s u := by
  have hok := opOk_all idx hidx; dsimp only [OpOk, OpOkMeta, OpOk2, OpOk3] at hok
  obtain ⟨⟨hdlt, hdle, hslt, hsle, _, hend104, _⟩, _, _, h2k, h3k, _⟩ := hok
  set d0 := opD idx; set d1 := opD (idx + 1); set s0 := opSp idx; set s1 := opSp (idx + 1); set cp := opCp idx
  have hne104 : idx + 1 ≠ 104 := fun h => by have := (hend104 h).1; omega
  have hHdr : BitVec.slt (sbyte s0) 0#64 = true ∧ BitVec.ult (sbyte s0 + 55#64) (sbyte s0) = false ∧
      BitVec.slt (((sbyte s0 + 55#64) <<< 3) + 336#64) 0#64 = true ∧
      BitVec.slt ((((sbyte s0 + 55#64) <<< 3) + 336#64) + 88#64) 0#64 = false ∧
      BitVec.ofNat 64 (0xfffa70 + 8 * d0) - (((sbyte s0 + 55#64) <<< 3) + 336#64) = BitVec.ofNat 64 (0xfffa70 + 8 * d1) := by
    rcases hk23 with hk2 | hk3
    · have hb := h2k hk2; exact ⟨hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩
    · have hb := h3k hk3; exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hsb0, hult0, hslt0, hge0, ha7eq⟩ := hHdr
  obtain ⟨r1, stR0, hpr1, hr1_2, hr1_7, hr1_29, hmr1, hrr1⟩ :=
    read_code hc.head 1 s0 s (by decide) (by omega) (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hsb0) hpc h2 hin
  have hr1_7' : r1.getReg .x7 = sbyte s0 := hr1_7.trans (accFrom_one s0)
  obtain ⟨r3, stTN, hpr3, hr3_30, hmr3, hrr3⟩ := to_neg hc r1 (sbyte s0) hpr1 hr1_7' (by simpa using hr1_29) hult0 hslt0
  obtain ⟨r5, stNR, hpr5, hr5_17', hmr5', hrr5⟩ := neg_to_rep hc r3 (((sbyte s0 + 55#64) <<< 3) + 336#64) hpr3 hr3_30 hge0
  have hmr5 : ∀ a, r5.getMem a = s.getMem a := fun a => (hmr5' a).trans ((hmr3 a).trans (hmr1 a))
  have hrrAll : RegsPreserved rnClob s r5 :=
    rp_chain (rp_chain (rp_sub hrr1 (by decide)) (rp_sub hrr3 (by decide))) (rp_sub hrr5 (by decide))
  have hr5_2 : r5.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + (s0 + 1)) := by
    rw [hrr5 .x2 (by decide), hrr3 .x2 (by decide), hr1_2]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hr5_6 : r5.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d0) :=
    (hrr5 .x6 (by decide)).trans ((hrr3 .x6 (by decide)).trans ((hrr1 .x6 (by decide)).trans h6))
  have hr5_17 : r5.getReg .x17 = BitVec.ofNat 64 (0xfffa70 + 8 * d1) := by
    rw [hr5_17', hrr3 .x6 (by decide), hrr1 .x6 (by decide), h6]; exact ha7eq
  have hr5_28 : r5.getReg .x28 = 0x1000000#64 :=
    (hrr5 .x28 (by decide)).trans ((hrr3 .x28 (by decide)).trans ((hrr1 .x28 (by decide)).trans h28))
  have hr5_31 : r5.getReg .x31 = 0x0300000000000000#64 :=
    (hrr5 .x31 (by decide)).trans ((hrr3 .x31 (by decide)).trans ((hrr1 .x31 (by decide)).trans h31))
  have stHdr : Steps image s (11 + negC isSg) (11 + negC isSg) r5 := Steps.of_eq ((stR0.trans stTN).trans stNR) (by omega) (by omega)
  rcases hk23 with hk2 | hk3
  · obtain ⟨hs1gt, hd2, _, _, _, _, _, hmid, hlast, hult, hvals, hinp⟩ := h2k hk2
    obtain ⟨u1, stRc, hp1, hu1_2, hu1_7, hu1_29, hmu1, hru1⟩ :=
      read_code hc.head (s1 - (s0 + 1)) (s0 + 1) r5 (by omega) (by omega) hmid
        (by rw [show s0 + 1 + (s1 - (s0 + 1)) - 1 = s1 - 1 by omega]; exact hlast) hpr5 hr5_2
        (fun i hi1 hi2 => (getByte_mem_congr hmr5 _).trans (hin i (by omega) hi2))
    have hu1_29' : u1.getReg .x29 = sbyte (s1 - 1) := by rwa [show s0 + 1 + (s1 - (s0 + 1)) - 1 = s1 - 1 by omega] at hu1_29
    obtain ⟨u2, stRep, hp2, hu2_6, hmw, hmo, hru2⟩ :=
      rep_loop hc.head hc.off hc.emit (d1 - d0) d0 d1 0 (accFrom 0#64 (s0 + 1) (s1 - (s0 + 1))) (sbyte (s1 - 1)) u1 (by omega) (by omega) hdle hp1
        ((hru1 .x6 (by decide)).trans hr5_6) hu1_7 hu1_29' ((hru1 .x17 (by decide)).trans hr5_17) ((hru1 .x31 (by decide)).trans hr5_31)
        (fun i hi => (hmu1 _).trans ((hmr5 _).trans (hprev i hi)))
        (fun k hk1 hk2 => by rw [if_pos rfl]; exact ⟨hult, by have := hvals (k - d0) (by omega); rwa [show d0 + (k - d0) = k by omega] at this⟩)
    obtain ⟨u, stJ, hpu, hru, hmu⟩ := j5_step hc.emit u2 hp2
    have hstepEq : (11 + negC isSg) + (1 + 5 * (s1 - (s0 + 1))) + (d1 - d0) * (2 + 0 + 3) + 1 = opSteps isSg idx := by
      unfold opSteps; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hk2]; omega
    refine ⟨0xfffa70 + 8 * d1, u, le_rfl, Steps.of_eq (((stHdr.trans stRc).trans stRep).trans stJ) hstepEq hstepEq,
      by rw [if_neg hne104]; exact hpu,
      by rw [hru, hru2 .x2 (by decide), hu1_2]; exact congrArg (BitVec.ofNat 64) (by omega),
      by rw [hru, hu2_6],
      by rw [hru, hru2 .x17 (by decide), hru1 .x17 (by decide), hr5_17],
      by rw [hru, hru2 .x28 (by decide), hru1 .x28 (by decide), hr5_28],
      by rw [hru, hru2 .x31 (by decide), hru1 .x31 (by decide), hr5_31],
      fun i hi => (hmu _).trans (hmw i hi),
      fun i hi1 hi2 => by unfold MachineState.getByte; rw [hmu, hmo _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1, hmr5]; exact hin i (by omega) hi2,
      fun a ha => (hmu a).trans ((hmo a (.inl (by omega))).trans ((hmu1 a).trans (hmr5 a))),
      rp_chain (rp_chain (rp_chain hrrAll (rp_sub hru1 (by decide))) (rp_sub hru2 (by decide))) (fun r _ => hru r)⟩
  · obtain ⟨hs1e, hd2, hcp1, hcple, _, _, _, _, _, hsb1, hult1, hslt1, hvals, hinp⟩ := h3k hk3
    obtain ⟨u1, stRc, hp1, hu1_2, hu1_7, hu1_29, hmu1, hru1⟩ :=
      read_code hc.head 1 (s0 + 1) r5 (by decide) (by omega) (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hsb1) hpr5 hr5_2
        (fun i hi1 hi2 => (getByte_mem_congr hmr5 _).trans (hin i (by omega) hi2))
    have hu1_7' : u1.getReg .x7 = sbyte (s0 + 1) := hu1_7.trans (accFrom_one (s0 + 1))
    obtain ⟨u2, stRep, hp2, hu2_6, hmw, hmo, hru2⟩ :=
      rep_loop hc.head hc.off hc.emit (d1 - d0) d0 d1 cp (sbyte (s0 + 1)) (sbyte (s0 + 1)) u1 (by omega) (by omega) hdle hp1
        ((hru1 .x6 (by decide)).trans hr5_6) hu1_7' (by simpa using hu1_29) ((hru1 .x17 (by decide)).trans hr5_17) ((hru1 .x31 (by decide)).trans hr5_31)
        (fun i hi => (hmu1 _).trans ((hmr5 _).trans (hprev i hi)))
        (fun k hk1 hk2 => by
          rw [if_neg (by omega)]
          have hv := hvals (k - d0) (by omega)
          rw [show d0 + (k - d0) = k by omega] at hv
          refine ⟨hcp1, by omega, hult1, hslt1, hv.1, ?_⟩
          split <;> [exact hv.2.1 ‹_›; exact hv.2.2 ‹_›])
    obtain ⟨u, stJ, hpu, hru, hmu⟩ := j5_step hc.emit u2 hp2
    have hstepEq : (11 + negC isSg) + (1 + 5 * 1) + (d1 - d0) * (2 + (if cp = 0 then 0 else if cp = 1 then 7 else 6) + 3) + 1 = opSteps isSg idx := by
      have hk0 : opKind idx ≠ 0 := by omega
      have hk1 : opKind idx ≠ 1 := by omega
      have hk2 : opKind idx ≠ 2 := by omega
      have hcp0 : cp ≠ 0 := by omega
      unfold opSteps; dsimp only; rw [if_neg hcp0, if_neg hk0, if_neg hk1, if_neg hk2, if_pos hk3]
    refine ⟨0xfffa70 + 8 * d1, u, le_rfl, Steps.of_eq (((stHdr.trans stRc).trans stRep).trans stJ) hstepEq hstepEq,
      by rw [if_neg hne104]; exact hpu,
      by rw [hru, hru2 .x2 (by decide), hu1_2]; exact congrArg (BitVec.ofNat 64) (by omega),
      by rw [hru, hu2_6],
      by rw [hru, hru2 .x17 (by decide), hru1 .x17 (by decide), hr5_17],
      by rw [hru, hru2 .x28 (by decide), hru1 .x28 (by decide), hr5_28],
      by rw [hru, hru2 .x31 (by decide), hru1 .x31 (by decide), hr5_31],
      fun i hi => (hmu _).trans (hmw i hi),
      fun i hi1 hi2 => by unfold MachineState.getByte; rw [hmu, hmo _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)), hmu1, hmr5]; exact hin i (by omega) hi2,
      fun a ha => (hmu a).trans ((hmo a (.inl (by omega))).trans ((hmu1 a).trans (hmr5 a))),
      rp_chain (rp_chain (rp_chain hrrAll (rp_sub hru1 (by decide))) (rp_sub hru2 (by decide))) (fun r _ => hru r)⟩

private theorem op_kind4 {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg)
    (idx a7v : Nat) (s : MachineState) (hidx : idx < 104) (hk4 : opKind idx = 4)
    (ha7 : a7v ≤ 0xfffa70 + 8 * opD idx)
    (hpc : s.pc = R1 + BitVec.ofNat 64 (4 * 5))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp idx))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD idx))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v)
    (h28 : s.getReg .x28 = 0x1000000#64)
    (h31 : s.getReg .x31 = 0x0300000000000000#64)
    (hprev : ∀ i < opD idx, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0)
    (hin : ∀ i, opSp idx ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) :
    ∃ a7v' u, a7v' ≤ 0xfffa70 + 8 * opD (idx + 1) ∧
      Steps image s (opSteps isSg idx) (opSteps isSg idx) u ∧
      u.pc = (if idx + 1 = 104 then RnibEnd + 4#64 else R1 + BitVec.ofNat 64 (4 * 5)) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp (idx + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD (idx + 1)) ∧
      u.getReg .x17 = BitVec.ofNat 64 a7v' ∧
      u.getReg .x28 = 0x1000000#64 ∧
      u.getReg .x31 = 0x0300000000000000#64 ∧
      (∀ i < opD (idx + 1), u.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
      (∀ i, opSp (idx + 1) ≤ i → i < 400 → u.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffa70 → u.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s u := by
  have hok := opOk_all idx hidx; dsimp only [OpOk, OpOkMeta, OpOk4] at hok
  obtain ⟨⟨hdlt, hdle, hslt, hsle, _, hend104, hendN⟩, _, _, _, _, h4k⟩ := hok
  set d0 := opD idx; set d1 := opD (idx + 1); set s0 := opSp idx; set s1 := opSp (idx + 1)
  obtain ⟨hs1e, hsb0, hult0, hslt0, hlt0, hdstE, hnibChk, hmar⟩ := h4k hk4
  obtain ⟨r1, stR0, hpr1, hr1_2, hr1_7, hr1_29, hmr1, hrr1⟩ :=
    read_code hc.head 1 s0 s (by decide) (by omega) (fun _ hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hsb0) hpc h2 hin
  have hr1_7' : r1.getReg .x7 = sbyte s0 := hr1_7.trans (accFrom_one s0)
  obtain ⟨r3, stTN, hpr3, hr3_30, hmr3, hrr3⟩ := to_neg hc r1 (sbyte s0) hpr1 hr1_7' (by simpa using hr1_29) hult0 hslt0
  obtain ⟨r5, stNN, hpr5, hr5_7', hmr5', hrr5⟩ := neg_to_nib hc r3 (((sbyte s0 + 55#64) <<< 3) + 336#64) hpr3 hr3_30 hlt0
  have hmr5 : ∀ a, r5.getMem a = s.getMem a := fun a => (hmr5' a).trans ((hmr3 a).trans (hmr1 a))
  have hrrAll : RegsPreserved rnClob s r5 :=
    rp_chain (rp_chain (rp_sub hrr1 (by decide)) (rp_sub hrr3 (by decide))) (rp_sub hrr5 (by decide))
  have hr5_2 : r5.getReg .x2 = BitVec.ofNat 64 ((0xfffe70 + s0 + 1) + 0) := by
    rw [hrr5 .x2 (by decide), hrr3 .x2 (by decide), hr1_2]
  have hr5_6 : r5.getReg .x6 = BitVec.ofNat 64 ((0xfffa70 + 8 * d0) + 2 * 0) := by
    rw [hrr5 .x6 (by decide), hrr3 .x6 (by decide), hrr1 .x6 (by decide), h6]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hr5_7 : r5.getReg .x7 = BitVec.ofNat 64 ((0xfffa70 + 8 * d0) + 8 * (d1 - d0)) := by
    rw [hr5_7', hrr3 .x6 (by decide), hrr1 .x6 (by decide), h6, hdstE]; exact congrArg (BitVec.ofNat 64) (by omega)
  obtain ⟨u1, stNL, hp1, hu1_2, hu1_6, hbt, hbo, hmo, hru1⟩ :=
    nib_loop hc.nibLoop (4 * (d1 - d0)) 0 (0xfffa70 + 8 * d0) (0xfffe70 + s0 + 1) (d1 - d0) r5 (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun q _ hq => hmar q hq)
      hpr5 hr5_2 hr5_6 hr5_7
      (fun q _ hq => by
        rw [getByte_mem_congr hmr5 _, show 0xfffe70 + s0 + 1 + q = 0xfffe70 + (s0 + 1 + q) by omega,
            show 0xfffe70 + s0 + 1 - 0xfffe70 + q = s0 + 1 + q by omega]
        exact hin (s0 + 1 + q) (by omega) (by omega))
      (by omega)
  have hu1_6' : u1.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * d1) := by rw [hu1_6]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hu1_28 : u1.getReg .x28 = 0x1000000#64 :=
    (hru1 .x28 (by decide)).trans ((hrr5 .x28 (by decide)).trans ((hrr3 .x28 (by decide)).trans ((hrr1 .x28 (by decide)).trans h28)))
  obtain ⟨u, stEnd, hpu, hru, hmu⟩ := nib_end_step hc d1 u1 hdle (hp1.trans hc.hRnibEnd.symm) hu1_6' hu1_28
  have hstepEq : (1 + 5 * 1 + 5 + 3) + 8 * (4 * (d1 - d0)) + 1 = opSteps isSg idx := by
    have hk0 : opKind idx ≠ 0 := by omega
    have hk1 : opKind idx ≠ 1 := by omega
    have hk2 : opKind idx ≠ 2 := by omega
    have hk3 : opKind idx ≠ 3 := by omega
    unfold opSteps; dsimp only; rw [if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3]; omega
  refine ⟨a7v, u, by omega, Steps.of_eq ((((stR0.trans stTN).trans stNN).trans stNL).trans stEnd) hstepEq hstepEq,
    ?_,
    by rw [hru, hu1_2]; exact congrArg (BitVec.ofNat 64) (by omega),
    by rw [hru, hu1_6'],
    by rw [hru, hru1 .x17 (by decide), hrr5 .x17 (by decide), hrr3 .x17 (by decide), hrr1 .x17 (by decide), h17],
    by rw [hru, hu1_28],
    by rw [hru, hru1 .x31 (by decide), hrr5 .x31 (by decide), hrr3 .x31 (by decide), hrr1 .x31 (by decide), h31],
    ?_, ?_, ?_,
    rp_chain (rp_chain hrrAll (rp_sub hru1 (by decide))) (fun r _ => hru r)⟩
  · by_cases h104 : idx + 1 = 104
    · rw [if_pos h104]; have hd1e := (hend104 h104).2.1; rw [hpu, if_neg (by omega)]
    · rw [if_neg h104]; have hd1lt := hendN h104; rw [hpu, if_pos hd1lt]
  · intro i hi; rw [hmu]
    by_cases hi0 : i < d0
    · rw [hmo _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hmr5]; exact hprev i hi0
    · apply wordOfBytes u1 (0xfffa70 + 8 * i) (by omega) (by omega)
      intro b hb8
      have hchk := hnibChk (i - d0) (by omega) (b / 2) (by omega)
      rw [show d0 + (i - d0) = i by omega] at hchk
      have hq := hbt (4 * (i - d0) + b / 2) (Nat.zero_le _) (by omega)
      rw [show 0xfffe70 + s0 + 1 - 0xfffe70 + (4 * (i - d0) + b / 2) = s0 + 1 + 4 * (i - d0) + b / 2 by omega] at hq
      by_cases hev : b % 2 = 0
      · rw [show 0xfffa70 + 8 * i + b = 0xfffa70 + 8 * d0 + 2 * (4 * (i - d0) + b / 2) by omega]
        exact hq.1.trans (by rw [show 2 * (b / 2) = b by omega] at hchk; exact hchk.1)
      · rw [show 0xfffa70 + 8 * i + b = 0xfffa70 + 8 * d0 + 2 * (4 * (i - d0) + b / 2) + 1 by omega]
        exact hq.2.trans (by rw [show 2 * (b / 2) + 1 = b by omega] at hchk; exact hchk.2)
  · intro i hi1 hi2
    rw [getByte_mem_congr hmu, hbo _ (.inr (by
      have hm0 := hmar (4 * (d1 - d0) - 1) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), getByte_mem_congr hmr5]
    exact hin i (by omega) hi2
  · intro a ha; rw [hmu, hmo a (.inl (by omega)), hmr5]

/-- Main op loop over remaining `rem` ops (`rem + idx = 104`, `0 < rem`). -/
private theorem op_loop {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg) :
    ∀ (rem idx : Nat) (a7v : Nat) (s : MachineState), rem + idx = 104 → 0 < rem →
      a7v ≤ 0xfffa70 + 8 * opD idx →
      s.pc = R1 + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp idx) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD idx) →
      s.getReg .x17 = BitVec.ofNat 64 a7v →
      s.getReg .x28 = 0x1000000#64 →
      s.getReg .x31 = 0x0300000000000000#64 →
      (∀ i < opD idx, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) →
      (∀ i, opSp idx ≤ i → i < 400 → s.getByte (BitVec.ofNat 64 (0xfffe70 + i)) = roNibData.getD i 0#8) →
      ∃ t, Steps image s (opStepsFrom isSg idx rem) (opStepsFrom isSg idx rem) t ∧
        t.pc = RnibEnd + 4#64 ∧
        t.getReg .x2 = 0x1000000#64 ∧
        t.getReg .x6 = 0x1000000#64 ∧
        (∀ i < 178, t.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * i)) = roWords.getD i 0) ∧
        (∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s.getMem a) ∧
        RegsPreserved rnClob s t
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.not_lt_zero _)
  | rem + 1, idx, a7v, s, hsum, _, ha7, hpc, h2, h6, h17, h28, h31, hprev, hin => by
    have hok := opOkMeta_all idx (by omega); dsimp only [OpOkMeta] at hok
    have hkle : opKind idx ≤ 4 := hok.2.2.2.2.1
    have hend104 := hok.2.2.2.2.2.1
    have hOne :=
      if hk0 : opKind idx = 0 then op_kind0 hc idx a7v s (by omega) hk0 ha7 hpc h2 h6 h17 h28 h31 hprev hin
      else if hk1 : opKind idx = 1 then op_kind1 hc idx a7v s (by omega) hk1 ha7 hpc h2 h6 h17 h28 h31 hprev hin
      else if hk23 : opKind idx = 2 ∨ opKind idx = 3 then op_kind23 hc idx a7v s (by omega) hk23 ha7 hpc h2 h6 h17 h28 h31 hprev hin
      else op_kind4 hc idx a7v s (by omega) (by omega) ha7 hpc h2 h6 h17 h28 h31 hprev hin
    obtain ⟨a7v', u, ha7', st1, hpu, hu2, hu6, hu17, hu28, hu31, hmw, hin1, hmo, hru⟩ := hOne
    cases rem with
    | zero =>
      have h104 : idx + 1 = 104 := by omega
      have he := hend104 h104
      rw [if_pos h104] at hpu
      refine ⟨u, Steps.of_eq st1 (by simp [opStepsFrom]) (by simp [opStepsFrom]), hpu,
        by rw [hu2, he.2.2], by rw [hu6, he.2.1],
        by rwa [← he.2.1], hmo, hru⟩
    | succ rem' =>
      have hne104 : idx + 1 ≠ 104 := by omega
      rw [if_neg hne104] at hpu
      obtain ⟨t, stR, hpt, ht2, ht6, hmt, hmoR, hrR⟩ :=
        op_loop hc (rem' + 1) (idx + 1) a7v' u (by omega) (by omega) ha7' hpu hu2 hu6 hu17 hu28 hu31 hmw hin1
      exact ⟨t, Steps.of_eq (st1.trans stR) (by simp [opStepsFrom]) (by simp [opStepsFrom]), hpt, ht2, ht6, hmt,
        fun a ha => (hmoR a ha).trans (hmo a ha), rp_chain hru hrR⟩

/-- Full split-code run (`3960` steps): expands `400` bytes at `[0xfffe70, 0x1000000)` into all `178` `roWords` at `[0xfffa70, 0x1000000)`. -/
theorem SplitCode.toG {image : Image} {R1 Rneg RnibLoop RnibEnd : Word}
    (hc : SplitCode image R1 Rneg RnibLoop RnibEnd false) : SplitCodeG image R1 Rneg RnibLoop RnibEnd false := by
  have h := CodeAt.sub hc.init 5 8 (by decide)
  have e : ((rodecNibCode.take 13).drop 5).take 8 = (rodecNibCode.take 13).drop 5 := rfl
  rw [e] at h
  exact ⟨h, hc.off, hc.emit, hc.neg, hc.nibInit, hc.nibLoop, hc.nibEnd, hc.hRneg, hc.hRnibLoop, hc.hRnibEnd⟩

theorem rodecNib_split {image : Image} {R1 Rneg RnibLoop RnibEnd : Word}
    (hc' : SplitCode image R1 Rneg RnibLoop RnibEnd false)
    (s : MachineState) (hpc : s.pc = R1) (hsp : s.getReg .x2 = 0xfffe70#64) (hin : LebAtN s) :
    ∃ t, Steps image s 3960 3960 t ∧
      t.pc = RnibEnd + 4#64 ∧
      t.getReg .x2 = 0x1000000#64 ∧
      t.getReg .x6 = 0x1000000#64 ∧
      RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s t := by
  have hc := hc'.toG
  have st0 := symRun_reloc rnSymInit rnIndepInit (CodeAt.sub hc'.init 0 5 (by decide)) s (by rw [hpc]; exact (BitVec.add_zero R1).symm) trivial
  set s0 := rnSymInit.res.st.toState s (rnSymInit.res.pc.eval s + ((R1 + 0#64) - 0x1000#64)) with hs0
  have hp0 : s0.pc = R1 + BitVec.ofNat 64 (4 * 5) := by rw [hs0, SymState.toState_pc]; simp only [rnSymInit.res, E.eval]; exact bv_reloc _ _ _ _ (by decide)
  have hr0 : RegsPreserved [.x6, .x17, .x28, .x31] s s0 := SymState.regsPreserved rnPresInit s _
  have hm0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rnMemInit s _
  have h0_2 : s0.getReg .x2 = BitVec.ofNat 64 (0xfffe70 + opSp 0) := (hr0 .x2 (by decide)).trans hsp
  have h0_6 : s0.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + 8 * opD 0) := by
    rw [hs0, SymState.toState_getReg]; simp only [rnSymInit.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have h0_17 : s0.getReg .x17 = BitVec.ofNat 64 0 := by rw [hs0, SymState.toState_getReg]; rfl
  have h0_28 : s0.getReg .x28 = 0x1000000#64 := by rw [hs0, SymState.toState_getReg]; rfl
  have h0_31 : s0.getReg .x31 = 0x0300000000000000#64 := by rw [hs0, SymState.toState_getReg]; rfl
  obtain ⟨t, stL, hpt, ht2, ht6, hmt, hmo, hrL⟩ :=
    op_loop hc 104 0 0 s0 rfl (by decide) (by decide) hp0 h0_2 h0_6 h0_17 h0_28 h0_31
      (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun i _ hi => (getByte_mem_congr hm0 _).trans ((hin i hi).trans (by rw [roNibData_eq_vfData])))
  refine ⟨t, Steps.of_eq (st0.trans stL) opStepsFrom_all opStepsFrom_all, hpt, ht2, ht6, ?_,
    fun a ha => (hmo a ha).trans (hm0 a), RegsPreserved.trans hr0 hrL (by decide) (by decide)⟩
  intro i hi; exact hmt i hi

/-- The loop of the decoder from its head `R1 + 20`, with the start-up registers set by the caller. -/
theorem rodecNib_loop {image : Image} {R1 Rneg RnibLoop RnibEnd : Word} {isSg : Bool}
    (hc : SplitCodeG image R1 Rneg RnibLoop RnibEnd isSg)
    (s : MachineState) (hpc : s.pc = R1 + 20#64) (hsp : s.getReg .x2 = 0xfffe70#64)
    (h6 : s.getReg .x6 = 0xfffa70#64) (a7v : Nat) (ha7 : a7v ≤ 0xfffa70) (h17 : s.getReg .x17 = BitVec.ofNat 64 a7v) (h28 : s.getReg .x28 = 0x1000000#64)
    (h31 : s.getReg .x31 = 0x0300000000000000#64) (hin : LebAtN s) :
    ∃ t, Steps image s (opStepsFrom isSg 0 104) (opStepsFrom isSg 0 104) t ∧
      t.pc = RnibEnd + 4#64 ∧
      t.getReg .x2 = 0x1000000#64 ∧
      t.getReg .x6 = 0x1000000#64 ∧
      RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = s.getMem a) ∧
      RegsPreserved rnClob s t := by
  obtain ⟨t, stL, hpt, ht2, ht6, hmt, hmo, hrL⟩ :=
    op_loop hc 104 0 a7v s rfl (by decide) (by rw [opD_0]; omega) hpc hsp h6 h17 h28 h31
      (fun i hi => absurd hi (Nat.not_lt_zero _))
      (fun i _ hi => (hin i hi).trans (by rw [roNibData_eq_vfData]))
  exact ⟨t, stL, hpt, ht2, ht6, fun i hi => hmt i hi, hmo, hrL⟩

end ShrincsGolfCandidate.S2769.Machine.RodecNib
