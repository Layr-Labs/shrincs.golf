import ShrincsGolfCandidate.Match.Machine.Defs

namespace ShrincsGolfCandidate.S2769.Machine.TailLZ

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The 120-byte compressed tail stream (last 120 bytes of `vfDataQ`). -/
def tailPl : List Byte := vfDataQ.drop 255

/-- Full decoded dictionary; the first 824 bytes precede the tail output. -/
def tailRaw : List Byte := roBytes

/-- Output offset at the start of token `k` (91 tokens, `tokDst 91 = 1424`). -/
def tokDsts : List Nat := [
  824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843,
  864, 865, 866, 867, 868, 869, 870, 871, 874, 897, 905, 906, 929, 930, 960, 965, 966, 967, 968, 969,
  970, 997, 1000, 1001, 1002, 1024, 1033, 1066, 1095, 1096, 1097, 1098, 1127, 1191, 1192, 1193, 1194, 1195, 1196, 1197,
  1198, 1199, 1204, 1205, 1217, 1236, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1290, 1291, 1292, 1293, 1294, 1295, 1296,
  1302, 1308, 1309, 1316, 1317, 1318, 1330, 1354, 1383, 1390, 1403, 1424]

/-- Input offset in `tailPl` at the start of token `k` (`tokSrc 93 = 121`). -/
def tokSrcs : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 37, 38, 40, 42, 43, 44, 45, 46,
  47, 49, 51, 52, 53, 55, 57, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 78, 79, 81, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99,
  101, 103, 104, 106, 107, 108, 110, 112, 114, 116, 118, 120]

def tokDst (k : Nat) : Nat := tokDsts.getD k 0
def tokSrc (k : Nat) : Nat := tokSrcs.getD k 0

/-- Exact step/cycle count of token `k` (unsplit or split). -/
def tokSteps (split : Bool) (k : Nat) : Nat :=
  let b := tailPl.getD (tokSrc k) 0#8
  if BitVec.slt (b.signExtend 64) 0#64 = true then
    (if split then 8 else 7) + 6 * (tokDst (k + 1) - tokDst k)
  else
    if split then 6 else 7

def tokStepsFrom (split : Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tokSteps split k + tokStepsFrom split (k + 1) n

theorem tailPl_len : tailPl.length = 120 := by decide +kernel
theorem tailRaw_len : tailRaw.length = 1424 := by decide +kernel
theorem tokDst_end : tokDst 91 = 1424 := by decide
theorem tokSrc_end : tokSrc 91 = 120 := by decide
theorem tailPl_get : ∀ i < 120, tailPl.getD i 0#8 = vfDataQ.getD (255 + i) 0#8 := by decide +kernel
theorem tokStepsFrom_unsplit : tokStepsFrom false 0 91 = 3865 := by decide +kernel
theorem tokStepsFrom_split : tokStepsFrom true 0 91 = 3832 := by decide +kernel

/-- Each token is well-formed, reproduces `tailRaw`, and never overwrites unread bytes of `tailPl` (for any `srcBase ≥ 0xffff87`). -/
abbrev TokOk (k : Nat) : Prop :=
  let d0 := tokDst k
  let d1 := tokDst (k + 1)
  let s0 := tokSrc k
  let s1 := tokSrc (k + 1)
  let b := tailPl.getD s0 0#8
  d0 < d1 ∧ d1 ≤ 1424 ∧ s0 < s1 ∧ s1 ≤ 120 ∧
  (s1 < 120 → 0xfffa70 + d1 ≤ 0xffff87 + s1) ∧
  (if BitVec.slt (b.signExtend 64) 0#64 = true then
    let dist := (tailPl.getD (s0 + 1) 0#8).toNat
    s1 = s0 + 2 ∧
    b.signExtend 64 = (0#64 : Word) - BitVec.ofNat 64 (d1 - d0) ∧
    d1 - d0 ≤ 128 ∧
    1 ≤ dist ∧ dist ≤ d0 ∧
    (∀ m ∈ List.range (d1 - d0), tailRaw.getD (d0 + m) 0#8 = tailRaw.getD (d0 + m - dist) 0#8)
  else
    s1 = s0 + 1 ∧ d1 = d0 + 1 ∧ tailRaw.getD d0 0#8 = b)

private theorem tokOk_00 : TokOk 0 := by decide +kernel
private theorem tokOk_01 : TokOk 1 := by decide +kernel
private theorem tokOk_02 : TokOk 2 := by decide +kernel
private theorem tokOk_03 : TokOk 3 := by decide +kernel
private theorem tokOk_04 : TokOk 4 := by decide +kernel
private theorem tokOk_05 : TokOk 5 := by decide +kernel
private theorem tokOk_06 : TokOk 6 := by decide +kernel
private theorem tokOk_07 : TokOk 7 := by decide +kernel
private theorem tokOk_08 : TokOk 8 := by decide +kernel
private theorem tokOk_09 : TokOk 9 := by decide +kernel
private theorem tokOk_10 : TokOk 10 := by decide +kernel
private theorem tokOk_11 : TokOk 11 := by decide +kernel
private theorem tokOk_12 : TokOk 12 := by decide +kernel
private theorem tokOk_13 : TokOk 13 := by decide +kernel
private theorem tokOk_14 : TokOk 14 := by decide +kernel
private theorem tokOk_15 : TokOk 15 := by decide +kernel
private theorem tokOk_16 : TokOk 16 := by decide +kernel
private theorem tokOk_17 : TokOk 17 := by decide +kernel
private theorem tokOk_18 : TokOk 18 := by decide +kernel
private theorem tokOk_19 : TokOk 19 := by decide +kernel
private theorem tokOk_20 : TokOk 20 := by decide +kernel
private theorem tokOk_21 : TokOk 21 := by decide +kernel
private theorem tokOk_22 : TokOk 22 := by decide +kernel
private theorem tokOk_23 : TokOk 23 := by decide +kernel
private theorem tokOk_24 : TokOk 24 := by decide +kernel
private theorem tokOk_25 : TokOk 25 := by decide +kernel
private theorem tokOk_26 : TokOk 26 := by decide +kernel
private theorem tokOk_27 : TokOk 27 := by decide +kernel
private theorem tokOk_28 : TokOk 28 := by decide +kernel
private theorem tokOk_29 : TokOk 29 := by decide +kernel
private theorem tokOk_30 : TokOk 30 := by decide +kernel
private theorem tokOk_31 : TokOk 31 := by decide +kernel
private theorem tokOk_32 : TokOk 32 := by decide +kernel
private theorem tokOk_33 : TokOk 33 := by decide +kernel
private theorem tokOk_34 : TokOk 34 := by decide +kernel
private theorem tokOk_35 : TokOk 35 := by decide +kernel
private theorem tokOk_36 : TokOk 36 := by decide +kernel
private theorem tokOk_37 : TokOk 37 := by decide +kernel
private theorem tokOk_38 : TokOk 38 := by decide +kernel
private theorem tokOk_39 : TokOk 39 := by decide +kernel
private theorem tokOk_40 : TokOk 40 := by decide +kernel
private theorem tokOk_41 : TokOk 41 := by decide +kernel
private theorem tokOk_42 : TokOk 42 := by decide +kernel
private theorem tokOk_43 : TokOk 43 := by decide +kernel
private theorem tokOk_44 : TokOk 44 := by decide +kernel
private theorem tokOk_45 : TokOk 45 := by decide +kernel
private theorem tokOk_46 : TokOk 46 := by decide +kernel
private theorem tokOk_47 : TokOk 47 := by decide +kernel
private theorem tokOk_48 : TokOk 48 := by decide +kernel
private theorem tokOk_49 : TokOk 49 := by decide +kernel
private theorem tokOk_50 : TokOk 50 := by decide +kernel
private theorem tokOk_51 : TokOk 51 := by decide +kernel
private theorem tokOk_52 : TokOk 52 := by decide +kernel
private theorem tokOk_53 : TokOk 53 := by decide +kernel
private theorem tokOk_54 : TokOk 54 := by decide +kernel
private theorem tokOk_55 : TokOk 55 := by decide +kernel
private theorem tokOk_56 : TokOk 56 := by decide +kernel
private theorem tokOk_57 : TokOk 57 := by decide +kernel
private theorem tokOk_58 : TokOk 58 := by decide +kernel
private theorem tokOk_59 : TokOk 59 := by decide +kernel
private theorem tokOk_60 : TokOk 60 := by decide +kernel
private theorem tokOk_61 : TokOk 61 := by decide +kernel
private theorem tokOk_62 : TokOk 62 := by decide +kernel
private theorem tokOk_63 : TokOk 63 := by decide +kernel
private theorem tokOk_64 : TokOk 64 := by decide +kernel
private theorem tokOk_65 : TokOk 65 := by decide +kernel
private theorem tokOk_66 : TokOk 66 := by decide +kernel
private theorem tokOk_67 : TokOk 67 := by decide +kernel
private theorem tokOk_68 : TokOk 68 := by decide +kernel
private theorem tokOk_69 : TokOk 69 := by decide +kernel
private theorem tokOk_70 : TokOk 70 := by decide +kernel
private theorem tokOk_71 : TokOk 71 := by decide +kernel
private theorem tokOk_72 : TokOk 72 := by decide +kernel
private theorem tokOk_73 : TokOk 73 := by decide +kernel
private theorem tokOk_74 : TokOk 74 := by decide +kernel
private theorem tokOk_75 : TokOk 75 := by decide +kernel
private theorem tokOk_76 : TokOk 76 := by decide +kernel
private theorem tokOk_77 : TokOk 77 := by decide +kernel
private theorem tokOk_78 : TokOk 78 := by decide +kernel
private theorem tokOk_79 : TokOk 79 := by decide +kernel
private theorem tokOk_80 : TokOk 80 := by decide +kernel
private theorem tokOk_81 : TokOk 81 := by decide +kernel
private theorem tokOk_82 : TokOk 82 := by decide +kernel
private theorem tokOk_83 : TokOk 83 := by decide +kernel
private theorem tokOk_84 : TokOk 84 := by decide +kernel
private theorem tokOk_85 : TokOk 85 := by decide +kernel
private theorem tokOk_86 : TokOk 86 := by decide +kernel
private theorem tokOk_87 : TokOk 87 := by decide +kernel
private theorem tokOk_88 : TokOk 88 := by decide +kernel
private theorem tokOk_89 : TokOk 89 := by decide +kernel
private theorem tokOk_90 : TokOk 90 := by decide +kernel

theorem tokOk_all : ∀ k < 91, TokOk k := by
  intro k hk
  interval_cases k
  · exact tokOk_00
  · exact tokOk_01
  · exact tokOk_02
  · exact tokOk_03
  · exact tokOk_04
  · exact tokOk_05
  · exact tokOk_06
  · exact tokOk_07
  · exact tokOk_08
  · exact tokOk_09
  · exact tokOk_10
  · exact tokOk_11
  · exact tokOk_12
  · exact tokOk_13
  · exact tokOk_14
  · exact tokOk_15
  · exact tokOk_16
  · exact tokOk_17
  · exact tokOk_18
  · exact tokOk_19
  · exact tokOk_20
  · exact tokOk_21
  · exact tokOk_22
  · exact tokOk_23
  · exact tokOk_24
  · exact tokOk_25
  · exact tokOk_26
  · exact tokOk_27
  · exact tokOk_28
  · exact tokOk_29
  · exact tokOk_30
  · exact tokOk_31
  · exact tokOk_32
  · exact tokOk_33
  · exact tokOk_34
  · exact tokOk_35
  · exact tokOk_36
  · exact tokOk_37
  · exact tokOk_38
  · exact tokOk_39
  · exact tokOk_40
  · exact tokOk_41
  · exact tokOk_42
  · exact tokOk_43
  · exact tokOk_44
  · exact tokOk_45
  · exact tokOk_46
  · exact tokOk_47
  · exact tokOk_48
  · exact tokOk_49
  · exact tokOk_50
  · exact tokOk_51
  · exact tokOk_52
  · exact tokOk_53
  · exact tokOk_54
  · exact tokOk_55
  · exact tokOk_56
  · exact tokOk_57
  · exact tokOk_58
  · exact tokOk_59
  · exact tokOk_60
  · exact tokOk_61
  · exact tokOk_62
  · exact tokOk_63
  · exact tokOk_64
  · exact tokOk_65
  · exact tokOk_66
  · exact tokOk_67
  · exact tokOk_68
  · exact tokOk_69
  · exact tokOk_70
  · exact tokOk_71
  · exact tokOk_72
  · exact tokOk_73
  · exact tokOk_74
  · exact tokOk_75
  · exact tokOk_76
  · exact tokOk_77
  · exact tokOk_78
  · exact tokOk_79
  · exact tokOk_80
  · exact tokOk_81
  · exact tokOk_82
  · exact tokOk_83
  · exact tokOk_84
  · exact tokOk_85
  · exact tokOk_86
  · exact tokOk_87
  · exact tokOk_88
  · exact tokOk_89
  · exact tokOk_90

theorem tokDst_min : ∀ k < 91, 824 ≤ tokDst k := by decide +kernel

theorem roWords_tail_bytes : ∀ k < 178, ∀ j < 8,
    extractByte (roWords.getD k 0) j = tailRaw.getD (8 * k + j) 0#8 := by decide +kernel

/-- The 120-byte tail stream sits at `srcBase`. -/
def TailAt (srcBase : Nat) (s : MachineState) : Prop :=
  ∀ i < 120, s.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8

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

theorem Steps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .store .b rs1 rs2 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, StoreKind.write, StoreKind.width]
  exact Steps.step hf hs (Steps.refl _)

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

private theorem truncate_signExtend_8 (b : BitVec 8) : (b.signExtend 64).truncate 8 = b := by
  revert b; decide

private theorem truncate_zeroExtend_8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  bv_omega

private theorem zeroExtend_eq_ofNat (b : BitVec 8) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  bv_omega

private theorem word_eq_of_extractByte {w₁ w₂ : Word}
    (h : ∀ j < 8, extractByte w₁ j = extractByte w₂ j) : w₁ = w₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) hj)
  rw [extractByte_getLsbD, extractByte_getLsbD] at hb
  simp only [hr, decide_true, Bool.true_and, show i / 8 * 8 + i % 8 = i by omega] at hb
  exact hb

def matchWords : List (BitVec 32) := (CODE_tail_lz.drop 7).take 9

structure SplitCode (image : Image) (Rhead Rmatch : Word) (split : Bool) : Prop where
  head : CodeAt image Rhead (if split then CODE_tail_lz_vf_head else CODE_tail_lz.take 7)
  matchBlk : CodeAt image Rmatch matchWords
  jback : if split then CodeAt image (Rmatch + 36#64) [0x6850006f#32] else Rmatch = Rhead + 28#64
  chk : CodeAt image (if split then Rhead + 24#64 else Rhead + 64#64)
          (if split then [0xfff366e3#32] else [0xfdf362e3#32])
  hrel : split = true → Rhead = 0x25e0#64 ∧ Rmatch = 0x1750#64

theorem SplitCode.of_unsplit {image : Image} {R : Word} (h : CodeAt image R CODE_tail_lz) :
    SplitCode image R (R + 28#64) false := by
  refine ⟨?_, ?_, rfl, ?_, fun bad => by cases bad⟩
  · simpa using CodeAt.sub h 0 7 (by decide)
  · simpa [matchWords] using CodeAt.sub h 7 9 (by decide)
  · have hchk : (CODE_tail_lz.drop 16).take 1 = [0xfdf362e3#32] := by decide +kernel
    simpa [hchk] using CodeAt.sub h 16 1 (by decide)

/-! ### Symbolic blocks -/

private abbrev tlBlkInit : List (BitVec 32) := (CODE_tail_lz.drop 0).take 1
private abbrev tlBlkBranch : List (BitVec 32) := (CODE_tail_lz.drop 2).take 2
private abbrev tlBlkBranchV : List (BitVec 32) := (CODE_tail_lz_vf_head.drop 2).take 2
private abbrev tlBlkLit : List (BitVec 32) := (CODE_tail_lz.drop 5).take 2
private abbrev tlBlkLitV : List (BitVec 32) := (CODE_tail_lz_vf_head.drop 5).take 1
private abbrev tlBlkMPrep : List (BitVec 32) := (matchWords.drop 1).take 2
private abbrev tlBlkCp : List (BitVec 32) := (matchWords.drop 5).take 4
private abbrev tlBlkJBack : List (BitVec 32) := [0x6850006f#32]
private abbrev tlBlkChk : List (BitVec 32) := [0xfdf362e3#32]
private abbrev tlBlkChkV : List (BitVec 32) := [0xfff366e3#32]

shrincs_block tlSymInit := symRun {} tlBlkInit 0x1000#64 2
shrincs_block tlSymBranch := symRun {} tlBlkBranch 0x1000#64 3
shrincs_block tlSymBranchV := symRun {} tlBlkBranchV 0x25e8#64 3
shrincs_block tlSymLit := symRun {} tlBlkLit 0x1000#64 3
shrincs_block tlSymLitV := symRun {} tlBlkLitV 0x25f4#64 2
shrincs_block tlSymMPrep := symRun {} tlBlkMPrep 0x1000#64 3
shrincs_block tlSymCp := symRun {} tlBlkCp 0x1000#64 5
shrincs_block tlSymJBack := symRun {} tlBlkJBack 0x1774#64 2
shrincs_block tlSymChk := symRun {} tlBlkChk 0x1000#64 2
shrincs_block tlSymChkV := symRun {} tlBlkChkV 0x25f8#64 2

private theorem tlIndepInit : allPcIndep tlBlkInit = true := rfl
private theorem tlIndepBranch : allPcIndep tlBlkBranch = true := rfl
private theorem tlIndepLit : allPcIndep tlBlkLit = true := rfl
private theorem tlIndepMPrep : allPcIndep tlBlkMPrep = true := rfl
private theorem tlIndepCp : allPcIndep tlBlkCp = true := rfl
private theorem tlIndepChk : allPcIndep tlBlkChk = true := rfl

private theorem tlPresInit : regFilePreserved [.x31] tlSymInit.res.st.regs = true := rfl
private theorem tlPresBranch : regFilePreserved [.x2] tlSymBranch.res.st.regs = true := rfl
private theorem tlPresBranchV : regFilePreserved [.x2] tlSymBranchV.res.st.regs = true := rfl
private theorem tlPresLit : regFilePreserved [.x6] tlSymLit.res.st.regs = true := rfl
private theorem tlPresLitV : regFilePreserved [.x6] tlSymLitV.res.st.regs = true := rfl
private theorem tlPresMPrep : regFilePreserved [.x2, .x30] tlSymMPrep.res.st.regs = true := rfl
private theorem tlPresCp : regFilePreserved [.x30, .x6, .x29] tlSymCp.res.st.regs = true := rfl
private theorem tlPresJBack : regFilePreserved [] tlSymJBack.res.st.regs = true := rfl
private theorem tlPresChk : regFilePreserved [] tlSymChk.res.st.regs = true := rfl
private theorem tlPresChkV : regFilePreserved [] tlSymChkV.res.st.regs = true := rfl

private theorem tlMemNilInit : tlSymInit.res.st.mem = [] := rfl
private theorem tlMemNilBranch : tlSymBranch.res.st.mem = [] := rfl
private theorem tlMemNilBranchV : tlSymBranchV.res.st.mem = [] := rfl
private theorem tlMemNilLit : tlSymLit.res.st.mem = [] := rfl
private theorem tlMemNilLitV : tlSymLitV.res.st.mem = [] := rfl
private theorem tlMemNilMPrep : tlSymMPrep.res.st.mem = [] := rfl
private theorem tlMemNilCp : tlSymCp.res.st.mem = [] := rfl
private theorem tlMemNilJBack : tlSymJBack.res.st.mem = [] := rfl
private theorem tlMemNilChk : tlSymChk.res.st.mem = [] := rfl
private theorem tlMemNilChkV : tlSymChkV.res.st.mem = [] := rfl

/-! ### Match copy loop (6 steps per copied byte, shared by split and unsplit) -/

private theorem cp_one {image : Image} {Rm : Word} (hm : CodeAt image Rm matchWords)
    (s : MachineState) (dst src : Nat) (rem : Nat)
    (hdst : dst < 1424) (hdst_lo : 824 ≤ dst) (hsrc : src < dst) (hrem : 1 ≤ rem) (hrem_lt : rem ≤ 128)
    (hpc : s.pc = Rm + 12#64)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + dst))
    (ht5 : s.getReg .x30 = BitVec.ofNat 64 (0xfffa70 + src))
    (ht4 : s.getReg .x29 = (0#64 : Word) - BitVec.ofNat 64 rem)
    (hb : s.getByte (BitVec.ofNat 64 (0xfffa70 + src)) = tailRaw.getD dst 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if rem = 1 then Rm + 36#64 else Rm + 12#64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (dst + 1)) ∧
      t.getReg .x30 = BitVec.ofNat 64 (0xfffa70 + (src + 1)) ∧
      t.getReg .x29 = (0#64 : Word) - BitVec.ofNat 64 (rem - 1) ∧
      t.getByte (BitVec.ofNat 64 (0xfffa70 + dst)) = tailRaw.getD dst 0#8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfffa70 + dst) → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x29, .x30] s t := by
  have hf1 : fetch image s = some (.base (.LBU .x5 .x30 0#12)) := by
    rw [CodeAt.fetch_at hm 3 0x000f4283#32 rfl s (by rw [hpc])]; rfl
  have ha1 : s.getReg .x30 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + src) := by
    rw [ht5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv1 : accessValid (s.getReg .x30 + signExtend12 0#12) 1 = true := by
    rw [ha1]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst1 := Steps.of_lbu hf1 hv1
  set s1 := (s.setReg .x5 ((s.getByte (s.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = Rm + 16#64 := by show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_5 : s1.getReg .x5 = (tailRaw.getD dst 0#8).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1, hb]
  have hs1_ne : ∀ r, r ≠ .x5 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf2 : fetch image s1 = some (.base (.SB .x6 .x5 0#12)) := by
    rw [CodeAt.fetch_at hm 4 0x00530023#32 rfl s1 (by rw [hs1pc])]; rfl
  have ha2 : s1.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + dst) := by
    rw [hs1_ne .x6 (by decide), ht1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv2 : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
    rw [ha2]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst2 := Steps.of_sb hf2 hv2
  set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x5).truncate 8)).setPC (s1.pc + 4#64) with hs2
  have hs2pc : s2.pc = Rm + BitVec.ofNat 64 (4 * 5) := by
    show s1.pc + 4#64 = _; rw [hs1pc, BitVec.add_assoc]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    rw [hs2, MachineState.getReg_setPC]; rfl
  have hs2_val : (s1.getReg .x5).truncate 8 = tailRaw.getD dst 0#8 := by
    rw [hs1_5, truncate_zeroExtend_8]
  have hst3 := symRun_reloc tlSymCp tlIndepCp (CodeAt.sub hm 5 4 (by decide)) s2 hs2pc
    (by simp [Result.obligs, tlSymCp.res, Oblig.all])
  set t := tlSymCp.res.st.toState s2 (tlSymCp.res.pc.eval s2 + ((Rm + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with ht
  have hreg3 : RegsPreserved [.x30, .x6, .x29] s2 t := SymState.regsPreserved tlPresCp s2 _
  have hmem3 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil tlMemNilCp s2 _
  have hadd_rem : (0#64 - BitVec.ofNat 64 rem) + 1#64 = 0#64 - BitVec.ofNat 64 (rem - 1) := by
    have hr1 : BitVec.ofNat 64 rem = BitVec.ofNat 64 (rem - 1) + 1#64 := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show rem - 1 + 1 = rem by omega]
    rw [hr1]; bv_omega
  refine ⟨t, Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp [tlSymCp.res]) (by simp [tlSymCp.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [tlSymCp.res, E.eval, CmpOp.eval, BinOp.eval, hs2_reg .x29, hs1_ne .x29 (by decide), ht4, hadd_rem]
    by_cases hc : rem = 1
    · subst hc; simp only [↓reduceIte, show ((0#64 : Word) - BitVec.ofNat 64 0 != 0#64) = false from by decide, Bool.false_eq_true]; bv_omega
    · have hne : ((0#64 : Word) - BitVec.ofNat 64 (rem - 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have : BitVec.ofNat 64 (rem - 1) = 0#64 := by bv_omega
        have h2 := congrArg BitVec.toNat this
        rw [bv_ofNat_toNat_of_lt (by omega)] at h2; simp at h2; omega
      simp only [hc, ↓reduceIte, hne]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [tlSymCp.res, RegFile.get, E.eval, BinOp.eval, hs2_reg .x6, hs1_ne .x6 (by decide), ht1, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [tlSymCp.res, RegFile.get, E.eval, BinOp.eval, hs2_reg .x30, hs1_ne .x30 (by decide), ht5, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [tlSymCp.res, RegFile.get, E.eval, BinOp.eval, hs2_reg .x29, hs1_ne .x29 (by decide), ht4, hadd_rem]
  · rw [getByte_of_memEq hmem3, hs2, MachineState.getByte, MachineState.getMem_setPC]
    change (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x5).truncate 8)).getByte _ = _
    rw [ha2, hs2_val, getByte_setByte_eq]
  · intro a hne
    rw [getByte_of_memEq hmem3, hs2, MachineState.getByte, MachineState.getMem_setPC]
    change (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x5).truncate 8)).getByte a = _
    rw [ha2, getByte_setByte_ne _ _ _ _ hne, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmem3, hs2, MachineState.getMem_setPC, getMem_setByte_ne _ _ _ _ (by
      intro heq; rw [ha2] at heq
      have h2 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h2; omega), hs1_mem]
  · intro r hr
    rw [hreg3 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs2_reg r, hs1_ne r (fun h => hr (by rw [h]; simp))]

private theorem cp_loop {image : Image} {Rm : Word} (hm : CodeAt image Rm matchWords)
    (dist : Nat) (hdist : 1 ≤ dist) :
    ∀ L dst (s : MachineState), 1 ≤ L → L ≤ 128 → dst + L ≤ 1424 → 824 ≤ dst → dist ≤ dst →
      s.pc = Rm + 12#64 →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + dst) →
      s.getReg .x30 = BitVec.ofNat 64 (0xfffa70 + (dst - dist)) →
      s.getReg .x29 = (0#64 : Word) - BitVec.ofNat 64 L →
      (∀ d < dst, s.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) →
      (∀ m < L, tailRaw.getD (dst + m) 0#8 = tailRaw.getD (dst + m - dist) 0#8) →
      ∃ t, Steps image s (6 * L) (6 * L) t ∧
        t.pc = Rm + 36#64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + (dst + L)) ∧
        (∀ d < dst + L, t.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) ∧
        (∀ a : Word, (∀ m < L, a ≠ BitVec.ofNat 64 (0xfffa70 + (dst + m))) → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x29, .x30] s t := by
  intro L
  induction L with
  | zero => intro _ _ h; omega
  | succ L ih =>
    intro dst s _ hLle hdst hdst_lo hdist_le hpc ht1 ht5 ht4 hprev hmatch
    have hb : s.getByte (BitVec.ofNat 64 (0xfffa70 + (dst - dist))) = tailRaw.getD dst 0#8 := by
      have hm0 := hmatch 0 (by omega)
      simp only [Nat.add_zero] at hm0
      rw [hprev (dst - dist) (by omega), ← hm0]
    obtain ⟨s1, hst1, hs1pc, hs1_6, hs1_30, hs1_29, hs1_b, hs1_bne, hs1_lo, hreg1⟩ :=
      cp_one hm s dst (dst - dist) (L + 1) (by omega) hdst_lo (by omega) (by omega) hLle hpc ht1 ht5 ht4 hb
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨s1, hst1, by rw [hs1pc]; rfl, hs1_6, fun d hd => ?_, fun a ha => ?_, hs1_lo, hreg1⟩
      · by_cases hdd : d = dst
        · subst hdd; exact hs1_b
        · rw [hs1_bne _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hprev d (by omega)
      · exact hs1_bne a (by simpa using ha 0 (by omega))
    · have hs1pc' : s1.pc = Rm + 12#64 := by rw [hs1pc, if_neg (by omega)]
      have hs1_30' : s1.getReg .x30 = BitVec.ofNat 64 (0xfffa70 + (dst + 1 - dist)) := by
        rw [hs1_30]; congr 1; omega
      have hs1_29' : s1.getReg .x29 = 0#64 - BitVec.ofNat 64 L := by
        rw [hs1_29]; congr 2
      have hprev1 : ∀ d < dst + 1, s1.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8 := by
        intro d hd
        by_cases hdd : d = dst
        · subst hdd; exact hs1_b
        · rw [hs1_bne _ (ofNat_ne (by omega) (by omega) (by omega))]; exact hprev d (by omega)
      obtain ⟨t, hst2, htpc, ht6, hprev2, htbne, htlo, hreg2⟩ :=
        ih (dst + 1) s1 (by omega) (by omega) (by omega) (by omega) (by omega) hs1pc' hs1_6 hs1_30' hs1_29' hprev1
          (fun m hm => by
            simpa [show dst + (m + 1) = dst + 1 + m by omega,
              show dst + (m + 1) - dist = dst + 1 + m - dist by omega] using hmatch (m + 1) (by omega))
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc,
        by rw [ht6]; congr 1; omega,
        fun d hd => hprev2 d (by omega),
        fun a ha => ?_, fun a ha => (htlo a ha).trans (hs1_lo a ha),
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩
      rw [htbne a (fun m hm => by
        have := ha (m + 1) (by omega)
        rwa [show dst + (m + 1) = dst + 1 + m by omega] at this)]
      exact hs1_bne a (by simpa using ha 0 (by omega))

/-! ### Single token step & 91-token induction (unified for split and unsplit) -/

private theorem tok_step {image : Image} {R Rm : Word} {split : Bool} (hc : SplitCode image R Rm split)
    (srcBase : Nat) (hge : 0xffff87 ≤ srcBase) (hle : srcBase + 120 ≤ 0x1000000)
    (k : Nat) (hk : k < 91) (s : MachineState)
    (hpc : s.pc = R + 4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc k))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst k))
    (ha5 : s.getReg .x31 = 0x1000000#64)
    (hprev : ∀ d < tokDst k, s.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8)
    (hsrc : ∀ i, tokSrc k ≤ i → i < 120 → s.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8) :
    ∃ t, Steps image s (tokSteps split k) (tokSteps split k) t ∧
      t.pc = (if tokDst (k + 1) < 1424 then R + 4#64 else if split then R + 28#64 else R + 68#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc (k + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst (k + 1)) ∧
      (∀ d < tokDst (k + 1), t.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) ∧
      (∀ i, tokSrc (k + 1) ≤ i → i < 120 → t.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x29, .x30] s t := by
  have hdst_lo := tokDst_min k hk
  have hok := tokOk_all k hk
  dsimp only [TokOk] at hok
  obtain ⟨hdlt, hdle, hslt, hsle, hsafe, hcase⟩ := hok
  set b := tailPl.getD (tokSrc k) 0#8
  -- 1. lb t4, 0(sp)
  have hf1 : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
    cases split
    · rw [CodeAt.fetch_at hc.head 1 0x00010e83#32 rfl s (by rw [hpc])]; rfl
    · rw [CodeAt.fetch_at hc.head 1 0x00010e83#32 rfl s (by rw [hpc])]; rfl
  have ha1 : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + tokSrc k) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv1 : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [ha1]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst1 := Steps.of_lb hf1 hv1
  set s1 := (s.setReg .x29 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 2) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_29 : s1.getReg .x29 = b.signExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha1, hsrc (tokSrc k) le_rfl (by omega)]
  have hs1_ne : ∀ r, r ≠ .x29 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 2. addi sp, sp, 1; blt t4, zero, tail_m
  have hbr : ∃ s2, Steps image s1 2 2 s2 ∧
      s2.pc = (if BitVec.slt (b.signExtend 64) 0#64 = true then Rm else R + 16#64) ∧
      s2.getReg .x2 = BitVec.ofNat 64 (srcBase + (tokSrc k + 1)) ∧
      s2.getReg .x29 = b.signExtend 64 ∧
      s2.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst k) ∧
      s2.getReg .x31 = 0x1000000#64 ∧
      RegsPreserved [.x2] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
    cases split
    · have hRm : Rm = R + 28#64 := hc.jback
      have hst2 := symRun_reloc tlSymBranch tlIndepBranch (CodeAt.sub hc.head 2 2 (by decide)) s1 hs1pc
        (by simp [Result.obligs, tlSymBranch.res, Oblig.all])
      set s2 := tlSymBranch.res.st.toState s1 (tlSymBranch.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs2
      have hreg2 : RegsPreserved [.x2] s1 s2 := SymState.regsPreserved tlPresBranch s1 _
      refine ⟨s2, Steps.of_eq hst2 rfl rfl, ?_, ?_, by rw [hreg2 .x29 (by decide), hs1_29],
        by rw [hreg2 .x6 (by decide), hs1_ne .x6 (by decide), ht1],
        by rw [hreg2 .x31 (by decide), hs1_ne .x31 (by decide), ha5],
        hreg2, SymState.memEq_of_nil tlMemNilBranch s1 _⟩
      · rw [hs2, SymState.toState_pc]; simp only [tlSymBranch.res, E.eval, CmpOp.eval, hs1_29, hRm]
        by_cases h : BitVec.slt (b.signExtend 64) 0#64 = true
        · simp only [h, ↓reduceIte]; bv_omega
        · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; bv_omega
      · rw [hs2, SymState.toState_getReg]
        simp only [tlSymBranch.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
    · obtain ⟨rfl, rfl⟩ := hc.hrel rfl
      have hst2 := symRun_sound tlSymBranchV (by simpa using CodeAt.sub hc.head 2 2 (by decide)) s1
        (by rw [hs1pc]; decide) (by simp [Result.obligs, tlSymBranchV.res, Oblig.all])
      set s2 := tlSymBranchV.res.toState s1 with hs2
      have hreg2 : RegsPreserved [.x2] s1 s2 := SymState.regsPreserved tlPresBranchV s1 _
      refine ⟨s2, Steps.of_eq hst2 rfl rfl, ?_, ?_, by rw [hreg2 .x29 (by decide), hs1_29],
        by rw [hreg2 .x6 (by decide), hs1_ne .x6 (by decide), ht1],
        by rw [hreg2 .x31 (by decide), hs1_ne .x31 (by decide), ha5],
        hreg2, SymState.memEq_of_nil tlMemNilBranchV s1 _⟩
      · rw [hs2, Result.toState, SymState.toState_pc]; simp only [tlSymBranchV.res, E.eval, CmpOp.eval, hs1_29]
        by_cases h : BitVec.slt (b.signExtend 64) 0#64 = true <;> simp only [h, ↓reduceIte] <;> decide
      · rw [hs2, Result.toState, SymState.toState_getReg]
        simp only [tlSymBranchV.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  obtain ⟨s2, hst2, hs2pc_if, hs2_2, hs2_29, hs2_6, hs2_15, hreg2, hmem2⟩ := hbr
  -- Helper for final `bltu t1, a5, tail_lp`
  have finish : ∀ (sm : MachineState) (n : Nat),
      Steps image s n n sm → n + 1 = tokSteps split k →
      sm.pc = (if split then R + 24#64 else R + 64#64) →
      sm.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc (k + 1)) →
      sm.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst (k + 1)) →
      sm.getReg .x31 = 0x1000000#64 →
      (∀ d < tokDst (k + 1), sm.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) →
      (∀ i, tokSrc (k + 1) ≤ i → i < 120 → sm.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8) →
      (∀ a : Word, a.toNat < 0xfffda8 → sm.getMem a = s.getMem a) →
      RegsPreserved [.x2, .x5, .x6, .x29, .x30] s sm →
      ∃ t, Steps image s (tokSteps split k) (tokSteps split k) t ∧
        t.pc = (if tokDst (k + 1) < 1424 then R + 4#64 else if split then R + 28#64 else R + 68#64) ∧
        t.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc (k + 1)) ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst (k + 1)) ∧
        (∀ d < tokDst (k + 1), t.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) ∧
        (∀ i, tokSrc (k + 1) ≤ i → i < 120 → t.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x29, .x30] s t := by
    intro sm n hsm hn hmpc hm2 hm6 hm15 hmprev hmsrc hmlo hmreg
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffa70 + tokDst (k + 1))) 0x1000000#64 =
        decide (tokDst (k + 1) < 1424) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), show (0x1000000#64 : Word).toNat = 0x1000000 from rfl]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    cases split
    · have hstChk := symRun_reloc tlSymChk tlIndepChk hc.chk sm (by simpa using hmpc)
        (by simp [Result.obligs, tlSymChk.res, Oblig.all])
      set t := tlSymChk.res.st.toState sm (tlSymChk.res.pc.eval sm + ((R + 64#64) - 0x1000#64)) with ht
      have hregC : RegsPreserved [] sm t := SymState.regsPreserved tlPresChk sm _
      have hmemC : ∀ a, t.getMem a = sm.getMem a := SymState.memEq_of_nil tlMemNilChk sm _
      refine ⟨t, Steps.of_eq (hsm.trans hstChk) (by simp [tlSymChk.res]; omega) (by simp [tlSymChk.res]; omega),
        ?_, by rw [hregC .x2 (by simp), hm2], by rw [hregC .x6 (by simp), hm6],
        fun d hd => by rw [getByte_of_memEq hmemC]; exact hmprev d hd,
        fun i h1 h2 => by rw [getByte_of_memEq hmemC]; exact hmsrc i h1 h2,
        fun a ha => (hmemC a).trans (hmlo a ha),
        hmreg.trans hregC (fun _ h => h) (fun _ h => by simp at h)⟩
      rw [ht, SymState.toState_pc]; simp only [tlSymChk.res, E.eval, CmpOp.eval, hm6, hm15, hult]
      by_cases hlt : tokDst (k + 1) < 1424 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> bv_omega
    · obtain ⟨rfl, rfl⟩ := hc.hrel rfl
      have hstChk := symRun_sound tlSymChkV (by simpa using hc.chk) sm (by simpa using hmpc)
        (by simp [Result.obligs, tlSymChkV.res, Oblig.all])
      set t := tlSymChkV.res.toState sm with ht
      have hregC : RegsPreserved [] sm t := SymState.regsPreserved tlPresChkV sm _
      have hmemC : ∀ a, t.getMem a = sm.getMem a := SymState.memEq_of_nil tlMemNilChkV sm _
      refine ⟨t, Steps.of_eq (hsm.trans hstChk) (by simp [tlSymChkV.res]; omega) (by simp [tlSymChkV.res]; omega),
        ?_, by rw [hregC .x2 (by simp), hm2], by rw [hregC .x6 (by simp), hm6],
        fun d hd => by rw [getByte_of_memEq hmemC]; exact hmprev d hd,
        fun i h1 h2 => by rw [getByte_of_memEq hmemC]; exact hmsrc i h1 h2,
        fun a ha => (hmemC a).trans (hmlo a ha),
        hmreg.trans hregC (fun _ h => h) (fun _ h => by simp at h)⟩
      rw [ht, Result.toState, SymState.toState_pc]; simp only [tlSymChkV.res, E.eval, CmpOp.eval, hm6, hm15, hult]
      by_cases hlt : tokDst (k + 1) < 1424 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> decide
  by_cases hneg : BitVec.slt (b.signExtend 64) 0#64 = true
  · -- Match case
    rw [if_pos hneg] at hcase hs2pc_if
    obtain ⟨hs1_eq, hb_se, hL_le, hdist_ge, hdist_le, hmatch⟩ := hcase
    have hf3 : fetch image s2 = some (.base (.LBU .x30 .x2 0#12)) := by
      rw [CodeAt.fetch_at hc.matchBlk 0 0x00014f03#32 rfl s2 (by simpa using hs2pc_if)]; rfl
    have ha3 : s2.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (srcBase + (tokSrc k + 1)) := by
      rw [hs2_2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv3 : accessValid (s2.getReg .x2 + signExtend12 0#12) 1 = true := by
      rw [ha3]; apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · exact Nat.mod_one _
    have hst3 := Steps.of_lbu hf3 hv3
    set s3 := (s2.setReg .x30 ((s2.getByte (s2.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64) with hs3
    have hs3pc : s3.pc = Rm + BitVec.ofNat 64 (4 * 1) := by
      show s2.pc + 4#64 = _; rw [hs2pc_if]
    set dist := (tailPl.getD (tokSrc k + 1) 0#8).toNat
    have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 dist := by
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha3,
        getByte_of_memEq hmem2, getByte_of_memEq hs1_mem, hsrc (tokSrc k + 1) (by omega) (by omega)]
      exact zeroExtend_eq_ofNat _
    have hs3_ne : ∀ r, r ≠ .x30 → s3.getReg r = s2.getReg r := fun r hr => by
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hs3_mem : ∀ a, s3.getMem a = s2.getMem a := fun a => by
      rw [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hst4 := symRun_reloc tlSymMPrep tlIndepMPrep (CodeAt.sub hc.matchBlk 1 2 (by decide)) s3 hs3pc
      (by simp [Result.obligs, tlSymMPrep.res, Oblig.all])
    set s4 := tlSymMPrep.res.st.toState s3 (tlSymMPrep.res.pc.eval s3 + ((Rm + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs4
    have hreg4 : RegsPreserved [.x2, .x30] s3 s4 := SymState.regsPreserved tlPresMPrep s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil tlMemNilMPrep s3 _
    have hs4pc : s4.pc = Rm + 12#64 := by
      rw [hs4, SymState.toState_pc]; simp only [tlSymMPrep.res, E.eval]; bv_omega
    have hs4_2 : s4.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc (k + 1)) := by
      rw [hs4, SymState.toState_getReg]
      simp only [tlSymMPrep.res, RegFile.get, E.eval, BinOp.eval, hs3_ne .x2 (by decide), hs2_2, bv_ofNat_add]
      congr 1; omega
    have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst k) := by
      rw [hreg4 .x6 (by decide), hs3_ne .x6 (by decide), hs2_6]
    have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (0xfffa70 + (tokDst k - dist)) := by
      rw [hs4, SymState.toState_getReg]
      simp only [tlSymMPrep.res, RegFile.get, E.eval, BinOp.eval, hs3_ne .x6 (by decide), hs2_6, hs3_30]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      have hdist_lt : dist < 256 := (tailPl.getD (tokSrc k + 1) 0#8).isLt
      omega
    have hs4_29 : s4.getReg .x29 = 0#64 - BitVec.ofNat 64 (tokDst (k + 1) - tokDst k) := by
      rw [hreg4 .x29 (by decide), hs3_ne .x29 (by decide), hs2_29, hb_se]
    have hmem_s4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmem4, hs3_mem, hmem2, hs1_mem]
    obtain ⟨s5, hst5, hs5pc, hs5_6, hs5_prev, hs5_bne, hs5_lo, hreg5⟩ :=
      cp_loop hc.matchBlk dist hdist_ge (tokDst (k + 1) - tokDst k) (tokDst k) s4 (by omega) (by omega) (by omega)
        hdst_lo hdist_le hs4pc hs4_6 hs4_30 hs4_29
        (fun d hd => by rw [getByte_of_memEq hmem_s4]; exact hprev d hd)
        (fun m hm => hmatch m (List.mem_range.mpr hm))
    have hreg_s4 : RegsPreserved [.x2, .x5, .x6, .x29, .x30] s s4 := fun r hr => by
      rw [hreg4 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
        hs3_ne r (fun h => hr (by rw [h]; simp)),
        hreg2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
        hs1_ne r (fun h => hr (by rw [h]; simp))]
    have hst15 : Steps image s (6 + 6 * (tokDst (k + 1) - tokDst k)) (6 + 6 * (tokDst (k + 1) - tokDst k)) s5 :=
      Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
        (by simp [tlSymMPrep.res]) (by simp [tlSymMPrep.res])
    cases split
    · have hRm : Rm = R + 28#64 := hc.jback
      refine finish s5 (6 + 6 * (tokDst (k + 1) - tokDst k)) hst15
        (by unfold tokSteps; rw [if_pos hneg]; simp; omega)
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs5pc, hRm]; bv_omega)
        (by rw [hreg5 .x2 (by decide), hs4_2])
        (by rw [hs5_6, show tokDst k + (tokDst (k + 1) - tokDst k) = tokDst (k + 1) by omega])
        (by rw [hreg5 .x31 (by decide), hreg4 .x31 (by decide), hs3_ne .x31 (by decide), hs2_15])
        (fun d hd => hs5_prev d (by omega))
        (fun i h1 h2 => by
          rw [hs5_bne _ (fun m hm => ofNat_ne (by have := hsafe (by omega); omega) (by omega) (by omega)),
            getByte_of_memEq hmem_s4]
          exact hsrc i (by omega) h2)
        (fun a ha => (hs5_lo a ha).trans (hmem_s4 a))
        (hreg_s4.trans hreg5 (fun _ h => h) (by decide))
    · obtain ⟨rfl, rfl⟩ := hc.hrel rfl
      have hstJ := symRun_sound tlSymJBack (by simpa using hc.jback) s5 (by rw [hs5pc]; decide)
        (by simp [Result.obligs, tlSymJBack.res, Oblig.all])
      set s6 := tlSymJBack.res.toState s5 with hs6
      have hregJ : RegsPreserved [] s5 s6 := SymState.regsPreserved tlPresJBack s5 _
      have hmemJ : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil tlMemNilJBack s5 _
      refine finish s6 (7 + 6 * (tokDst (k + 1) - tokDst k))
        (Steps.of_eq (hst15.trans hstJ) (by simp [tlSymJBack.res]; omega) (by simp [tlSymJBack.res]; omega))
        (by unfold tokSteps; rw [if_pos hneg]; simp; omega)
        (by rw [hs6, Result.toState, SymState.toState_pc]; simp [tlSymJBack.res, E.eval])
        (by rw [hregJ .x2 (by simp), hreg5 .x2 (by decide), hs4_2])
        (by rw [hregJ .x6 (by simp), hs5_6, show tokDst k + (tokDst (k + 1) - tokDst k) = tokDst (k + 1) by omega])
        (by rw [hregJ .x31 (by simp), hreg5 .x31 (by decide), hreg4 .x31 (by decide), hs3_ne .x31 (by decide), hs2_15])
        (fun d hd => by rw [getByte_of_memEq hmemJ]; exact hs5_prev d (by omega))
        (fun i h1 h2 => by
          rw [getByte_of_memEq hmemJ, hs5_bne _ (fun m hm => ofNat_ne (by have := hsafe (by omega); omega) (by omega) (by omega)),
            getByte_of_memEq hmem_s4]
          exact hsrc i (by omega) h2)
        (fun a ha => (hmemJ a).trans ((hs5_lo a ha).trans (hmem_s4 a)))
        ((hreg_s4.trans hreg5 (fun _ h => h) (by decide)).trans hregJ (fun _ h => h) (fun _ h => by simp at h))
  · -- Literal case
    rw [if_neg hneg] at hcase hs2pc_if
    obtain ⟨hs1_eq, hd1_eq, hraw_eq⟩ := hcase
    have hf3 : fetch image s2 = some (.base (.SB .x6 .x29 0#12)) := by
      cases split
      · rw [CodeAt.fetch_at hc.head 4 0x01d30023#32 rfl s2 (by rw [hs2pc_if])]; rfl
      · rw [CodeAt.fetch_at hc.head 4 0x01d30023#32 rfl s2 (by rw [hs2pc_if])]; rfl
    have ha3 : s2.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa70 + tokDst k) := by
      rw [hs2_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv3 : accessValid (s2.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [ha3]; apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · exact Nat.mod_one _
    have hst3 := Steps.of_sb hf3 hv3
    set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x29).truncate 8)).setPC (s2.pc + 4#64) with hs3
    have hs3pc : s3.pc = R + BitVec.ofNat 64 (4 * 5) := by
      show s2.pc + 4#64 = _; rw [hs2pc_if, BitVec.add_assoc]; rfl
    have hs3_reg : ∀ r, s3.getReg r = s2.getReg r := fun r => by
      rw [hs3, MachineState.getReg_setPC]; rfl
    have hs3_val : (s2.getReg .x29).truncate 8 = b := by rw [hs2_29, truncate_signExtend_8]
    have hs3_byte : ∀ a, s3.getByte a = (s2.setByte (BitVec.ofNat 64 (0xfffa70 + tokDst k)) b).getByte a := fun a => by
      rw [hs3, MachineState.getByte, MachineState.getMem_setPC]
      change (s2.setByte (s2.getReg .x6 + signExtend12 0#12) ((s2.getReg .x29).truncate 8)).getByte a = _
      rw [ha3, hs3_val]
    have hs3_lo : ∀ a : Word, a.toNat < 0xfffda8 → s3.getMem a = s2.getMem a := fun a ha => by
      rw [hs3, MachineState.getMem_setPC, getMem_setByte_ne _ _ _ _ (by
        intro heq; rw [ha3] at heq
        have h2 := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h2; omega)]
    have hmem21 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hmem2, hs1_mem]
    have hr1 : RegsPreserved [.x29] s s1 := fun r hr => hs1_ne r (fun h => hr (by simp [h]))
    have hr3 : RegsPreserved [] s2 s3 := fun r _ => hs3_reg r
    cases split
    · have hst4 := symRun_reloc tlSymLit tlIndepLit (CodeAt.sub hc.head 5 2 (by decide)) s3 hs3pc
        (by simp [Result.obligs, tlSymLit.res, Oblig.all])
      set s4 := tlSymLit.res.st.toState s3 (tlSymLit.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs4
      have hreg4 : RegsPreserved [.x6] s3 s4 := SymState.regsPreserved tlPresLit s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil tlMemNilLit s3 _
      refine finish s4 6
        (Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) (by simp [tlSymLit.res]) (by simp [tlSymLit.res]))
        (by unfold tokSteps; rw [if_neg hneg]; rfl)
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs4, SymState.toState_pc]; simp only [tlSymLit.res, E.eval]; bv_omega)
        (by rw [hreg4 .x2 (by decide), hs3_reg .x2, hs2_2, hs1_eq])
        (by rw [hs4, SymState.toState_getReg]; simp only [tlSymLit.res, RegFile.get, E.eval, BinOp.eval, hs3_reg .x6, hs2_6, bv_ofNat_add]; congr 1; omega)
        (by rw [hreg4 .x31 (by decide), hs3_reg .x31, hs2_15])
        (fun d hd => by
          rw [getByte_of_memEq hmem4, hs3_byte]
          by_cases hdd : d = tokDst k
          · subst hdd; rw [getByte_setByte_eq, hraw_eq]
          · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hmem21]; exact hprev d (by omega))
        (fun i h1 h2 => by
          rw [getByte_of_memEq hmem4, hs3_byte,
            getByte_setByte_ne _ _ _ _ (ofNat_ne (by have := hsafe (by omega); omega) (by omega) (by omega)), getByte_of_memEq hmem21]
          exact hsrc i (by omega) h2)
        (fun a ha => (hmem4 a).trans ((hs3_lo a ha).trans (hmem21 a)))
        (((hr1.trans hreg2 (by decide) (by decide) (c := [.x2, .x5, .x6, .x29, .x30])).trans
          hr3 (by decide) (by decide) (c := [.x2, .x5, .x6, .x29, .x30])).trans hreg4 (by decide) (by decide))
    · obtain ⟨rfl, rfl⟩ := hc.hrel rfl
      have hst4 := symRun_sound tlSymLitV (by simpa using CodeAt.sub hc.head 5 1 (by decide)) s3
        (by rw [hs3pc]; decide) (by simp [Result.obligs, tlSymLitV.res, Oblig.all])
      set s4 := tlSymLitV.res.toState s3 with hs4
      have hreg4 : RegsPreserved [.x6] s3 s4 := SymState.regsPreserved tlPresLitV s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil tlMemNilLitV s3 _
      refine finish s4 5
        (Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) (by simp [tlSymLitV.res]) (by simp [tlSymLitV.res]))
        (by unfold tokSteps; rw [if_neg hneg]; rfl)
        (by rw [hs4, Result.toState, SymState.toState_pc]; simp [tlSymLitV.res, E.eval])
        (by rw [hreg4 .x2 (by decide), hs3_reg .x2, hs2_2, hs1_eq])
        (by rw [hs4, Result.toState, SymState.toState_getReg]; simp only [tlSymLitV.res, RegFile.get, E.eval, BinOp.eval, hs3_reg .x6, hs2_6, bv_ofNat_add]; congr 1; omega)
        (by rw [hreg4 .x31 (by decide), hs3_reg .x31, hs2_15])
        (fun d hd => by
          rw [getByte_of_memEq hmem4, hs3_byte]
          by_cases hdd : d = tokDst k
          · subst hdd; rw [getByte_setByte_eq, hraw_eq]
          · rw [getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hmem21]; exact hprev d (by omega))
        (fun i h1 h2 => by
          rw [getByte_of_memEq hmem4, hs3_byte,
            getByte_setByte_ne _ _ _ _ (ofNat_ne (by have := hsafe (by omega); omega) (by omega) (by omega)), getByte_of_memEq hmem21]
          exact hsrc i (by omega) h2)
        (fun a ha => (hmem4 a).trans ((hs3_lo a ha).trans (hmem21 a)))
        (((hr1.trans hreg2 (by decide) (by decide) (c := [.x2, .x5, .x6, .x29, .x30])).trans
          hr3 (by decide) (by decide) (c := [.x2, .x5, .x6, .x29, .x30])).trans hreg4 (by decide) (by decide))

private theorem tok_loop {image : Image} {R Rm : Word} {split : Bool} (hc : SplitCode image R Rm split)
    (srcBase : Nat) (hge : 0xffff87 ≤ srcBase) (hle : srcBase + 120 ≤ 0x1000000) :
    ∀ n k (s : MachineState), k + n = 90 →
      s.pc = R + 4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (srcBase + tokSrc k) →
      s.getReg .x6 = BitVec.ofNat 64 (0xfffa70 + tokDst k) →
      s.getReg .x31 = 0x1000000#64 →
      (∀ d < tokDst k, s.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) →
      (∀ i, tokSrc k ≤ i → i < 120 → s.getByte (BitVec.ofNat 64 (srcBase + i)) = tailPl.getD i 0#8) →
      ∃ t, Steps image s (tokStepsFrom split k (n + 1)) (tokStepsFrom split k (n + 1)) t ∧
        t.pc = (if split then R + 28#64 else R + 68#64) ∧
        (∀ d < 1424, t.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x29, .x30] s t := by
  intro n
  induction n with
  | zero =>
    intro k s hk hpc hsp ht1 ha5 hprev hsrc
    obtain rfl : k = 90 := by omega
    obtain ⟨t, hst, htpc, _, _, htprev, _, htlo, hreg⟩ :=
      tok_step hc srcBase hge hle 90 (by decide) s hpc hsp ht1 ha5 hprev hsrc
    refine ⟨t, Steps.of_eq hst (by simp [tokStepsFrom]) (by simp [tokStepsFrom]), ?_, ?_, htlo, hreg⟩
    · rw [htpc, tokDst_end]; rfl
    · rw [tokDst_end] at htprev; exact htprev
  | succ n ih =>
    intro k s hk hpc hsp ht1 ha5 hprev hsrc
    obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_6, hs1_prev, hs1_src, hs1_lo, hreg1⟩ :=
      tok_step hc srcBase hge hle k (by omega) s hpc hsp ht1 ha5 hprev hsrc
    have hlt600 : tokDst (k + 1) < 1424 := by
      have hok := tokOk_all (k + 1) (by omega)
      dsimp only [TokOk] at hok; omega
    have hs1pc' : s1.pc = R + 4#64 := by rw [hs1pc, if_pos hlt600]
    obtain ⟨t, hst2, htpc, htprev, htlo, hreg2⟩ :=
      ih (k + 1) s1 (by omega) hs1pc' hs1_2 hs1_6 (by rw [hreg1 .x31 (by decide), ha5]) hs1_prev hs1_src
    refine ⟨t, hst1.trans hst2, htpc, htprev, fun a ha => (htlo a ha).trans (hs1_lo a ha),
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩

theorem run_gen {image : Image} {R Rm : Word} {split : Bool} (hc : SplitCode image R Rm split)
    (srcBase : Nat) (hge : 0xffff87 ≤ srcBase) (hle : srcBase + 120 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (ht1 : s.getReg .x6 = 0xfffda8#64)
    (hprefix : ∀ k < 103, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0)
    (htail : TailAt srcBase s) :
    ∃ t, Steps image s (if split then 3833 else 3866) (if split then 3833 else 3866) t ∧
      t.pc = (if split then R + 28#64 else R + 68#64) ∧
      t.getReg .x31 = 0x1000000#64 ∧
      (∀ k < 75, t.getMem (BitVec.ofNat 64 (0xfffda8 + 8 * k)) = roWords.getD (103 + k) 0) ∧
      (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x31, .x29, .x30] s t := by
  have prefixBytes : ∀ d < 824,
      s.getByte (BitVec.ofNat 64 (0xfffa70 + d)) = tailRaw.getD d 0#8 := by
    intro d hd
    have hj : d % 8 < 8 := Nat.mod_lt _ (by decide)
    have deq : 8 * (d / 8) + d % 8 = d := by omega
    have hb := getByte_aligned_eq s 0xfffa70#64 (by decide) (d / 8) (d % 8) hj
      (by rw [show (0xfffa70#64 : Word).toNat = 0xfffa70 from rfl]; omega)
    rw [show (0xfffa70#64 : Word).toNat = 0xfffa70 from rfl, deq,
      show (0xfffa70#64 : Word) + BitVec.ofNat 64 (8 * (d / 8)) =
        BitVec.ofNat 64 (0xfffa70 + 8 * (d / 8)) from bv_ofNat_add _ _,
      hprefix (d / 8) (by omega)] at hb
    exact hb.trans (by rw [roWords_tail_bytes (d / 8) (by omega) (d % 8) hj, deq])
  have hst0 : Steps image s 1 1 (tlSymInit.res.st.toState s (tlSymInit.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64))) := by
    cases split
    · exact symRun_reloc tlSymInit tlIndepInit (CodeAt.sub hc.head 0 1 (by decide)) s
        (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, tlSymInit.res, Oblig.all])
    · exact symRun_reloc tlSymInit tlIndepInit (CodeAt.sub hc.head 0 1 (by decide)) s
        (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, tlSymInit.res, Oblig.all])
  set s1 := tlSymInit.res.st.toState s (tlSymInit.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 4#64 := by
    rw [hs1, SymState.toState_pc]; simp only [tlSymInit.res, E.eval]; bv_omega
  have hreg0 : RegsPreserved [.x31] s s1 := SymState.regsPreserved tlPresInit s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tlMemNilInit s _
  have hs1_15 : s1.getReg .x31 = 0x1000000#64 := by
    rw [hs1, SymState.toState_getReg]; simp [tlSymInit.res, RegFile.get, E.eval]
  obtain ⟨t, hstL, htpc, htbytes, htlo, hregL⟩ :=
    tok_loop hc srcBase hge hle 90 0 s1 rfl hs1pc
      (by rw [hreg0 .x2 (by decide), hsp]; rfl)
      (by rw [hreg0 .x6 (by decide), ht1]; rfl)
      hs1_15
      (fun d hd => by
        change d < 824 at hd
        rw [getByte_of_memEq hmem0]
        exact prefixBytes d hd)
      (fun i _ h2 => by rw [getByte_of_memEq hmem0]; exact htail i h2)
  have hsteps : 1 + tokStepsFrom split 0 91 = if split then 3833 else 3866 := by
    cases split
    · rw [tokStepsFrom_unsplit]; rfl
    · rw [tokStepsFrom_split]; rfl
  refine ⟨t, Steps.of_eq (hst0.trans hstL) hsteps hsteps, htpc,
    by rw [hregL .x31 (by decide), hs1_15], fun k hk => ?_, fun a ha => (htlo a ha).trans (hmem0 a),
    hreg0.trans hregL (by decide) (by decide)⟩
  apply word_eq_of_extractByte; intro j hj
  rw [roWords_tail_bytes (103 + k) (by omega) j hj]
  have hga := getByte_aligned_eq t 0xfffda8#64 (by decide) k j hj
    (by rw [show (0xfffda8#64 : Word).toNat = 0xfffda8 from rfl]; omega)
  rw [show (0xfffda8#64 : Word).toNat = 0xfffda8 from rfl,
    show (0xfffda8#64 : Word) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (0xfffda8 + 8 * k) from bv_ofNat_add _ _] at hga
  rw [← hga]
  have hb := htbytes (8 * (103 + k) + j) (by omega)
  rw [show 0xfffa70 + (8 * (103 + k) + j) = 0xfffda8 + (8 * k + j) by omega] at hb
  exact hb

theorem run {image : Image} {R : Word} (hcode : CodeAt image R CODE_tail_lz)
    (srcBase : Nat) (hge : 0xffff87 ≤ srcBase) (hle : srcBase + 120 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (ht1 : s.getReg .x6 = 0xfffda8#64)
    (hprefix : ∀ k < 103, s.getMem (BitVec.ofNat 64 (0xfffa70 + 8 * k)) = roWords.getD k 0)
    (htail : TailAt srcBase s) :
    ∃ t, Steps image s 3866 3866 t ∧
      t.pc = R + 68#64 ∧
      t.getReg .x31 = 0x1000000#64 ∧
      (∀ k < 75, t.getMem (BitVec.ofNat 64 (0xfffda8 + 8 * k)) = roWords.getD (103 + k) 0) ∧
      (∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x31, .x29, .x30] s t :=
  run_gen (SplitCode.of_unsplit hcode) srcBase hge hle s hpc hsp ht1 hprefix htail

end ShrincsGolfCandidate.S2769.Machine.TailLZ
