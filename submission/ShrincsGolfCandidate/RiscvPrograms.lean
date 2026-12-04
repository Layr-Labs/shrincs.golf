import ShrincsGolfCandidate.RiscvSubs2

/-!
# Concrete RV64I Program Images (`keygen`, `verify`, `sign`) and `Submission`

Assembles the three RV64I program images:
- `keygen`: 222 instructions (`888` bytes)
- `verify`: 327 instructions (`1308` bytes)
- `sign`:   563 instructions (`2252` bytes)
Total algorithm size: **`4448` bytes** (signature size **`4414` bytes**).

Provides `CodeAt` slice theorems for every phase and subroutine inside each image,
together with `submission : ShrincsGolf.Submission`, `algorithm_bytes`, and `admission`.
-/

namespace ShrincsGolfCandidate.RiscvPrograms

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.RiscvAsm
  ShrincsGolfCandidate.RiscvHoare ShrincsGolfCandidate.RiscvStep
  ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2

/-! ### 0. Fast `Supported` Helpers (Zero BitVec Kernel Reduction) -/

theorem supported_imm13 (n : Int) (he : n % 2 = 0) : (imm13 n).toNat % 2 = 0 := by
  unfold imm13
  rw [BitVec.toNat_ofInt]
  have h1 : (n % (2 ^ 13 : Nat)).toNat % 2 = 0 := by omega
  exact h1

theorem supported_imm21 (n : Int) (he : n % 2 = 0) : (imm21 n).toNat % 2 = 0 := by
  unfold imm21
  rw [BitVec.toNat_ofInt]
  have h1 : (n % (2 ^ 21 : Nat)).toNat % 2 = 0 := by omega
  exact h1

private theorem sup_append {xs ys : List Instr}
    (hx : ∀ i ∈ xs, Supported i) (hy : ∀ i ∈ ys, Supported i) :
    ∀ i ∈ xs ++ ys, Supported i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hx i h
  · exact hy i h

private theorem sup_subHash1 : ∀ i ∈ subHash1, Supported i := by
  intro i hi; simp only [subHash1, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem sup_subWotsChain : ∀ i ∈ subWotsChain, Supported i := by
  intro i hi; simp only [subWotsChain, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_subWotsSum : ∀ i ∈ subWotsSum, Supported i := by
  intro i hi; simp only [subWotsSum, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_subMerkleClimb : ∀ i ∈ subMerkleClimb, Supported i := by
  intro i hi; simp only [subMerkleClimb, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_subMerkleReduce : ∀ i ∈ subMerkleReduce, Supported i := by
  intro i hi; simp only [subMerkleReduce, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_wlgMain (offH1 : Int) (he : offH1 % 2 = 0) :
    ∀ i ∈ wlgMain offH1, Supported i := by
  intro i hi; simp only [wlgMain, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_wlgDoOne (offWC : Int) (he : offWC % 2 = 0) :
    ∀ i ∈ wlgDoOne offWC, Supported i := by
  intro i hi; simp only [wlgDoOne, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem sup_subWotsLeafGen (offH1 offWC : Int) (h1 : offH1 % 2 = 0) (h2 : offWC % 2 = 0) :
    ∀ i ∈ subWotsLeafGen offH1 offWC, Supported i :=
  sup_append (sup_wlgMain offH1 h1) (sup_wlgDoOne (offWC - 288) (by omega))

private theorem sup_subGrindWots (offH1 offWS : Int) (h1 : offH1 % 2 = 0) (h2 : offWS % 2 = 0) :
    ∀ i ∈ subGrindWots offH1 offWS, Supported i := by
  intro i hi; simp only [subGrindWots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem len_subHash1 : subHash1.length = 6 := rfl
private theorem len_subWotsChain : subWotsChain.length = 22 := rfl
private theorem len_subWotsSum : subWotsSum.length = 23 := rfl
private theorem len_subMerkleClimb : subMerkleClimb.length = 35 := rfl
private theorem len_subMerkleReduce : subMerkleReduce.length = 53 := rfl
private theorem len_wlgMain (o : Int) : (wlgMain o).length = 72 := rfl
private theorem len_wlgDoOne (o : Int) : (wlgDoOne o).length = 44 := rfl
private theorem len_subWotsLeafGen (o1 o2 : Int) : (subWotsLeafGen o1 o2).length = 116 := by
  simp [subWotsLeafGen, len_wlgMain, len_wlgDoOne]
private theorem len_subGrindWots (o1 o2 : Int) : (subGrindWots o1 o2).length = 39 := rfl

/-! ### 1. Keygen Program (`222` instructions = `888` bytes) -/

def keygenDriver : List Instr :=
  [ .LUI rGp 2#20, -- [0] (glob 0, 0x1000)
    .ADDI rS3 rZero (imm12 4), -- [1] (glob 1, 0x1004)
    .ADDI rS4 rZero (imm12 0), -- [2] (glob 2, 0x1008)
    .ADDI rS5 rZero (imm12 0), -- [3] (glob 3, 0x100c)
    .ADDI rS6 rZero (imm12 0), -- [4] (glob 4, 0x1010)
    .LUI rS7 16#20, -- [5] (glob 5, 0x1014)
    .ADDI rS8 rZero (imm12 128), -- [6] (glob 6, 0x1018)
    .JAL rRa (imm21 184), -- [7] (glob 7, 0x101c)
    .SD rS7 rS0 (imm12 0), -- [8] (glob 8, 0x1020)
    .SD rS7 rS1 (imm12 8), -- [9] (glob 9, 0x1024)
    .ADDI rS7 rS7 (imm12 16), -- [10] (glob 10, 0x1028)
    .ADDI rS5 rS5 (imm12 1), -- [11] (glob 11, 0x102c)
    .BNE rS5 rS8 (imm13 (-20)), -- [12] (glob 12, 0x1030)
    .ADDI rA3 rZero (imm12 1035), -- [13] (glob 13, 0x1034)
    .ADDI rA4 rZero (imm12 0), -- [14] (glob 14, 0x1038)
    .ADDI rA5 rZero (imm12 7), -- [15] (glob 15, 0x103c)
    .ADDI rA6 rZero (imm12 0), -- [16] (glob 16, 0x1040)
    .ADDI rA7 rZero (imm12 16), -- [17] (glob 17, 0x1044)
    .ADDI rS2 rZero (imm12 0), -- [18] (glob 18, 0x1048)
    .JAL rRa (imm21 600), -- [19] (glob 19, 0x104c)
    .SD rZero rS0 (imm12 64), -- [20] (glob 20, 0x1050)
    .SD rZero rS1 (imm12 72), -- [21] (glob 21, 0x1054)
    .ADDI rT0 rZero (imm12 1), -- [22] (glob 22, 0x1058)
    .ADDI rA0 rZero (imm12 0), -- [23] (glob 23, 0x105c)
    .ECALL ] -- [24] (glob 24, 0x1060)

private theorem sup_keygenDriver : ∀ i ∈ keygenDriver, Supported i := by
  intro i hi; simp only [keygenDriver, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem len_keygenDriver : keygenDriver.length = 25 := rfl

def keygenCode : List Instr :=
  keygenDriver ++ subHash1 ++ subWotsChain ++ subWotsLeafGen (-112) (-88) ++ subMerkleReduce

def keygenImage : Image := assemble keygenCode

theorem keygenCode_length : keygenCode.length = 222 := by
  simp only [keygenCode, List.length_append, len_keygenDriver, len_subHash1, len_subWotsChain,
    len_subWotsLeafGen, len_subMerkleReduce]

theorem keygenImage_byteSize : keygenImage.byteSize = 888 := by
  simp [Image.byteSize, keygenImage, assemble, keygenCode_length]

theorem keygenCode_supported : ∀ i ∈ keygenCode, Supported i :=
  sup_append (sup_append (sup_append (sup_append sup_keygenDriver sup_subHash1) sup_subWotsChain)
    (sup_subWotsLeafGen (-112) (-88) (by omega) (by omega))) sup_subMerkleReduce

theorem codeAt_keygen : CodeAt keygenImage 0x1000 keygenCode :=
  codeAt_assemble keygenCode keygenCode_supported

theorem codeAt_keygen_driver : CodeAt keygenImage 0x1000 keygenDriver :=
  codeAt_keygen.append_left.append_left.append_left.append_left

theorem codeAt_keygen_hash1 : CodeAt keygenImage 0x1064 subHash1 := by
  have h := codeAt_keygen.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_keygenDriver] using h

theorem codeAt_keygen_wotsChain : CodeAt keygenImage 0x107c subWotsChain := by
  have h := codeAt_keygen.append_left.append_left.append_right
  simpa only [List.length_append, len_keygenDriver, len_subHash1] using h

theorem codeAt_keygen_wotsLeafGen : CodeAt keygenImage 0x10d4 (subWotsLeafGen (-112) (-88)) := by
  have h := codeAt_keygen.append_left.append_right
  simpa only [List.length_append, len_keygenDriver, len_subHash1, len_subWotsChain] using h

theorem codeAt_keygen_merkleReduce : CodeAt keygenImage 0x12a4 subMerkleReduce := by
  have h := codeAt_keygen.append_right
  simpa only [List.length_append, len_keygenDriver, len_subHash1, len_subWotsChain, len_subWotsLeafGen] using h

/-! ### 2. Verify Program (`327` instructions = `1308` bytes) -/

def verifyPhase1 : List Instr :=
  [ .LUI rGp 2#20, -- [0] (glob 0, 0x1000)
    .ADDI rT1 rZero (imm12 3), -- [1] (glob 1, 0x1004)
    .SD rGp rT1 (imm12 0), -- [2] (glob 2, 0x1008)
    .SD rGp rZero (imm12 8), -- [3] (glob 3, 0x100c)
    .LD rT1 rZero (imm12 64), -- [4] (glob 4, 0x1010)
    .SD rGp rT1 (imm12 16), -- [5] (glob 5, 0x1014)
    .LD rT1 rZero (imm12 72), -- [6] (glob 6, 0x1018)
    .SD rGp rT1 (imm12 24), -- [7] (glob 7, 0x101c)
    .LD rT1 rZero (imm12 32), -- [8] (glob 8, 0x1020)
    .SD rGp rT1 (imm12 32), -- [9] (glob 9, 0x1024)
    .LD rT1 rZero (imm12 40), -- [10] (glob 10, 0x1028)
    .SD rGp rT1 (imm12 40), -- [11] (glob 11, 0x102c)
    .LD rT1 rZero (imm12 48), -- [12] (glob 12, 0x1030)
    .SD rGp rT1 (imm12 48), -- [13] (glob 13, 0x1034)
    .LD rT1 rZero (imm12 56), -- [14] (glob 14, 0x1038)
    .SD rGp rT1 (imm12 56), -- [15] (glob 15, 0x103c)
    .JAL rRa (imm21 900), -- [16] (glob 16, 0x1040)
    .LUI rS11 1#20, -- [17] (glob 17, 0x1044)
    .ADDI rS11 rS11 (imm12 384), -- [18] (glob 18, 0x1048)
    .LD rT1 rS11 (imm12 0), -- [19] (glob 19, 0x104c)
    .SLLI rT2 rT1 32#6, -- [20] (glob 20, 0x1050)
    .ORI rT2 rT2 (imm12 4), -- [21] (glob 21, 0x1054)
    .SD rGp rT2 (imm12 0), -- [22] (glob 22, 0x1058)
    .SD rGp rZero (imm12 8), -- [23] (glob 23, 0x105c)
    .LD rT2 rZero (imm12 80), -- [24] (glob 24, 0x1060)
    .SD rGp rT2 (imm12 16), -- [25] (glob 25, 0x1064)
    .LD rT2 rZero (imm12 88), -- [26] (glob 26, 0x1068)
    .SD rGp rT2 (imm12 24), -- [27] (glob 27, 0x106c)
    .LD rT2 rGp (imm12 64), -- [28] (glob 28, 0x1070)
    .SD rGp rT2 (imm12 32), -- [29] (glob 29, 0x1074)
    .LD rT2 rGp (imm12 72), -- [30] (glob 30, 0x1078)
    .SD rGp rT2 (imm12 40), -- [31] (glob 31, 0x107c)
    .LD rT2 rGp (imm12 80), -- [32] (glob 32, 0x1080)
    .SD rGp rT2 (imm12 48), -- [33] (glob 33, 0x1084)
    .LD rT2 rGp (imm12 88), -- [34] (glob 34, 0x1088)
    .SD rGp rT2 (imm12 56), -- [35] (glob 35, 0x108c)
    .JAL rRa (imm21 820), -- [36] (glob 36, 0x1090)
    .LD rT1 rGp (imm12 64), -- [37] (glob 37, 0x1094)
    .SLLI rT2 rT1 47#6, -- [38] (glob 38, 0x1098)
    .BNE rT2 rZero (imm13 796), -- [39] (glob 39, 0x109c)
    .SRLI rS9 rT1 17#6, -- [40] (glob 40, 0x10a0)
    .SLLI rS9 rS9 21#6, -- [41] (glob 41, 0x10a4)
    .SRLI rS9 rS9 21#6, -- [42] (glob 42, 0x10a8)
    .LD rT2 rGp (imm12 72), -- [43] (glob 43, 0x10ac)
    .LD rT3 rGp (imm12 80), -- [44] (glob 44, 0x10b0)
    .SRLI rS7 rT1 60#6, -- [45] (glob 45, 0x10b4)
    .SLLI rT4 rT2 4#6, -- [46] (glob 46, 0x10b8)
    .OR rS7 rS7 rT4, -- [47] (glob 47, 0x10bc)
    .SRLI rS8 rT2 60#6, -- [48] (glob 48, 0x10c0)
    .SLLI rT4 rT3 4#6, -- [49] (glob 49, 0x10c4)
    .OR rS8 rS8 rT4, -- [50] (glob 50, 0x10c8)
    .SRLI rS3 rS9 9#6, -- [51] (glob 51, 0x10cc)
    .ANDI rS4 rS9 (imm12 511), -- [52] (glob 52, 0x10d0)
    .ADDI rS5 rZero (imm12 0), -- [53] (glob 53, 0x10d4)
    .ADDI rS6 rGp (imm12 1040), -- [54] (glob 54, 0x10d8)
    .ADDI rS2 rZero (imm12 96) ] -- [55] (glob 55, 0x10dc)

private theorem sup_verifyPhase1 : ∀ i ∈ verifyPhase1, Supported i := by
  intro i hi; simp only [verifyPhase1, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def verifyPhase2 : List Instr :=
  [ .SLLI rS10 rS7 51#6, -- [0] (glob 56, 0x10e0)
    .SRLI rS10 rS10 51#6, -- [1] (glob 57, 0x10e4)
    .SRLI rS7 rS7 13#6, -- [2] (glob 58, 0x10e8)
    .SLLI rT1 rS8 51#6, -- [3] (glob 59, 0x10ec)
    .OR rS7 rS7 rT1, -- [4] (glob 60, 0x10f0)
    .SRLI rS8 rS8 13#6, -- [5] (glob 61, 0x10f4)
    .SLLI rT1 rS5 9#6, -- [6] (glob 62, 0x10f8)
    .ADD rT1 rT1 rS4, -- [7] (glob 63, 0x10fc)
    .SLLI rT1 rT1 16#6, -- [8] (glob 64, 0x1100)
    .SLLI rT2 rS10 32#6, -- [9] (glob 65, 0x1104)
    .OR rT2 rT1 rT2, -- [10] (glob 66, 0x1108)
    .ORI rT2 rT2 (imm12 6), -- [11] (glob 67, 0x110c)
    .SD rGp rT2 (imm12 0), -- [12] (glob 68, 0x1110)
    .SD rGp rS3 (imm12 8), -- [13] (glob 69, 0x1114)
    .LD rT2 rS2 (imm12 0), -- [14] (glob 70, 0x1118)
    .SD rGp rT2 (imm12 16), -- [15] (glob 71, 0x111c)
    .LD rT2 rS2 (imm12 8), -- [16] (glob 72, 0x1120)
    .SD rGp rT2 (imm12 24), -- [17] (glob 73, 0x1124)
    .ADDI rS2 rS2 (imm12 16), -- [18] (glob 74, 0x1128)
    .SD rGp rZero (imm12 32), -- [19] (glob 75, 0x112c)
    .SD rGp rZero (imm12 40), -- [20] (glob 76, 0x1130)
    .SD rGp rZero (imm12 48), -- [21] (glob 77, 0x1134)
    .SD rGp rZero (imm12 56), -- [22] (glob 78, 0x1138)
    .JAL rRa (imm21 648), -- [23] (glob 79, 0x113c)
    .LD rS0 rGp (imm12 64), -- [24] (glob 80, 0x1140)
    .LD rS1 rGp (imm12 72), -- [25] (glob 81, 0x1144)
    .SLLI rA3 rS5 9#6, -- [26] (glob 82, 0x1148)
    .ADD rA3 rA3 rS4, -- [27] (glob 83, 0x114c)
    .SLLI rA3 rA3 16#6, -- [28] (glob 84, 0x1150)
    .ORI rA3 rA3 (imm12 7), -- [29] (glob 85, 0x1154)
    .ADDI rA4 rS3 (imm12 0), -- [30] (glob 86, 0x1158)
    .ADDI rA5 rZero (imm12 13), -- [31] (glob 87, 0x115c)
    .ADDI rA6 rS10 (imm12 0), -- [32] (glob 88, 0x1160)
    .ADDI rA7 rZero (imm12 8), -- [33] (glob 89, 0x1164)
    .JAL rRa (imm21 808), -- [34] (glob 90, 0x1168)
    .SD rS6 rS0 (imm12 0), -- [35] (glob 91, 0x116c)
    .SD rS6 rS1 (imm12 8), -- [36] (glob 92, 0x1170)
    .ADDI rS6 rS6 (imm12 16), -- [37] (glob 93, 0x1174)
    .ADDI rS5 rS5 (imm12 1), -- [38] (glob 94, 0x1178)
    .ADDI rT1 rZero (imm12 9), -- [39] (glob 95, 0x117c)
    .BNE rS5 rT1 (imm13 (-160)), -- [40] (glob 96, 0x1180)
    .SLLI rT1 rS4 16#6, -- [41] (glob 97, 0x1184)
    .ORI rT1 rT1 (imm12 8), -- [42] (glob 98, 0x1188)
    .SD rGp rT1 (imm12 1024), -- [43] (glob 99, 0x118c)
    .SD rGp rS3 (imm12 1032), -- [44] (glob 100, 0x1190)
    .SD rGp rZero (imm12 1184), -- [45] (glob 101, 0x1194)
    .SD rGp rZero (imm12 1192), -- [46] (glob 102, 0x1198)
    .SD rGp rZero (imm12 1200), -- [47] (glob 103, 0x119c)
    .SD rGp rZero (imm12 1208), -- [48] (glob 104, 0x11a0)
    .ADDI rT0 rZero (imm12 0), -- [49] (glob 105, 0x11a4)
    .ADDI rA0 rGp (imm12 1024), -- [50] (glob 106, 0x11a8)
    .ADDI rA1 rZero (imm12 192), -- [51] (glob 107, 0x11ac)
    .ADDI rA2 rGp (imm12 64), -- [52] (glob 108, 0x11b0)
    .ECALL, -- [53] (glob 109, 0x11b4)
    .LD rT1 rGp (imm12 64), -- [54] (glob 110, 0x11b8)
    .SD rGp rT1 (imm12 160), -- [55] (glob 111, 0x11bc)
    .LD rT1 rGp (imm12 72), -- [56] (glob 112, 0x11c0)
    .SD rGp rT1 (imm12 168), -- [57] (glob 113, 0x11c4)
    .LD rT1 rS11 (imm12 0), -- [58] (glob 114, 0x11c8)
    .LD rT2 rS11 (imm12 8), -- [59] (glob 115, 0x11cc)
    .SRLI rS7 rT1 32#6, -- [60] (glob 116, 0x11d0)
    .SLLI rT3 rT2 32#6, -- [61] (glob 117, 0x11d4)
    .OR rS7 rS7 rT3, -- [62] (glob 118, 0x11d8)
    .SRLI rS8 rT2 32#6, -- [63] (glob 119, 0x11dc)
    .ADDI rS5 rZero (imm12 0) ] -- [64] (glob 120, 0x11e0)

private theorem sup_verifyPhase2 : ∀ i ∈ verifyPhase2, Supported i := by
  intro i hi; simp only [verifyPhase2, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def verifyPhase3 : List Instr :=
  [ .ADDI rT1 rZero (imm12 4), -- [0] (glob 121, 0x11e4)
    .BEQ rS5 rT1 (imm13 20), -- [1] (glob 122, 0x11e8)
    .ADDI rS10 rZero (imm12 9), -- [2] (glob 123, 0x11ec)
    .SRLI rS3 rS9 9#6, -- [3] (glob 124, 0x11f0)
    .ANDI rS4 rS9 (imm12 511), -- [4] (glob 125, 0x11f4)
    .JAL rZero (imm21 16), -- [5] (glob 126, 0x11f8)
    .ADDI rS10 rZero (imm12 7), -- [6] (glob 127, 0x11fc)
    .SRLI rS3 rS9 7#6, -- [7] (glob 128, 0x1200)
    .ANDI rS4 rS9 (imm12 127), -- [8] (glob 129, 0x1204)
    .SLLI rT1 rS7 48#6, -- [9] (glob 130, 0x1208)
    .SRLI rT1 rT1 48#6, -- [10] (glob 131, 0x120c)
    .SRLI rS7 rS7 16#6, -- [11] (glob 132, 0x1210)
    .SLLI rT2 rS8 48#6, -- [12] (glob 133, 0x1214)
    .OR rS7 rS7 rT2, -- [13] (glob 134, 0x1218)
    .SRLI rS8 rS8 16#6, -- [14] (glob 135, 0x121c)
    .SLLI rT2 rS5 8#6, -- [15] (glob 136, 0x1220)
    .SLLI rT3 rS4 16#6, -- [16] (glob 137, 0x1224)
    .OR rT2 rT2 rT3, -- [17] (glob 138, 0x1228)
    .SLLI rT1 rT1 32#6, -- [18] (glob 139, 0x122c)
    .OR rT1 rT2 rT1, -- [19] (glob 140, 0x1230)
    .ORI rT1 rT1 (imm12 5), -- [20] (glob 141, 0x1234)
    .SD rGp rT1 (imm12 0), -- [21] (glob 142, 0x1238)
    .SD rGp rS3 (imm12 8), -- [22] (glob 143, 0x123c)
    .LD rT1 rGp (imm12 160), -- [23] (glob 144, 0x1240)
    .SD rGp rT1 (imm12 16), -- [24] (glob 145, 0x1244)
    .LD rT1 rGp (imm12 168), -- [25] (glob 146, 0x1248)
    .SD rGp rT1 (imm12 24), -- [26] (glob 147, 0x124c)
    .SD rGp rZero (imm12 32), -- [27] (glob 148, 0x1250)
    .SD rGp rZero (imm12 40), -- [28] (glob 149, 0x1254)
    .SD rGp rZero (imm12 48), -- [29] (glob 150, 0x1258)
    .SD rGp rZero (imm12 56), -- [30] (glob 151, 0x125c)
    .JAL rRa (imm21 356), -- [31] (glob 152, 0x1260)
    .LD rS0 rGp (imm12 64), -- [32] (glob 153, 0x1264)
    .LD rS1 rGp (imm12 72), -- [33] (glob 154, 0x1268)
    .JAL rRa (imm21 456), -- [34] (glob 155, 0x126c)
    .ADDI rT1 rZero (imm12 830), -- [35] (glob 156, 0x1270)
    .BNE rA0 rT1 (imm13 324), -- [36] (glob 157, 0x1274)
    .ADDI rSp rSp (imm12 (-16)), -- [37] (glob 158, 0x1278)
    .SD rSp rS7 (imm12 0), -- [38] (glob 159, 0x127c)
    .SD rSp rS8 (imm12 8), -- [39] (glob 160, 0x1280)
    .ADDI rS7 rS0 (imm12 0), -- [40] (glob 161, 0x1284)
    .ADDI rS8 rS1 (imm12 0), -- [41] (glob 162, 0x1288)
    .ADDI rS6 rGp (imm12 1040), -- [42] (glob 163, 0x128c)
    .ADDI rS11 rZero (imm12 0) ] -- [43] (glob 164, 0x1290)

private theorem sup_verifyPhase3 : ∀ i ∈ verifyPhase3, Supported i := by
  intro i hi; simp only [verifyPhase3, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def verifyPhase4 : List Instr :=
  [ .SLTIU rT1 rS11 (imm12 2), -- [0] (glob 165, 0x1294)
    .BNE rT1 rZero (imm13 32), -- [1] (glob 166, 0x1298)
    .ANDI rA5 rS7 (imm12 63), -- [2] (glob 167, 0x129c)
    .ADDI rT2 rZero (imm12 63), -- [3] (glob 168, 0x12a0)
    .SRLI rS7 rS7 6#6, -- [4] (glob 169, 0x12a4)
    .SLLI rT3 rS8 58#6, -- [5] (glob 170, 0x12a8)
    .OR rS7 rS7 rT3, -- [6] (glob 171, 0x12ac)
    .SRLI rS8 rS8 6#6, -- [7] (glob 172, 0x12b0)
    .JAL rZero (imm21 28), -- [8] (glob 173, 0x12b4)
    .ANDI rA5 rS7 (imm12 127), -- [9] (glob 174, 0x12b8)
    .ADDI rT2 rZero (imm12 127), -- [10] (glob 175, 0x12bc)
    .SRLI rS7 rS7 7#6, -- [11] (glob 176, 0x12c0)
    .SLLI rT3 rS8 57#6, -- [12] (glob 177, 0x12c4)
    .OR rS7 rS7 rT3, -- [13] (glob 178, 0x12c8)
    .SRLI rS8 rS8 7#6, -- [14] (glob 179, 0x12cc)
    .SUB rA6 rT2 rA5, -- [15] (glob 180, 0x12d0)
    .LD rS0 rS2 (imm12 0), -- [16] (glob 181, 0x12d4)
    .LD rS1 rS2 (imm12 8), -- [17] (glob 182, 0x12d8)
    .ADDI rS2 rS2 (imm12 16), -- [18] (glob 183, 0x12dc)
    .SLLI rA3 rS5 8#6, -- [19] (glob 184, 0x12e0)
    .SLLI rT1 rS4 16#6, -- [20] (glob 185, 0x12e4)
    .OR rA3 rA3 rT1, -- [21] (glob 186, 0x12e8)
    .SLLI rT1 rS11 40#6, -- [22] (glob 187, 0x12ec)
    .OR rA3 rA3 rT1, -- [23] (glob 188, 0x12f0)
    .ORI rA3 rA3 (imm12 9), -- [24] (glob 189, 0x12f4)
    .ADDI rA4 rS3 (imm12 0), -- [25] (glob 190, 0x12f8)
    .JAL rRa (imm21 224), -- [26] (glob 191, 0x12fc)
    .SD rS6 rS0 (imm12 0), -- [27] (glob 192, 0x1300)
    .SD rS6 rS1 (imm12 8), -- [28] (glob 193, 0x1304)
    .ADDI rS6 rS6 (imm12 16), -- [29] (glob 194, 0x1308)
    .ADDI rS11 rS11 (imm12 1), -- [30] (glob 195, 0x130c)
    .ADDI rT1 rZero (imm12 21), -- [31] (glob 196, 0x1310)
    .BNE rS11 rT1 (imm13 (-128)), -- [32] (glob 197, 0x1314)
    .LD rS7 rSp (imm12 0), -- [33] (glob 198, 0x1318)
    .LD rS8 rSp (imm12 8), -- [34] (glob 199, 0x131c)
    .ADDI rSp rSp (imm12 16) ] -- [35] (glob 200, 0x1320)

private theorem sup_verifyPhase4 : ∀ i ∈ verifyPhase4, Supported i := by
  intro i hi; simp only [verifyPhase4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def verifyPhase5 : List Instr :=
  [ .SLLI rT1 rS5 8#6, -- [0] (glob 201, 0x1324)
    .SLLI rT2 rS4 16#6, -- [1] (glob 202, 0x1328)
    .OR rT1 rT1 rT2, -- [2] (glob 203, 0x132c)
    .ORI rT1 rT1 (imm12 10), -- [3] (glob 204, 0x1330)
    .SD rGp rT1 (imm12 1024), -- [4] (glob 205, 0x1334)
    .SD rGp rS3 (imm12 1032), -- [5] (glob 206, 0x1338)
    .SD rGp rZero (imm12 1376), -- [6] (glob 207, 0x133c)
    .SD rGp rZero (imm12 1384), -- [7] (glob 208, 0x1340)
    .SD rGp rZero (imm12 1392), -- [8] (glob 209, 0x1344)
    .SD rGp rZero (imm12 1400), -- [9] (glob 210, 0x1348)
    .ADDI rT0 rZero (imm12 0), -- [10] (glob 211, 0x134c)
    .ADDI rA0 rGp (imm12 1024), -- [11] (glob 212, 0x1350)
    .ADDI rA1 rZero (imm12 384), -- [12] (glob 213, 0x1354)
    .ADDI rA2 rGp (imm12 64), -- [13] (glob 214, 0x1358)
    .ECALL, -- [14] (glob 215, 0x135c)
    .LD rS0 rGp (imm12 64), -- [15] (glob 216, 0x1360)
    .LD rS1 rGp (imm12 72), -- [16] (glob 217, 0x1364)
    .SLLI rA3 rS5 8#6, -- [17] (glob 218, 0x1368)
    .ORI rA3 rA3 (imm12 11), -- [18] (glob 219, 0x136c)
    .ADDI rA4 rS3 (imm12 0), -- [19] (glob 220, 0x1370)
    .ADDI rA5 rS10 (imm12 0), -- [20] (glob 221, 0x1374)
    .ADDI rA6 rS4 (imm12 0), -- [21] (glob 222, 0x1378)
    .ADDI rA7 rZero (imm12 16), -- [22] (glob 223, 0x137c)
    .JAL rRa (imm21 272), -- [23] (glob 224, 0x1380)
    .SD rGp rS0 (imm12 160), -- [24] (glob 225, 0x1384)
    .SD rGp rS1 (imm12 168), -- [25] (glob 226, 0x1388)
    .ADDI rS9 rS3 (imm12 0), -- [26] (glob 227, 0x138c)
    .ADDI rS5 rS5 (imm12 1), -- [27] (glob 228, 0x1390)
    .ADDI rT1 rZero (imm12 5), -- [28] (glob 229, 0x1394)
    .BNE rS5 rT1 (imm13 (-436)), -- [29] (glob 230, 0x1398)
    .LD rT1 rZero (imm12 64), -- [30] (glob 231, 0x139c)
    .BNE rS0 rT1 (imm13 24), -- [31] (glob 232, 0x13a0)
    .LD rT1 rZero (imm12 72), -- [32] (glob 233, 0x13a4)
    .BNE rS1 rT1 (imm13 16), -- [33] (glob 234, 0x13a8)
    .ADDI rT0 rZero (imm12 1), -- [34] (glob 235, 0x13ac)
    .ADDI rA0 rZero (imm12 0), -- [35] (glob 236, 0x13b0)
    .ECALL, -- [36] (glob 237, 0x13b4)
    .ADDI rT0 rZero (imm12 1), -- [37] (glob 238, 0x13b8)
    .ADDI rA0 rZero (imm12 1), -- [38] (glob 239, 0x13bc)
    .ECALL ] -- [39] (glob 240, 0x13c0)

private theorem sup_verifyPhase5 : ∀ i ∈ verifyPhase5, Supported i := by
  intro i hi; simp only [verifyPhase5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem len_verifyPhase1 : verifyPhase1.length = 56 := rfl
private theorem len_verifyPhase2 : verifyPhase2.length = 65 := rfl
private theorem len_verifyPhase3 : verifyPhase3.length = 44 := rfl
private theorem len_verifyPhase4 : verifyPhase4.length = 36 := rfl
private theorem len_verifyPhase5 : verifyPhase5.length = 40 := rfl

def verifyCode : List Instr :=
  verifyPhase1 ++ verifyPhase2 ++ verifyPhase3 ++ verifyPhase4 ++ verifyPhase5 ++
  subHash1 ++ subWotsChain ++ subWotsSum ++ subMerkleClimb

def verifyImage : Image := assemble verifyCode

theorem verifyCode_length : verifyCode.length = 327 := by
  simp only [verifyCode, List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3,
    len_verifyPhase4, len_verifyPhase5, len_subHash1, len_subWotsChain, len_subWotsSum, len_subMerkleClimb]

theorem verifyImage_byteSize : verifyImage.byteSize = 1308 := by
  simp [Image.byteSize, verifyImage, assemble, verifyCode_length]

theorem verifyCode_supported : ∀ i ∈ verifyCode, Supported i :=
  sup_append (sup_append (sup_append (sup_append (sup_append (sup_append (sup_append (sup_append
    sup_verifyPhase1 sup_verifyPhase2) sup_verifyPhase3) sup_verifyPhase4) sup_verifyPhase5)
    sup_subHash1) sup_subWotsChain) sup_subWotsSum) sup_subMerkleClimb

theorem codeAt_verify : CodeAt verifyImage 0x1000 verifyCode :=
  codeAt_assemble verifyCode verifyCode_supported

theorem codeAt_verify_p1 : CodeAt verifyImage 0x1000 verifyPhase1 :=
  codeAt_verify.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_left

theorem codeAt_verify_p2 : CodeAt verifyImage 0x10e0 verifyPhase2 := by
  have h := codeAt_verify.append_left.append_left.append_left.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1] using h

theorem codeAt_verify_p3 : CodeAt verifyImage 0x11e4 verifyPhase3 := by
  have h := codeAt_verify.append_left.append_left.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2] using h

theorem codeAt_verify_p4 : CodeAt verifyImage 0x1294 verifyPhase4 := by
  have h := codeAt_verify.append_left.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3] using h

theorem codeAt_verify_p5 : CodeAt verifyImage 0x1324 verifyPhase5 := by
  have h := codeAt_verify.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3, len_verifyPhase4] using h

theorem codeAt_verify_hash1 : CodeAt verifyImage 0x13c4 subHash1 := by
  have h := codeAt_verify.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3, len_verifyPhase4, len_verifyPhase5] using h

theorem codeAt_verify_wotsChain : CodeAt verifyImage 0x13dc subWotsChain := by
  have h := codeAt_verify.append_left.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3, len_verifyPhase4, len_verifyPhase5, len_subHash1] using h

theorem codeAt_verify_wotsSum : CodeAt verifyImage 0x1434 subWotsSum := by
  have h := codeAt_verify.append_left.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3, len_verifyPhase4, len_verifyPhase5, len_subHash1, len_subWotsChain] using h

theorem codeAt_verify_merkleClimb : CodeAt verifyImage 0x1490 subMerkleClimb := by
  have h := codeAt_verify.append_right
  simpa only [List.length_append, len_verifyPhase1, len_verifyPhase2, len_verifyPhase3, len_verifyPhase4, len_verifyPhase5, len_subHash1, len_subWotsChain, len_subWotsSum] using h

/-! ### 3. Sign Program (`563` instructions = `2252` bytes) -/

def signPhase1 : List Instr :=
  [ .LUI rGp 2#20, -- [0] (glob 0, 0x1000)
    .ADDI rS3 rZero (imm12 4), -- [1] (glob 1, 0x1004)
    .ADDI rS4 rZero (imm12 0), -- [2] (glob 2, 0x1008)
    .ADDI rS5 rZero (imm12 0), -- [3] (glob 3, 0x100c)
    .ADDI rS6 rZero (imm12 0), -- [4] (glob 4, 0x1010)
    .LUI rS7 4#20, -- [5] (glob 5, 0x1014)
    .LUI rS8 16#20, -- [6] (glob 6, 0x1018)
    .ADDI rS9 rZero (imm12 128), -- [7] (glob 7, 0x101c)
    .JAL rRa (imm21 1388), -- [8] (glob 8, 0x1020)
    .SD rS7 rS0 (imm12 0), -- [9] (glob 9, 0x1024)
    .SD rS7 rS1 (imm12 8), -- [10] (glob 10, 0x1028)
    .SD rS8 rS0 (imm12 0), -- [11] (glob 11, 0x102c)
    .SD rS8 rS1 (imm12 8), -- [12] (glob 12, 0x1030)
    .ADDI rS7 rS7 (imm12 16), -- [13] (glob 13, 0x1034)
    .ADDI rS8 rS8 (imm12 16), -- [14] (glob 14, 0x1038)
    .ADDI rS5 rS5 (imm12 1), -- [15] (glob 15, 0x103c)
    .BNE rS5 rS9 (imm13 (-32)), -- [16] (glob 16, 0x1040)
    .ADDI rA3 rZero (imm12 1035), -- [17] (glob 17, 0x1044)
    .ADDI rA4 rZero (imm12 0), -- [18] (glob 18, 0x1048)
    .ADDI rA5 rZero (imm12 7), -- [19] (glob 19, 0x104c)
    .ADDI rA6 rZero (imm12 0), -- [20] (glob 20, 0x1050)
    .ADDI rA7 rZero (imm12 16), -- [21] (glob 21, 0x1054)
    .ADDI rS2 rZero (imm12 0), -- [22] (glob 22, 0x1058)
    .JAL rRa (imm21 1792), -- [23] (glob 23, 0x105c)
    .SD rGp rS0 (imm12 176), -- [24] (glob 24, 0x1060)
    .SD rGp rS1 (imm12 184), -- [25] (glob 25, 0x1064)
    .SD rGp rZero (imm12 0), -- [26] (glob 26, 0x1068)
    .SD rGp rZero (imm12 8), -- [27] (glob 27, 0x106c)
    .LD rT1 rZero (imm12 16), -- [28] (glob 28, 0x1070)
    .SD rGp rT1 (imm12 16), -- [29] (glob 29, 0x1074)
    .LD rT1 rZero (imm12 24), -- [30] (glob 30, 0x1078)
    .SD rGp rT1 (imm12 24), -- [31] (glob 31, 0x107c)
    .LD rT1 rZero (imm12 32), -- [32] (glob 32, 0x1080)
    .SD rGp rT1 (imm12 32), -- [33] (glob 33, 0x1084)
    .LD rT1 rZero (imm12 40), -- [34] (glob 34, 0x1088)
    .SD rGp rT1 (imm12 40), -- [35] (glob 35, 0x108c)
    .LD rT1 rZero (imm12 48), -- [36] (glob 36, 0x1090)
    .SD rGp rT1 (imm12 48), -- [37] (glob 37, 0x1094)
    .LD rT1 rZero (imm12 56), -- [38] (glob 38, 0x1098)
    .SD rGp rT1 (imm12 56), -- [39] (glob 39, 0x109c)
    .JAL rRa (imm21 1056), -- [40] (glob 40, 0x10a0)
    .LD rT1 rGp (imm12 64), -- [41] (glob 41, 0x10a4)
    .SD rZero rT1 (imm12 80), -- [42] (glob 42, 0x10a8)
    .LD rT1 rGp (imm12 72), -- [43] (glob 43, 0x10ac)
    .SD rZero rT1 (imm12 88), -- [44] (glob 44, 0x10b0)
    .ADDI rT1 rZero (imm12 3), -- [45] (glob 45, 0x10b4)
    .SD rGp rT1 (imm12 0), -- [46] (glob 46, 0x10b8)
    .LD rT1 rGp (imm12 176), -- [47] (glob 47, 0x10bc)
    .SD rGp rT1 (imm12 16), -- [48] (glob 48, 0x10c0)
    .LD rT1 rGp (imm12 184), -- [49] (glob 49, 0x10c4)
    .SD rGp rT1 (imm12 24), -- [50] (glob 50, 0x10c8)
    .JAL rRa (imm21 1012) ] -- [51] (glob 51, 0x10cc)

private theorem sup_signPhase1 : ∀ i ∈ signPhase1, Supported i := by
  intro i hi; simp only [signPhase1, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase2 : List Instr :=
  [ .LD rT1 rZero (imm12 80), -- [0] (glob 52, 0x10d0)
    .SD rGp rT1 (imm12 16), -- [1] (glob 53, 0x10d4)
    .LD rT1 rZero (imm12 88), -- [2] (glob 54, 0x10d8)
    .SD rGp rT1 (imm12 24), -- [3] (glob 55, 0x10dc)
    .LD rT1 rGp (imm12 64), -- [4] (glob 56, 0x10e0)
    .SD rGp rT1 (imm12 32), -- [5] (glob 57, 0x10e4)
    .LD rT1 rGp (imm12 72), -- [6] (glob 58, 0x10e8)
    .SD rGp rT1 (imm12 40), -- [7] (glob 59, 0x10ec)
    .LD rT1 rGp (imm12 80), -- [8] (glob 60, 0x10f0)
    .SD rGp rT1 (imm12 48), -- [9] (glob 61, 0x10f4)
    .LD rT1 rGp (imm12 88), -- [10] (glob 62, 0x10f8)
    .SD rGp rT1 (imm12 56), -- [11] (glob 63, 0x10fc)
    .ADDI rS9 rZero (imm12 0), -- [12] (glob 64, 0x1100)
    .LUI rS10 8594#20, -- [13] (glob 65, 0x1104)
    .ADDI rT0 rZero (imm12 0), -- [14] (glob 66, 0x1108)
    .ADDI rA0 rGp (imm12 0), -- [15] (glob 67, 0x110c)
    .ADDI rA1 rZero (imm12 64), -- [16] (glob 68, 0x1110)
    .ADDI rA2 rGp (imm12 64), -- [17] (glob 69, 0x1114)
    .SLLI rT1 rS9 32#6, -- [18] (glob 70, 0x1118)
    .ORI rT1 rT1 (imm12 4), -- [19] (glob 71, 0x111c)
    .SD rGp rT1 (imm12 0), -- [20] (glob 72, 0x1120)
    .ECALL, -- [21] (glob 73, 0x1124)
    .LD rT1 rGp (imm12 64), -- [22] (glob 74, 0x1128)
    .SLLI rT2 rT1 47#6, -- [23] (glob 75, 0x112c)
    .BEQ rT2 rZero (imm13 16), -- [24] (glob 76, 0x1130)
    .ADDI rS9 rS9 (imm12 1), -- [25] (glob 77, 0x1134)
    .BNE rS9 rS10 (imm13 (-32)), -- [26] (glob 78, 0x1138)
    .JAL rZero (imm21 888), -- [27] (glob 79, 0x113c)
    .SD rGp rS9 (imm12 128), -- [28] (glob 80, 0x1140)
    .SD rGp rZero (imm12 136), -- [29] (glob 81, 0x1144)
    .LD rT1 rGp (imm12 64), -- [30] (glob 82, 0x1148)
    .LD rT2 rGp (imm12 72), -- [31] (glob 83, 0x114c)
    .LD rT3 rGp (imm12 80), -- [32] (glob 84, 0x1150)
    .SRLI rS9 rT1 17#6, -- [33] (glob 85, 0x1154)
    .SLLI rS9 rS9 21#6, -- [34] (glob 86, 0x1158)
    .SRLI rS9 rS9 21#6, -- [35] (glob 87, 0x115c)
    .SRLI rS7 rT1 60#6, -- [36] (glob 88, 0x1160)
    .SLLI rT4 rT2 4#6, -- [37] (glob 89, 0x1164)
    .OR rS7 rS7 rT4, -- [38] (glob 90, 0x1168)
    .SRLI rS8 rT2 60#6, -- [39] (glob 91, 0x116c)
    .SLLI rT4 rT3 4#6, -- [40] (glob 92, 0x1170)
    .OR rS8 rS8 rT4, -- [41] (glob 93, 0x1174)
    .SRLI rS3 rS9 9#6, -- [42] (glob 94, 0x1178)
    .ANDI rS4 rS9 (imm12 511), -- [43] (glob 95, 0x117c)
    .ADDI rS5 rZero (imm12 0), -- [44] (glob 96, 0x1180)
    .ADDI rS6 rGp (imm12 1040), -- [45] (glob 97, 0x1184)
    .ADDI rS11 rZero (imm12 96) ] -- [46] (glob 98, 0x1188)

private theorem sup_signPhase2 : ∀ i ∈ signPhase2, Supported i := by
  intro i hi; simp only [signPhase2, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase3a : List Instr :=
  [ .SLLI rS10 rS7 51#6, -- [0] (glob 99, 0x118c)
    .SRLI rS10 rS10 51#6, -- [1] (glob 100, 0x1190)
    .SRLI rS7 rS7 13#6, -- [2] (glob 101, 0x1194)
    .SLLI rT1 rS8 51#6, -- [3] (glob 102, 0x1198)
    .OR rS7 rS7 rT1, -- [4] (glob 103, 0x119c)
    .SRLI rS8 rS8 13#6, -- [5] (glob 104, 0x11a0)
    .ADDI rSp rSp (imm12 (-24)), -- [6] (glob 105, 0x11a4)
    .SD rSp rS7 (imm12 0), -- [7] (glob 106, 0x11a8)
    .SD rSp rS8 (imm12 8), -- [8] (glob 107, 0x11ac)
    .SD rSp rS9 (imm12 16), -- [9] (glob 108, 0x11b0)
    .ADDI rS7 rZero (imm12 0), -- [10] (glob 109, 0x11b4)
    .LUI rS8 16#20, -- [11] (glob 110, 0x11b8)
    .SLLI rS9 rS5 9#6, -- [12] (glob 111, 0x11bc)
    .ADD rS9 rS9 rS4, -- [13] (glob 112, 0x11c0)
    .SLLI rS9 rS9 16#6 ] -- [14] (glob 113, 0x11c4)

private theorem sup_signPhase3a : ∀ i ∈ signPhase3a, Supported i := by
  intro i hi; simp only [signPhase3a, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase3b : List Instr :=
  [ .ORI rT1 rS9 (imm12 1), -- [0] (glob 114, 0x11c8)
    .SLLI rT2 rS7 32#6, -- [1] (glob 115, 0x11cc)
    .OR rT1 rT1 rT2, -- [2] (glob 116, 0x11d0)
    .SD rGp rT1 (imm12 0), -- [3] (glob 117, 0x11d4)
    .SD rGp rS3 (imm12 8), -- [4] (glob 118, 0x11d8)
    .LD rT1 rZero (imm12 0), -- [5] (glob 119, 0x11dc)
    .SD rGp rT1 (imm12 16), -- [6] (glob 120, 0x11e0)
    .LD rT1 rZero (imm12 8), -- [7] (glob 121, 0x11e4)
    .SD rGp rT1 (imm12 24), -- [8] (glob 122, 0x11e8)
    .LD rT1 rZero (imm12 16), -- [9] (glob 123, 0x11ec)
    .SD rGp rT1 (imm12 32), -- [10] (glob 124, 0x11f0)
    .LD rT1 rZero (imm12 24), -- [11] (glob 125, 0x11f4)
    .SD rGp rT1 (imm12 40), -- [12] (glob 126, 0x11f8)
    .SD rGp rZero (imm12 48), -- [13] (glob 127, 0x11fc)
    .SD rGp rZero (imm12 56), -- [14] (glob 128, 0x1200)
    .JAL rRa (imm21 700), -- [15] (glob 129, 0x1204)
    .LD rT2 rGp (imm12 64), -- [16] (glob 130, 0x1208)
    .LD rT3 rGp (imm12 72), -- [17] (glob 131, 0x120c)
    .LD rT4 rGp (imm12 80), -- [18] (glob 132, 0x1210)
    .LD rT5 rGp (imm12 88), -- [19] (glob 133, 0x1214)
    .SLLI rT6 rS7 1#6, -- [20] (glob 134, 0x1218)
    .BNE rT6 rS10 (imm13 12), -- [21] (glob 135, 0x121c)
    .SD rS11 rT2 (imm12 0), -- [22] (glob 136, 0x1220)
    .SD rS11 rT3 (imm12 8), -- [23] (glob 137, 0x1224)
    .ADDI rT6 rT6 (imm12 1), -- [24] (glob 138, 0x1228)
    .BNE rT6 rS10 (imm13 12), -- [25] (glob 139, 0x122c)
    .SD rS11 rT4 (imm12 0), -- [26] (glob 140, 0x1230)
    .SD rS11 rT5 (imm12 8), -- [27] (glob 141, 0x1234)
    .SLLI rT6 rS7 33#6, -- [28] (glob 142, 0x1238)
    .OR rT1 rS9 rT6, -- [29] (glob 143, 0x123c)
    .ORI rT1 rT1 (imm12 6), -- [30] (glob 144, 0x1240)
    .SD rGp rT1 (imm12 0), -- [31] (glob 145, 0x1244)
    .SD rGp rT2 (imm12 16), -- [32] (glob 146, 0x1248)
    .SD rGp rT3 (imm12 24), -- [33] (glob 147, 0x124c)
    .SD rGp rZero (imm12 32), -- [34] (glob 148, 0x1250)
    .SD rGp rZero (imm12 40), -- [35] (glob 149, 0x1254)
    .JAL rRa (imm21 616), -- [36] (glob 150, 0x1258)
    .LD rT1 rGp (imm12 64), -- [37] (glob 151, 0x125c)
    .SD rS8 rT1 (imm12 0), -- [38] (glob 152, 0x1260)
    .LD rT1 rGp (imm12 72), -- [39] (glob 153, 0x1264)
    .SD rS8 rT1 (imm12 8), -- [40] (glob 154, 0x1268)
    .SLLI rT6 rS7 1#6, -- [41] (glob 155, 0x126c)
    .ADDI rT6 rT6 (imm12 1), -- [42] (glob 156, 0x1270)
    .SLLI rT6 rT6 32#6, -- [43] (glob 157, 0x1274)
    .OR rT1 rS9 rT6, -- [44] (glob 158, 0x1278)
    .ORI rT1 rT1 (imm12 6), -- [45] (glob 159, 0x127c)
    .SD rGp rT1 (imm12 0), -- [46] (glob 160, 0x1280)
    .SD rGp rT4 (imm12 16), -- [47] (glob 161, 0x1284)
    .SD rGp rT5 (imm12 24), -- [48] (glob 162, 0x1288)
    .JAL rRa (imm21 564), -- [49] (glob 163, 0x128c)
    .LD rT1 rGp (imm12 64), -- [50] (glob 164, 0x1290)
    .SD rS8 rT1 (imm12 16), -- [51] (glob 165, 0x1294)
    .LD rT1 rGp (imm12 72), -- [52] (glob 166, 0x1298)
    .SD rS8 rT1 (imm12 24), -- [53] (glob 167, 0x129c)
    .ADDI rS8 rS8 (imm12 32), -- [54] (glob 168, 0x12a0)
    .ADDI rS7 rS7 (imm12 1), -- [55] (glob 169, 0x12a4)
    .LUI rT1 1#20, -- [56] (glob 170, 0x12a8)
    .BNE rS7 rT1 (imm13 (-228)) ] -- [57] (glob 171, 0x12ac)

private theorem sup_signPhase3b : ∀ i ∈ signPhase3b, Supported i := by
  intro i hi; simp only [signPhase3b, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase4 : List Instr :=
  [ .ORI rA3 rS9 (imm12 7), -- [0] (glob 172, 0x12b0)
    .ADDI rA4 rS3 (imm12 0), -- [1] (glob 173, 0x12b4)
    .ADDI rA5 rZero (imm12 13), -- [2] (glob 174, 0x12b8)
    .ADDI rA6 rS10 (imm12 0), -- [3] (glob 175, 0x12bc)
    .ADDI rA7 rZero (imm12 8), -- [4] (glob 176, 0x12c0)
    .ADDI rS2 rS11 (imm12 16), -- [5] (glob 177, 0x12c4)
    .JAL rRa (imm21 1172), -- [6] (glob 178, 0x12c8)
    .ADDI rS11 rS2 (imm12 0), -- [7] (glob 179, 0x12cc)
    .SD rS6 rS0 (imm12 0), -- [8] (glob 180, 0x12d0)
    .SD rS6 rS1 (imm12 8), -- [9] (glob 181, 0x12d4)
    .ADDI rS6 rS6 (imm12 16), -- [10] (glob 182, 0x12d8)
    .LD rS7 rSp (imm12 0), -- [11] (glob 183, 0x12dc)
    .LD rS8 rSp (imm12 8), -- [12] (glob 184, 0x12e0)
    .LD rS9 rSp (imm12 16), -- [13] (glob 185, 0x12e4)
    .ADDI rSp rSp (imm12 24), -- [14] (glob 186, 0x12e8)
    .ADDI rS5 rS5 (imm12 1), -- [15] (glob 187, 0x12ec)
    .ADDI rT1 rZero (imm12 9), -- [16] (glob 188, 0x12f0)
    .BNE rS5 rT1 (imm13 (-360)), -- [17] (glob 189, 0x12f4)
    .SLLI rT1 rS4 16#6, -- [18] (glob 190, 0x12f8)
    .ORI rT1 rT1 (imm12 8), -- [19] (glob 191, 0x12fc)
    .SD rGp rT1 (imm12 1024), -- [20] (glob 192, 0x1300)
    .SD rGp rS3 (imm12 1032), -- [21] (glob 193, 0x1304)
    .SD rGp rZero (imm12 1184), -- [22] (glob 194, 0x1308)
    .SD rGp rZero (imm12 1192), -- [23] (glob 195, 0x130c)
    .SD rGp rZero (imm12 1200), -- [24] (glob 196, 0x1310)
    .SD rGp rZero (imm12 1208), -- [25] (glob 197, 0x1314)
    .ADDI rT0 rZero (imm12 0), -- [26] (glob 198, 0x1318)
    .ADDI rA0 rGp (imm12 1024), -- [27] (glob 199, 0x131c)
    .ADDI rA1 rZero (imm12 192), -- [28] (glob 200, 0x1320)
    .ADDI rA2 rGp (imm12 64), -- [29] (glob 201, 0x1324)
    .ECALL, -- [30] (glob 202, 0x1328)
    .LD rT1 rGp (imm12 64), -- [31] (glob 203, 0x132c)
    .SD rGp rT1 (imm12 160), -- [32] (glob 204, 0x1330)
    .LD rT1 rGp (imm12 72), -- [33] (glob 205, 0x1334)
    .SD rGp rT1 (imm12 168), -- [34] (glob 206, 0x1338)
    .ADDI rS3 rZero (imm12 0) ] -- [35] (glob 207, 0x133c)

private theorem sup_signPhase4 : ∀ i ∈ signPhase4, Supported i := by
  intro i hi; simp only [signPhase4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase5 : List Instr :=
  [ .SRLI rS4 rS9 9#6, -- [0] (glob 208, 0x1340)
    .ANDI rS5 rS9 (imm12 511), -- [1] (glob 209, 0x1344)
    .JAL rRa (imm21 1256), -- [2] (glob 210, 0x1348)
    .BEQ rA0 rZero (imm13 360), -- [3] (glob 211, 0x134c)
    .ADDI rT1 rZero (imm12 2), -- [4] (glob 212, 0x1350)
    .BGEU rS3 rT1 (imm13 32), -- [5] (glob 213, 0x1354)
    .SLLI rT2 rS3 4#6, -- [6] (glob 214, 0x1358)
    .ADDI rT2 rT2 (imm12 32), -- [7] (glob 215, 0x135c)
    .SLL rT3 rA1 rT2, -- [8] (glob 216, 0x1360)
    .LD rT4 rGp (imm12 128), -- [9] (glob 217, 0x1364)
    .OR rT4 rT4 rT3, -- [10] (glob 218, 0x1368)
    .SD rGp rT4 (imm12 128), -- [11] (glob 219, 0x136c)
    .JAL rZero (imm21 28), -- [12] (glob 220, 0x1370)
    .ADDI rT2 rS3 (imm12 (-2)), -- [13] (glob 221, 0x1374)
    .SLLI rT2 rT2 4#6, -- [14] (glob 222, 0x1378)
    .SLL rT3 rA1 rT2, -- [15] (glob 223, 0x137c)
    .LD rT4 rGp (imm12 136), -- [16] (glob 224, 0x1380)
    .OR rT4 rT4 rT3, -- [17] (glob 225, 0x1384)
    .SD rGp rT4 (imm12 136), -- [18] (glob 226, 0x1388)
    .ADDI rS7 rS0 (imm12 0), -- [19] (glob 227, 0x138c)
    .ADDI rS8 rS1 (imm12 0), -- [20] (glob 228, 0x1390)
    .ADDI rSp rSp (imm12 (-24)), -- [21] (glob 229, 0x1394)
    .SD rSp rS5 (imm12 0), -- [22] (glob 230, 0x1398)
    .SD rSp rS9 (imm12 8), -- [23] (glob 231, 0x139c)
    .SD rSp rS11 (imm12 16), -- [24] (glob 232, 0x13a0)
    .ADDI rS5 rZero (imm12 0), -- [25] (glob 233, 0x13a4)
    .LUI rS10 16#20, -- [26] (glob 234, 0x13a8)
    .LD rT1 rSp (imm12 0), -- [27] (glob 235, 0x13ac)
    .ADDI rS6 rZero (imm12 0), -- [28] (glob 236, 0x13b0)
    .BNE rS5 rT1 (imm13 8), -- [29] (glob 237, 0x13b4)
    .LD rS6 rSp (imm12 16), -- [30] (glob 238, 0x13b8)
    .JAL rRa (imm21 464), -- [31] (glob 239, 0x13bc)
    .SD rS10 rS0 (imm12 0), -- [32] (glob 240, 0x13c0)
    .SD rS10 rS1 (imm12 8), -- [33] (glob 241, 0x13c4)
    .ADDI rS10 rS10 (imm12 16), -- [34] (glob 242, 0x13c8)
    .ADDI rS5 rS5 (imm12 1), -- [35] (glob 243, 0x13cc)
    .ADDI rT1 rZero (imm12 512), -- [36] (glob 244, 0x13d0)
    .BNE rS5 rT1 (imm13 (-40)), -- [37] (glob 245, 0x13d4)
    .LD rS5 rSp (imm12 0), -- [38] (glob 246, 0x13d8)
    .LD rS9 rSp (imm12 8), -- [39] (glob 247, 0x13dc)
    .LD rS11 rSp (imm12 16), -- [40] (glob 248, 0x13e0)
    .ADDI rSp rSp (imm12 24), -- [41] (glob 249, 0x13e4)
    .SLLI rA3 rS3 8#6, -- [42] (glob 250, 0x13e8)
    .ORI rA3 rA3 (imm12 11), -- [43] (glob 251, 0x13ec)
    .ADDI rA4 rS4 (imm12 0), -- [44] (glob 252, 0x13f0)
    .ADDI rA5 rZero (imm12 9), -- [45] (glob 253, 0x13f4)
    .ADDI rA6 rS5 (imm12 0), -- [46] (glob 254, 0x13f8)
    .ADDI rA7 rZero (imm12 16), -- [47] (glob 255, 0x13fc)
    .ADDI rS2 rS11 (imm12 336), -- [48] (glob 256, 0x1400)
    .JAL rRa (imm21 856), -- [49] (glob 257, 0x1404)
    .ADDI rS11 rS2 (imm12 0), -- [50] (glob 258, 0x1408)
    .SD rGp rS0 (imm12 160), -- [51] (glob 259, 0x140c)
    .SD rGp rS1 (imm12 168), -- [52] (glob 260, 0x1410)
    .ADDI rS9 rS4 (imm12 0), -- [53] (glob 261, 0x1414)
    .ADDI rS3 rS3 (imm12 1), -- [54] (glob 262, 0x1418)
    .ADDI rT1 rZero (imm12 4), -- [55] (glob 263, 0x141c)
    .BNE rS3 rT1 (imm13 (-224)) ] -- [56] (glob 264, 0x1420)

private theorem sup_signPhase5 : ∀ i ∈ signPhase5, Supported i := by
  intro i hi; simp only [signPhase5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

def signPhase6 : List Instr :=
  [ .ADDI rS3 rZero (imm12 4), -- [0] (glob 265, 0x1424)
    .ADDI rS4 rZero (imm12 0), -- [1] (glob 266, 0x1428)
    .ANDI rS5 rS9 (imm12 127), -- [2] (glob 267, 0x142c)
    .JAL rRa (imm21 1024), -- [3] (glob 268, 0x1430)
    .BEQ rA0 rZero (imm13 128), -- [4] (glob 269, 0x1434)
    .SLLI rT1 rA1 32#6, -- [5] (glob 270, 0x1438)
    .LD rT2 rGp (imm12 136), -- [6] (glob 271, 0x143c)
    .OR rT2 rT2 rT1, -- [7] (glob 272, 0x1440)
    .LD rT1 rGp (imm12 128), -- [8] (glob 273, 0x1444)
    .LUI rT3 1#20, -- [9] (glob 274, 0x1448)
    .ADDI rT3 rT3 (imm12 384), -- [10] (glob 275, 0x144c)
    .SD rT3 rT1 (imm12 0), -- [11] (glob 276, 0x1450)
    .SD rT3 rT2 (imm12 8), -- [12] (glob 277, 0x1454)
    .ADDI rS6 rS11 (imm12 0), -- [13] (glob 278, 0x1458)
    .ADDI rS7 rS0 (imm12 0), -- [14] (glob 279, 0x145c)
    .ADDI rS8 rS1 (imm12 0), -- [15] (glob 280, 0x1460)
    .JAL rRa (imm21 296), -- [16] (glob 281, 0x1464)
    .LUI rT1 4#20, -- [17] (glob 282, 0x1468)
    .LUI rT2 16#20, -- [18] (glob 283, 0x146c)
    .ADDI rT3 rZero (imm12 256), -- [19] (glob 284, 0x1470)
    .LD rT4 rT1 (imm12 0), -- [20] (glob 285, 0x1474)
    .SD rT2 rT4 (imm12 0), -- [21] (glob 286, 0x1478)
    .ADDI rT1 rT1 (imm12 8), -- [22] (glob 287, 0x147c)
    .ADDI rT2 rT2 (imm12 8), -- [23] (glob 288, 0x1480)
    .ADDI rT3 rT3 (imm12 (-1)), -- [24] (glob 289, 0x1484)
    .BNE rT3 rZero (imm13 (-20)), -- [25] (glob 290, 0x1488)
    .ADDI rA3 rZero (imm12 1035), -- [26] (glob 291, 0x148c)
    .ADDI rA4 rZero (imm12 0), -- [27] (glob 292, 0x1490)
    .ADDI rA5 rZero (imm12 7), -- [28] (glob 293, 0x1494)
    .ADDI rA6 rS5 (imm12 0), -- [29] (glob 294, 0x1498)
    .ADDI rA7 rZero (imm12 16), -- [30] (glob 295, 0x149c)
    .ADDI rS2 rS11 (imm12 336), -- [31] (glob 296, 0x14a0)
    .JAL rRa (imm21 696), -- [32] (glob 297, 0x14a4)
    .ADDI rT0 rZero (imm12 1), -- [33] (glob 298, 0x14a8)
    .ADDI rA0 rZero (imm12 0), -- [34] (glob 299, 0x14ac)
    .ECALL, -- [35] (glob 300, 0x14b0)
    .ADDI rT0 rZero (imm12 1), -- [36] (glob 301, 0x14b4)
    .ADDI rA0 rZero (imm12 1), -- [37] (glob 302, 0x14b8)
    .ECALL ] -- [38] (glob 303, 0x14bc)

private theorem sup_signPhase6 : ∀ i ∈ signPhase6, Supported i := by
  intro i hi; simp only [signPhase6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact supported_imm13 _ (by omega) | exact supported_imm21 _ (by omega)

private theorem len_signPhase1 : signPhase1.length = 52 := rfl
private theorem len_signPhase2 : signPhase2.length = 47 := rfl
private theorem len_signPhase3a : signPhase3a.length = 15 := rfl
private theorem len_signPhase3b : signPhase3b.length = 58 := rfl
private theorem len_signPhase4 : signPhase4.length = 36 := rfl
private theorem len_signPhase5 : signPhase5.length = 57 := rfl
private theorem len_signPhase6 : signPhase6.length = 39 := rfl

def signCode : List Instr :=
  signPhase1 ++ signPhase2 ++ signPhase3a ++ signPhase3b ++ signPhase4 ++ signPhase5 ++ signPhase6 ++
  subHash1 ++ subWotsChain ++ subWotsSum ++ subWotsLeafGen (-204) (-180) ++ subMerkleReduce ++
  subGrindWots (-880) (-768)

def signImage : Image := assemble signCode

theorem signCode_length : signCode.length = 563 := by
  simp only [signCode, List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a,
    len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6,
    len_subHash1, len_subWotsChain, len_subWotsSum, len_subWotsLeafGen, len_subMerkleReduce, len_subGrindWots]

theorem signImage_byteSize : signImage.byteSize = 2252 := by
  simp [Image.byteSize, signImage, assemble, signCode_length]

theorem signCode_supported : ∀ i ∈ signCode, Supported i :=
  sup_append (sup_append (sup_append (sup_append (sup_append (sup_append (sup_append (sup_append
    (sup_append (sup_append (sup_append (sup_append
      sup_signPhase1 sup_signPhase2) sup_signPhase3a) sup_signPhase3b) sup_signPhase4)
      sup_signPhase5) sup_signPhase6) sup_subHash1) sup_subWotsChain) sup_subWotsSum)
    (sup_subWotsLeafGen (-204) (-180) (by omega) (by omega))) sup_subMerkleReduce)
    (sup_subGrindWots (-880) (-768) (by omega) (by omega))

theorem codeAt_sign : CodeAt signImage 0x1000 signCode :=
  codeAt_assemble signCode signCode_supported

private theorem codeAt_sign_prefix6 :
    CodeAt signImage 0x1000 (signPhase1 ++ signPhase2 ++ signPhase3a ++ signPhase3b ++ signPhase4 ++ signPhase5 ++ signPhase6) :=
  codeAt_sign.append_left.append_left.append_left.append_left.append_left.append_left

theorem codeAt_sign_p1 : CodeAt signImage 0x1000 signPhase1 :=
  codeAt_sign_prefix6.append_left.append_left.append_left.append_left.append_left.append_left

theorem codeAt_sign_p2 : CodeAt signImage 0x10d0 signPhase2 := by
  have h := codeAt_sign_prefix6.append_left.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1] using h

theorem codeAt_sign_p3a : CodeAt signImage 0x118c signPhase3a := by
  have h := codeAt_sign_prefix6.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2] using h

theorem codeAt_sign_p3b : CodeAt signImage 0x11c8 signPhase3b := by
  have h := codeAt_sign_prefix6.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a] using h

theorem codeAt_sign_p4 : CodeAt signImage 0x12b0 signPhase4 := by
  have h := codeAt_sign_prefix6.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b] using h

theorem codeAt_sign_p5 : CodeAt signImage 0x1340 signPhase5 := by
  have h := codeAt_sign_prefix6.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4] using h

theorem codeAt_sign_p6 : CodeAt signImage 0x1424 signPhase6 := by
  have h := codeAt_sign_prefix6.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5] using h

theorem codeAt_sign_hash1 : CodeAt signImage 0x14c0 subHash1 := by
  have h := codeAt_sign.append_left.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6] using h

theorem codeAt_sign_wotsChain : CodeAt signImage 0x14d8 subWotsChain := by
  have h := codeAt_sign.append_left.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6, len_subHash1] using h

theorem codeAt_sign_wotsSum : CodeAt signImage 0x1530 subWotsSum := by
  have h := codeAt_sign.append_left.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6, len_subHash1, len_subWotsChain] using h

theorem codeAt_sign_wotsLeafGen : CodeAt signImage 0x158c (subWotsLeafGen (-204) (-180)) := by
  have h := codeAt_sign.append_left.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6, len_subHash1, len_subWotsChain, len_subWotsSum] using h

theorem codeAt_sign_merkleReduce : CodeAt signImage 0x175c subMerkleReduce := by
  have h := codeAt_sign.append_left.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6, len_subHash1, len_subWotsChain, len_subWotsSum, len_subWotsLeafGen] using h

theorem codeAt_sign_grindWots : CodeAt signImage 0x1830 (subGrindWots (-880) (-768)) := by
  have h := codeAt_sign.append_right
  simpa only [List.length_append, len_signPhase1, len_signPhase2, len_signPhase3a, len_signPhase3b, len_signPhase4, len_signPhase5, len_signPhase6, len_subHash1, len_subWotsChain, len_subWotsSum, len_subWotsLeafGen, len_subMerkleReduce] using h

/-! ### 4. Candidate `Submission`, `algorithm_bytes`, and `admission` -/

def candidateSizes : Sizes := { signature := SIG_BYTES }

def candidateLayout : Layout :=
  { secretKey := 0, message := 32, publicKey := 64, signature := 80 }

def submission : ShrincsGolf.Submission where
  sizes := candidateSizes
  layout := candidateLayout
  image
    | .keygen => keygenImage
    | .sign   => signImage
    | .verify => verifyImage

theorem signature_bytes : submission.sizes.signature = 4414 := rfl

theorem layout_offsets : submission.layout =
    { message := 32, secretKey := 0, publicKey := 64, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 4448 := by
  have h1 : (submission.image .keygen).byteSize = 888 := keygenImage_byteSize
  have h2 : (submission.image .sign).byteSize = 2252 := signImage_byteSize
  have h3 : (submission.image .verify).byteSize = 1308 := verifyImage_byteSize
  omega

theorem dataBase_keygen : Riscv.dataBase keygenImage = MEMORY_BYTES := by
  simp [Riscv.dataBase, keygenImage, assemble, MEMORY_BYTES]
theorem dataBase_sign   : Riscv.dataBase signImage   = MEMORY_BYTES := by
  simp [Riscv.dataBase, signImage, assemble, MEMORY_BYTES]
theorem dataBase_verify : Riscv.dataBase verifyImage = MEMORY_BYTES := by
  simp [Riscv.dataBase, verifyImage, assemble, MEMORY_BYTES]

private theorem layoutValid_of_dataBase (img : Image) (hdb : Riscv.dataBase img = MEMORY_BYTES) :
    LayoutValid candidateLayout candidateSizes img := by
  unfold LayoutValid
  rw [hdb]
  unfold candidateLayout candidateSizes SIG_BYTES MEMORY_BYTES layoutBuffers DisjointBuffers
  decide

theorem admission : submission.Admission := by
  refine ⟨?_, ?_⟩
  · unfold submission Sizes.Valid candidateSizes SIG_BYTES MAX_SIGNATURE_BYTES; decide
  · intro p
    cases p
    · exact ⟨by rw [show (submission.image .keygen).byteSize = 888 from keygenImage_byteSize]; unfold MAX_PROGRAM_BYTES; decide,
        layoutValid_of_dataBase keygenImage dataBase_keygen⟩
    · exact ⟨by rw [show (submission.image .sign).byteSize = 2252 from signImage_byteSize]; unfold MAX_PROGRAM_BYTES; decide,
        layoutValid_of_dataBase signImage dataBase_sign⟩
    · exact ⟨by rw [show (submission.image .verify).byteSize = 1308 from verifyImage_byteSize]; unfold MAX_PROGRAM_BYTES; decide,
        layoutValid_of_dataBase verifyImage dataBase_verify⟩

end ShrincsGolfCandidate.RiscvPrograms
