import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# [yR] Start-up decoder of the sign image (`rodec`), with repeat prefixes

The sign image carries `slebBytes` (1536 bytes, at `SG_BASE = 0xfffa00`) in place of `sroBytes` (5904 bytes, the
search tables `msBytes` and the verifier data `roBytes`, at `RO_MS = 0xffe8f0`). Its first 1384 bytes are the
dwords 0 to 719 of `sroBytes` as a stream of codes, then 8 zero bytes, then the last 18 dwords as they are, at their
place. A code is big-endian 7-bit groups, the last byte with bit 7 set; with `G` the sign-extended value and `D = G + 20`:
`D <u` the last byte is the literal dword `D`; otherwise `t6 = 8 D + 736` is negative for a repeat prefix (the next code
gives `-t6 / 8` dwords), zero for "the previous dword plus `3 <<< 56`", or `8 (p - 1)` for a copy of the dword `p`
places back. The format is the one described in the public note of entry ab5ce882; encoder, decoder words and this
proof are our own.

`sg_start` calls `ht_tree` at word 9 with `a6 = 0xfff070`; that call goes to `rodec`, placed in the first 26 words of
the unused `sg_pad`. It decodes IN PLACE to `RO_MS` (every code is read before a dword is written over it), ends when
the write pointer reaches `RO_MS + 5760 = SG_BASE + 1392`, sets `sp = a6 - 1920 = RO_MS` and tail-jumps to `ht_tree`.
Only `t0 .. t6`, `a7`, `sp` and `ra` change.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 20000

/-! ### Stream data facts -/

/-- First table word of item `k` (`itW 461 = 720`). -/
def itWs : List Nat := [
  0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
  43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 80, 81, 88, 89, 90, 91, 94, 95, 96, 97, 98,
  99, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
  145, 146, 147, 148, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
  193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 228, 229, 230, 231, 232, 240, 241,
  242, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
  287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 311, 312, 320, 321, 322, 324, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338,
  339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 368, 384, 400, 401, 414, 415, 422, 423, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
  440, 441, 444, 445, 447, 448, 464, 480, 481, 494, 495, 502, 503, 510, 511, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 532, 533, 535, 536, 544, 560, 561, 562, 563, 564, 565, 566, 567,
  568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 594, 595, 597, 598, 599, 600, 601, 602, 603, 604, 606, 607, 609, 610, 611, 615,
  616, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 636, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 663, 664, 665, 666, 668, 669, 670, 672, 673, 674, 676, 677,
  680, 681, 682, 684, 685, 686, 688, 689, 690, 696, 697, 698, 700, 701, 708, 709, 710, 711, 713, 714, 715, 720]

/-- Stream offset of item `k` (`itO 461 = 1384`). -/
def itOs : List Nat := [
  0, 2, 3, 4, 5, 7, 10, 13, 15, 17, 21, 22, 27, 28, 32, 35, 37, 39, 43, 44, 49, 53, 57, 60, 62, 63, 64, 65, 70, 74, 78, 80, 82, 83, 87, 88, 93, 97, 101, 103,
  105, 106, 107, 108, 113, 117, 121, 123, 125, 127, 131, 132, 137, 141, 145, 147, 149, 150, 154, 155, 159, 163, 167, 169, 171, 175, 176, 186, 190, 192, 194, 196, 199, 202, 204, 206, 211, 212, 216, 219,
  221, 223, 228, 229, 233, 236, 238, 240, 245, 246, 250, 252, 254, 256, 261, 262, 266, 268, 270, 271, 275, 276, 281, 282, 286, 288, 290, 291, 295, 296, 301, 302, 306, 308, 310, 311, 312, 313, 318, 319,
  323, 325, 327, 328, 329, 330, 334, 335, 339, 341, 345, 346, 356, 360, 362, 364, 367, 370, 372, 373, 377, 378, 383, 384, 387, 390, 392, 393, 397, 398, 403, 407, 411, 414, 416, 417, 418, 419, 424, 428,
  432, 434, 436, 437, 441, 442, 447, 451, 455, 457, 459, 460, 461, 462, 467, 471, 475, 477, 479, 480, 484, 485, 490, 494, 498, 500, 502, 503, 504, 505, 509, 513, 517, 519, 523, 524, 534, 538, 540, 542,
  543, 545, 548, 551, 553, 556, 566, 568, 573, 574, 577, 580, 582, 584, 588, 589, 594, 598, 602, 605, 607, 608, 612, 613, 618, 622, 626, 628, 630, 632, 636, 637, 642, 646, 650, 652, 654, 655, 659, 660,
  665, 669, 673, 675, 677, 678, 682, 683, 688, 692, 696, 698, 700, 701, 702, 703, 707, 711, 715, 717, 719, 723, 724, 734, 738, 740, 741, 743, 745, 747, 750, 753, 755, 756, 760, 761, 766, 767, 770, 773,
  775, 777, 781, 782, 786, 790, 793, 796, 798, 800, 804, 805, 815, 819, 823, 825, 826, 827, 831, 832, 834, 838, 840, 842, 844, 846, 848, 853, 855, 860, 862, 866, 867, 871, 873, 875, 876, 880, 881, 891,
  892, 896, 898, 902, 904, 908, 910, 912, 914, 916, 921, 923, 928, 930, 935, 937, 941, 942, 946, 948, 950, 951, 952, 953, 963, 964, 968, 970, 974, 976, 980, 982, 984, 985, 987, 988, 990, 992, 994, 997,
  1000, 1005, 1014, 1021, 1031, 1034, 1035, 1037, 1038, 1039, 1040, 1041, 1043, 1045, 1047, 1050, 1053, 1058, 1068, 1075, 1085, 1088, 1090, 1092, 1094, 1095, 1097, 1099, 1102, 1105, 1110, 1120, 1127, 1137, 1139, 1141, 1143, 1145, 1147, 1149,
  1152, 1154, 1156, 1158, 1159, 1168, 1177, 1182, 1187, 1191, 1199, 1202, 1203, 1205, 1207, 1208, 1210, 1212, 1214, 1216, 1218, 1219, 1220, 1222, 1224, 1233, 1242, 1251, 1253, 1262, 1271, 1273, 1275, 1284, 1286, 1288, 1297, 1298, 1300, 1301,
  1303, 1312, 1314, 1316, 1325, 1327, 1329, 1334, 1335, 1337, 1346, 1348, 1350, 1357, 1359, 1360, 1369, 1375, 1377, 1378, 1382, 1384]

/-- How many words back word `d` is copied from; `0` for a literal, `1` for "the previous word plus `3 <<< 56`". -/
def cpDists : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 24, 0, 24, 0, 0,
  0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 80, 80, 80, 80, 80, 80, 80, 0, 0, 0, 80, 80, 80, 0, 3, 0, 0, 0, 80, 80, 80, 0, 75, 0, 0, 0, 80, 80, 80, 0, 80, 0, 0, 0, 80, 80, 80, 0, 75,
  0, 0, 0, 72, 0, 72, 0, 80, 0, 0, 0, 72, 0, 72, 0, 83, 0, 0, 0, 8, 5, 8, 0, 88, 0, 0, 0, 8, 5, 8, 0, 88, 0, 88, 88, 88, 0, 88, 0, 0,
  0, 80, 80, 80, 80, 80, 80, 80, 0, 0, 0, 48, 0, 48, 0, 3, 0, 0, 0, 72, 0, 20, 0, 0, 0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 80, 0, 80, 0, 0,
  0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 8, 5, 8, 0, 0, 0, 72, 72, 72, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 16, 13, 10, 0, 0, 0, 0, 65, 65, 0, 80, 0, 0, 80, 80, 80, 80, 80, 80, 80, 80,
  0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 64, 0, 64, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 28, 0, 48, 0, 0,
  48, 48, 48, 48, 48, 48, 48, 48, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  0, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 0, 0, 0, 0, 0, 0, 0, 80,
  0, 88, 88, 88, 0, 88, 88, 0, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  0, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80,
  0, 0, 0, 8, 5, 8, 0, 80, 0, 88, 88, 88, 0, 88, 88, 0, 64, 64, 64, 64, 64, 64, 64, 64, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  67, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 13, 0, 48, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 0, 32, 32, 0, 0, 0,
  0, 0, 0, 0, 32, 32, 0, 16, 16, 0, 0, 32, 32, 32, 32, 0, 32, 32, 32, 32, 32, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2, 11, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 27, 4, 4, 3, 0, 0, 0,
  0, 0, 4, 4, 0, 0, 4, 4, 0, 2, 16, 16, 16, 16, 16, 16, 0, 0, 4, 4, 0, 12, 12, 12, 12, 12, 12, 12, 40, 0, 0, 40, 40, 41, 0, 12, 12, 12, 12, 12]

def itW (k : Nat) : Nat := itWs.getD k 0
def itO (k : Nat) : Nat := itOs.getD k 0
def cpDist (d : Nat) : Nat := cpDists.getD d 0

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (slebBytes.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := if d < 560 then msWords.getD d 0 else S2769.Machine.roWords.getD (d - 560) 0

/-- Dwords of item `k`. -/
def rl (k : Nat) : Nat := itW (k + 1) - itW k
/-- First byte of the code of item `k` (after its repeat prefix, if any). -/
def cs (k : Nat) : Nat := if rl k = 1 then itO k else itO k + 1
/-- `t2` after the code of item `k`, and its last byte. -/
def cAcc (k : Nat) : Word := accFrom 0#64 (cs k) (itO (k + 1) - cs k)
def lastB (k : Nat) : Word := sbyte (itO (k + 1) - 1)
/-- `t2` after the repeat prefix of item `k`. -/
def pAcc (k : Nat) : Word := accFrom 0#64 (itO k) 1

/-- `t6` from `t0 = x + 20` (`slli t0, t0, 3; addi t6, t0, 736`), as the symbolic run gives it. -/
def t6Of (x : Word) : Word := ((x + 20#64) <<< ((3#64).toNat % 64)) + 736#64

/-- Dword `d` of item `k`: the literal, or the copy. -/
abbrev WordOk (k d : Nat) : Prop :=
  if cpDist d = 0 then
    BitVec.ult (cAcc k + 20#64) (lastB k) = true ∧ cAcc k + 20#64 = decWord d
  else
    BitVec.ult (cAcc k + 20#64) (lastB k) = false ∧ BitVec.slt (t6Of (cAcc k)) 0#64 = false ∧ 1 ≤ cpDist d ∧
      cpDist d ≤ d ∧ t6Of (cAcc k) = BitVec.ofNat 64 (8 * (cpDist d - 1)) ∧
      (if cpDist d = 1 then decWord (d - 1) + 0x0300000000000000#64 = decWord d else decWord (d - cpDist d) = decWord d)

/-- Item `k`: its bytes, its repeat prefix, the in-place condition, and its dwords. -/
abbrev ItemOk (k : Nat) : Prop :=
  itW k < itW (k + 1) ∧ (if k + 1 < 461 then itW (k + 1) < 720 else itW (k + 1) = 720) ∧
  cs k < itO (k + 1) ∧ itO (k + 1) ≤ 1384 ∧
  (∀ j ∈ List.range' (cs k) (itO (k + 1) - cs k - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (lastB k) 0#64 = true ∧
  (rl k ≠ 1 → BitVec.slt (sbyte (itO k)) 0#64 = true ∧ BitVec.ult (pAcc k + 20#64) (sbyte (itO k)) = false ∧
    BitVec.slt (t6Of (pAcc k)) 0#64 = true ∧ -t6Of (pAcc k) = BitVec.ofNat 64 (8 * rl k)) ∧
  0xffe8f0 + 8 * itW k ≤ 0xfffa00 + itO k ∧
  (∀ d ∈ List.range' (itW k) (rl k), WordOk k d)

/-- Items `a .. a + n - 1` as one Boolean, so that the kernel checks the table in small pieces. -/
def itemsOk (a n : Nat) : Bool := (List.range n).all fun i => decide (ItemOk (a + i))

private theorem itemsOk_step {a n b : Nat} (hb : b = a + n) (h0 : ∀ k < a, ItemOk k) (h : itemsOk a n = true) :
    ∀ k < b, ItemOk k := by
  intro k hk
  by_cases hka : k < a
  · exact h0 k hka
  · have h1 := List.all_eq_true.mp h (k - a) (List.mem_range.mpr (by omega))
    have e : a + (k - a) = k := by omega
    rw [e] at h1
    exact of_decide_eq_true h1

private theorem itemsOk_c0 : itemsOk 0 8 = true := by decide +kernel
private theorem itemOk_u0 : ∀ k < 8, ItemOk k := itemsOk_step (a := 0) (n := 8) rfl (fun k hk => absurd hk (Nat.not_lt_zero k)) itemsOk_c0
private theorem itemsOk_c1 : itemsOk 8 8 = true := by decide +kernel
private theorem itemOk_u1 : ∀ k < 16, ItemOk k := itemsOk_step (a := 8) (n := 8) rfl itemOk_u0 itemsOk_c1
private theorem itemsOk_c2 : itemsOk 16 8 = true := by decide +kernel
private theorem itemOk_u2 : ∀ k < 24, ItemOk k := itemsOk_step (a := 16) (n := 8) rfl itemOk_u1 itemsOk_c2
private theorem itemsOk_c3 : itemsOk 24 8 = true := by decide +kernel
private theorem itemOk_u3 : ∀ k < 32, ItemOk k := itemsOk_step (a := 24) (n := 8) rfl itemOk_u2 itemsOk_c3
private theorem itemsOk_c4 : itemsOk 32 8 = true := by decide +kernel
private theorem itemOk_u4 : ∀ k < 40, ItemOk k := itemsOk_step (a := 32) (n := 8) rfl itemOk_u3 itemsOk_c4
private theorem itemsOk_c5 : itemsOk 40 8 = true := by decide +kernel
private theorem itemOk_u5 : ∀ k < 48, ItemOk k := itemsOk_step (a := 40) (n := 8) rfl itemOk_u4 itemsOk_c5
private theorem itemsOk_c6 : itemsOk 48 8 = true := by decide +kernel
private theorem itemOk_u6 : ∀ k < 56, ItemOk k := itemsOk_step (a := 48) (n := 8) rfl itemOk_u5 itemsOk_c6
private theorem itemsOk_c7 : itemsOk 56 8 = true := by decide +kernel
private theorem itemOk_u7 : ∀ k < 64, ItemOk k := itemsOk_step (a := 56) (n := 8) rfl itemOk_u6 itemsOk_c7
private theorem itemsOk_c8 : itemsOk 64 8 = true := by decide +kernel
private theorem itemOk_u8 : ∀ k < 72, ItemOk k := itemsOk_step (a := 64) (n := 8) rfl itemOk_u7 itemsOk_c8
private theorem itemsOk_c9 : itemsOk 72 8 = true := by decide +kernel
private theorem itemOk_u9 : ∀ k < 80, ItemOk k := itemsOk_step (a := 72) (n := 8) rfl itemOk_u8 itemsOk_c9
private theorem itemsOk_c10 : itemsOk 80 8 = true := by decide +kernel
private theorem itemOk_u10 : ∀ k < 88, ItemOk k := itemsOk_step (a := 80) (n := 8) rfl itemOk_u9 itemsOk_c10
private theorem itemsOk_c11 : itemsOk 88 8 = true := by decide +kernel
private theorem itemOk_u11 : ∀ k < 96, ItemOk k := itemsOk_step (a := 88) (n := 8) rfl itemOk_u10 itemsOk_c11
private theorem itemsOk_c12 : itemsOk 96 8 = true := by decide +kernel
private theorem itemOk_u12 : ∀ k < 104, ItemOk k := itemsOk_step (a := 96) (n := 8) rfl itemOk_u11 itemsOk_c12
private theorem itemsOk_c13 : itemsOk 104 8 = true := by decide +kernel
private theorem itemOk_u13 : ∀ k < 112, ItemOk k := itemsOk_step (a := 104) (n := 8) rfl itemOk_u12 itemsOk_c13
private theorem itemsOk_c14 : itemsOk 112 8 = true := by decide +kernel
private theorem itemOk_u14 : ∀ k < 120, ItemOk k := itemsOk_step (a := 112) (n := 8) rfl itemOk_u13 itemsOk_c14
private theorem itemsOk_c15 : itemsOk 120 8 = true := by decide +kernel
private theorem itemOk_u15 : ∀ k < 128, ItemOk k := itemsOk_step (a := 120) (n := 8) rfl itemOk_u14 itemsOk_c15
private theorem itemsOk_c16 : itemsOk 128 8 = true := by decide +kernel
private theorem itemOk_u16 : ∀ k < 136, ItemOk k := itemsOk_step (a := 128) (n := 8) rfl itemOk_u15 itemsOk_c16
private theorem itemsOk_c17 : itemsOk 136 8 = true := by decide +kernel
private theorem itemOk_u17 : ∀ k < 144, ItemOk k := itemsOk_step (a := 136) (n := 8) rfl itemOk_u16 itemsOk_c17
private theorem itemsOk_c18 : itemsOk 144 8 = true := by decide +kernel
private theorem itemOk_u18 : ∀ k < 152, ItemOk k := itemsOk_step (a := 144) (n := 8) rfl itemOk_u17 itemsOk_c18
private theorem itemsOk_c19 : itemsOk 152 8 = true := by decide +kernel
private theorem itemOk_u19 : ∀ k < 160, ItemOk k := itemsOk_step (a := 152) (n := 8) rfl itemOk_u18 itemsOk_c19
private theorem itemsOk_c20 : itemsOk 160 8 = true := by decide +kernel
private theorem itemOk_u20 : ∀ k < 168, ItemOk k := itemsOk_step (a := 160) (n := 8) rfl itemOk_u19 itemsOk_c20
private theorem itemsOk_c21 : itemsOk 168 8 = true := by decide +kernel
private theorem itemOk_u21 : ∀ k < 176, ItemOk k := itemsOk_step (a := 168) (n := 8) rfl itemOk_u20 itemsOk_c21
private theorem itemsOk_c22 : itemsOk 176 8 = true := by decide +kernel
private theorem itemOk_u22 : ∀ k < 184, ItemOk k := itemsOk_step (a := 176) (n := 8) rfl itemOk_u21 itemsOk_c22
private theorem itemsOk_c23 : itemsOk 184 8 = true := by decide +kernel
private theorem itemOk_u23 : ∀ k < 192, ItemOk k := itemsOk_step (a := 184) (n := 8) rfl itemOk_u22 itemsOk_c23
private theorem itemsOk_c24 : itemsOk 192 8 = true := by decide +kernel
private theorem itemOk_u24 : ∀ k < 200, ItemOk k := itemsOk_step (a := 192) (n := 8) rfl itemOk_u23 itemsOk_c24
private theorem itemsOk_c25 : itemsOk 200 8 = true := by decide +kernel
private theorem itemOk_u25 : ∀ k < 208, ItemOk k := itemsOk_step (a := 200) (n := 8) rfl itemOk_u24 itemsOk_c25
private theorem itemsOk_c26 : itemsOk 208 8 = true := by decide +kernel
private theorem itemOk_u26 : ∀ k < 216, ItemOk k := itemsOk_step (a := 208) (n := 8) rfl itemOk_u25 itemsOk_c26
private theorem itemsOk_c27 : itemsOk 216 8 = true := by decide +kernel
private theorem itemOk_u27 : ∀ k < 224, ItemOk k := itemsOk_step (a := 216) (n := 8) rfl itemOk_u26 itemsOk_c27
private theorem itemsOk_c28 : itemsOk 224 8 = true := by decide +kernel
private theorem itemOk_u28 : ∀ k < 232, ItemOk k := itemsOk_step (a := 224) (n := 8) rfl itemOk_u27 itemsOk_c28
private theorem itemsOk_c29 : itemsOk 232 8 = true := by decide +kernel
private theorem itemOk_u29 : ∀ k < 240, ItemOk k := itemsOk_step (a := 232) (n := 8) rfl itemOk_u28 itemsOk_c29
private theorem itemsOk_c30 : itemsOk 240 8 = true := by decide +kernel
private theorem itemOk_u30 : ∀ k < 248, ItemOk k := itemsOk_step (a := 240) (n := 8) rfl itemOk_u29 itemsOk_c30
private theorem itemsOk_c31 : itemsOk 248 8 = true := by decide +kernel
private theorem itemOk_u31 : ∀ k < 256, ItemOk k := itemsOk_step (a := 248) (n := 8) rfl itemOk_u30 itemsOk_c31
private theorem itemsOk_c32 : itemsOk 256 8 = true := by decide +kernel
private theorem itemOk_u32 : ∀ k < 264, ItemOk k := itemsOk_step (a := 256) (n := 8) rfl itemOk_u31 itemsOk_c32
private theorem itemsOk_c33 : itemsOk 264 8 = true := by decide +kernel
private theorem itemOk_u33 : ∀ k < 272, ItemOk k := itemsOk_step (a := 264) (n := 8) rfl itemOk_u32 itemsOk_c33
private theorem itemsOk_c34 : itemsOk 272 8 = true := by decide +kernel
private theorem itemOk_u34 : ∀ k < 280, ItemOk k := itemsOk_step (a := 272) (n := 8) rfl itemOk_u33 itemsOk_c34
private theorem itemsOk_c35 : itemsOk 280 8 = true := by decide +kernel
private theorem itemOk_u35 : ∀ k < 288, ItemOk k := itemsOk_step (a := 280) (n := 8) rfl itemOk_u34 itemsOk_c35
private theorem itemsOk_c36 : itemsOk 288 8 = true := by decide +kernel
private theorem itemOk_u36 : ∀ k < 296, ItemOk k := itemsOk_step (a := 288) (n := 8) rfl itemOk_u35 itemsOk_c36
private theorem itemsOk_c37 : itemsOk 296 8 = true := by decide +kernel
private theorem itemOk_u37 : ∀ k < 304, ItemOk k := itemsOk_step (a := 296) (n := 8) rfl itemOk_u36 itemsOk_c37
private theorem itemsOk_c38 : itemsOk 304 8 = true := by decide +kernel
private theorem itemOk_u38 : ∀ k < 312, ItemOk k := itemsOk_step (a := 304) (n := 8) rfl itemOk_u37 itemsOk_c38
private theorem itemsOk_c39 : itemsOk 312 8 = true := by decide +kernel
private theorem itemOk_u39 : ∀ k < 320, ItemOk k := itemsOk_step (a := 312) (n := 8) rfl itemOk_u38 itemsOk_c39
private theorem itemsOk_c40 : itemsOk 320 8 = true := by decide +kernel
private theorem itemOk_u40 : ∀ k < 328, ItemOk k := itemsOk_step (a := 320) (n := 8) rfl itemOk_u39 itemsOk_c40
private theorem itemsOk_c41 : itemsOk 328 8 = true := by decide +kernel
private theorem itemOk_u41 : ∀ k < 336, ItemOk k := itemsOk_step (a := 328) (n := 8) rfl itemOk_u40 itemsOk_c41
private theorem itemsOk_c42 : itemsOk 336 8 = true := by decide +kernel
private theorem itemOk_u42 : ∀ k < 344, ItemOk k := itemsOk_step (a := 336) (n := 8) rfl itemOk_u41 itemsOk_c42
private theorem itemsOk_c43 : itemsOk 344 8 = true := by decide +kernel
private theorem itemOk_u43 : ∀ k < 352, ItemOk k := itemsOk_step (a := 344) (n := 8) rfl itemOk_u42 itemsOk_c43
private theorem itemsOk_c44 : itemsOk 352 8 = true := by decide +kernel
private theorem itemOk_u44 : ∀ k < 360, ItemOk k := itemsOk_step (a := 352) (n := 8) rfl itemOk_u43 itemsOk_c44
private theorem itemsOk_c45 : itemsOk 360 8 = true := by decide +kernel
private theorem itemOk_u45 : ∀ k < 368, ItemOk k := itemsOk_step (a := 360) (n := 8) rfl itemOk_u44 itemsOk_c45
private theorem itemsOk_c46 : itemsOk 368 8 = true := by decide +kernel
private theorem itemOk_u46 : ∀ k < 376, ItemOk k := itemsOk_step (a := 368) (n := 8) rfl itemOk_u45 itemsOk_c46
private theorem itemsOk_c47 : itemsOk 376 8 = true := by decide +kernel
private theorem itemOk_u47 : ∀ k < 384, ItemOk k := itemsOk_step (a := 376) (n := 8) rfl itemOk_u46 itemsOk_c47
private theorem itemsOk_c48 : itemsOk 384 8 = true := by decide +kernel
private theorem itemOk_u48 : ∀ k < 392, ItemOk k := itemsOk_step (a := 384) (n := 8) rfl itemOk_u47 itemsOk_c48
private theorem itemsOk_c49 : itemsOk 392 8 = true := by decide +kernel
private theorem itemOk_u49 : ∀ k < 400, ItemOk k := itemsOk_step (a := 392) (n := 8) rfl itemOk_u48 itemsOk_c49
private theorem itemsOk_c50 : itemsOk 400 8 = true := by decide +kernel
private theorem itemOk_u50 : ∀ k < 408, ItemOk k := itemsOk_step (a := 400) (n := 8) rfl itemOk_u49 itemsOk_c50
private theorem itemsOk_c51 : itemsOk 408 8 = true := by decide +kernel
private theorem itemOk_u51 : ∀ k < 416, ItemOk k := itemsOk_step (a := 408) (n := 8) rfl itemOk_u50 itemsOk_c51
private theorem itemsOk_c52 : itemsOk 416 8 = true := by decide +kernel
private theorem itemOk_u52 : ∀ k < 424, ItemOk k := itemsOk_step (a := 416) (n := 8) rfl itemOk_u51 itemsOk_c52
private theorem itemsOk_c53 : itemsOk 424 8 = true := by decide +kernel
private theorem itemOk_u53 : ∀ k < 432, ItemOk k := itemsOk_step (a := 424) (n := 8) rfl itemOk_u52 itemsOk_c53
private theorem itemsOk_c54 : itemsOk 432 8 = true := by decide +kernel
private theorem itemOk_u54 : ∀ k < 440, ItemOk k := itemsOk_step (a := 432) (n := 8) rfl itemOk_u53 itemsOk_c54
private theorem itemsOk_c55 : itemsOk 440 8 = true := by decide +kernel
private theorem itemOk_u55 : ∀ k < 448, ItemOk k := itemsOk_step (a := 440) (n := 8) rfl itemOk_u54 itemsOk_c55
private theorem itemsOk_c56 : itemsOk 448 8 = true := by decide +kernel
private theorem itemOk_u56 : ∀ k < 456, ItemOk k := itemsOk_step (a := 448) (n := 8) rfl itemOk_u55 itemsOk_c56
private theorem itemsOk_c57 : itemsOk 456 5 = true := by decide +kernel
private theorem itemOk_u57 : ∀ k < 461, ItemOk k := itemsOk_step (a := 456) (n := 5) rfl itemOk_u56 itemsOk_c57

theorem itemOk_all : ∀ k < 461, ItemOk k := itemOk_u57

theorem itW_0 : itW 0 = 0 := by decide
theorem itO_0 : itO 0 = 0 := by decide

/-- Extra steps of a copy (`slli, addi, blt, sub, ld, bne`, and `add` for "previous + `3 <<< 56`"). -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 7 else 6

/-- Steps for dword `d` from `eval` to the `bltu t1, a7` (included), and for dwords `d .. d + n - 1`. -/
def wSteps (d : Nat) : Nat := 5 + cpSteps d

def wStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wSteps d + wStepsFrom (d + 1) n

/-- Steps for the code of item `k` from `head`, and with its repeat prefix. -/
def codeSteps (k : Nat) : Nat := 1 + 5 * (itO (k + 1) - cs k) + wStepsFrom (itW k) (rl k) + 1
def itSteps (k : Nat) : Nat := (if rl k = 1 then 0 else 12) + codeSteps k

def itStepsFrom (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => itSteps k + itStepsFrom (k + 1) n

theorem itStepsFrom_add (k m n : Nat) : itStepsFrom k (m + n) = itStepsFrom k m + itStepsFrom (k + m) n := by
  induction m generalizing k with
  | zero => simp [itStepsFrom]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    have e2 : k + 1 + m = k + (m + 1) := by omega
    rw [e]
    simp only [itStepsFrom]
    rw [ih (k + 1), e2]
    omega

private theorem itSteps_join {a m b x y z : Nat} (hb : b = a + m) (hz : z = x + y) (h1 : itStepsFrom 0 a = x)
    (h2 : itStepsFrom a m = y) : itStepsFrom 0 b = z := by
  rw [hb, hz, itStepsFrom_add, h1, Nat.zero_add, h2]

private theorem itSteps_c0 : itStepsFrom 0 32 = 686 := by decide +kernel
private theorem itSteps_u0 : itStepsFrom 0 32 = 686 := itSteps_c0
private theorem itSteps_c1 : itStepsFrom 32 32 = 723 := by decide +kernel
private theorem itSteps_u1 : itStepsFrom 0 64 = 1409 := itSteps_join (a := 32) (m := 32) (x := 686) (y := 723) rfl rfl itSteps_u0 itSteps_c1
private theorem itSteps_c2 : itStepsFrom 64 32 = 984 := by decide +kernel
private theorem itSteps_u2 : itStepsFrom 0 96 = 2393 := itSteps_join (a := 64) (m := 32) (x := 1409) (y := 984) rfl rfl itSteps_u1 itSteps_c2
private theorem itSteps_c3 : itStepsFrom 96 32 = 673 := by decide +kernel
private theorem itSteps_u3 : itStepsFrom 0 128 = 3066 := itSteps_join (a := 96) (m := 32) (x := 2393) (y := 673) rfl rfl itSteps_u2 itSteps_c3
private theorem itSteps_c4 : itStepsFrom 128 32 = 857 := by decide +kernel
private theorem itSteps_u4 : itStepsFrom 0 160 = 3923 := itSteps_join (a := 128) (m := 32) (x := 3066) (y := 857) rfl rfl itSteps_u3 itSteps_c4
private theorem itSteps_c5 : itStepsFrom 160 32 = 709 := by decide +kernel
private theorem itSteps_u5 : itStepsFrom 0 192 = 4632 := itSteps_join (a := 160) (m := 32) (x := 3923) (y := 709) rfl rfl itSteps_u4 itSteps_c5
private theorem itSteps_c6 : itStepsFrom 192 32 = 898 := by decide +kernel
private theorem itSteps_u6 : itStepsFrom 0 224 = 5530 := itSteps_join (a := 192) (m := 32) (x := 4632) (y := 898) rfl rfl itSteps_u5 itSteps_c6
private theorem itSteps_c7 : itStepsFrom 224 32 = 705 := by decide +kernel
private theorem itSteps_u7 : itStepsFrom 0 256 = 6235 := itSteps_join (a := 224) (m := 32) (x := 5530) (y := 705) rfl rfl itSteps_u6 itSteps_c7
private theorem itSteps_c8 : itStepsFrom 256 32 = 875 := by decide +kernel
private theorem itSteps_u8 : itStepsFrom 0 288 = 7110 := itSteps_join (a := 256) (m := 32) (x := 6235) (y := 875) rfl rfl itSteps_u7 itSteps_c8
private theorem itSteps_c9 : itStepsFrom 288 32 = 1473 := by decide +kernel
private theorem itSteps_u9 : itStepsFrom 0 320 = 8583 := itSteps_join (a := 288) (m := 32) (x := 7110) (y := 1473) rfl rfl itSteps_u8 itSteps_c9
private theorem itSteps_c10 : itStepsFrom 320 32 = 1838 := by decide +kernel
private theorem itSteps_u10 : itStepsFrom 0 352 = 10421 := itSteps_join (a := 320) (m := 32) (x := 8583) (y := 1838) rfl rfl itSteps_u9 itSteps_c10
private theorem itSteps_c11 : itStepsFrom 352 32 = 845 := by decide +kernel
private theorem itSteps_u11 : itStepsFrom 0 384 = 11266 := itSteps_join (a := 352) (m := 32) (x := 10421) (y := 845) rfl rfl itSteps_u10 itSteps_c11
private theorem itSteps_c12 : itStepsFrom 384 32 = 1030 := by decide +kernel
private theorem itSteps_u12 : itStepsFrom 0 416 = 12296 := itSteps_join (a := 384) (m := 32) (x := 11266) (y := 1030) rfl rfl itSteps_u11 itSteps_c12
private theorem itSteps_c13 : itStepsFrom 416 32 = 1138 := by decide +kernel
private theorem itSteps_u13 : itStepsFrom 0 448 = 13434 := itSteps_join (a := 416) (m := 32) (x := 12296) (y := 1138) rfl rfl itSteps_u12 itSteps_c13
private theorem itSteps_c14 : itStepsFrom 448 13 = 600 := by decide +kernel
private theorem itSteps_u14 : itStepsFrom 0 461 = 14034 := itSteps_join (a := 448) (m := 13) (x := 13434) (y := 600) rfl rfl itSteps_u13 itSteps_c14

theorem itStepsFrom_all : itStepsFrom 0 461 = 14034 := itSteps_u14

/-- The stream at `SG_BASE`. -/
def LebAt (s : MachineState) : Prop := ∀ i < 1384, s.getByte (BitVec.ofNat 64 (0xfffa00 + i)) = slebBytes.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s) (heq : ∀ a : Word, 0xfffa00 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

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

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true := by
    rw [hA]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### The `25` decoder words (and the tail `j ht_tree`) and their blocks -/

def rodecCode : List (BitVec 32) := [0x57010e13#32, 0x88080313#32, 0x00300f93#32, 0x038f9f13#32, 0x41f308b3#32, 0x00000393#32,
  0x00010e83#32, 0x00110113#32, 0x00739393#32, 0x01d383b3#32, 0xfe0ed8e3#32, 0x01438293#32, 0x03d2e063#32, 0x00329293#32,
  0x2e028f93#32, 0xfc0fcae3#32, 0x41f302b3#32, 0xff82b283#32, 0x000f9463#32, 0x01e282b3#32, 0x00533023#32, 0x00830313#32,
  0xfd136ae3#32, 0xfbc36ce3#32, 0x88080113#32]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 4
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 4).take 1
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 5).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 7).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 11).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 13).take 3
private def rdBlkS : List (BitVec 32) := (rodecCode.drop 16).take 1
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 18).take 1
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 19).take 1
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 20).take 3
private def rdBlkH : List (BitVec 32) := (rodecCode.drop 23).take 1
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 24).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 5
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 2
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 4
shrincs_block rdSymS := symRun {} rdBlkS 0x1000#64 2
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymH := symRun {} rdBlkH 0x1000#64 2
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepS : allPcIndep rdBlkS = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepH : allPcIndep rdBlkH = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x6, .x28, .x30, .x31] rdSymP.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x17] rdSymQ.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x7] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x7] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x5] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x5, .x31] rdSymC.res.st.regs = true := rfl
private theorem rdPresS : regFilePreserved [.x5] rdSymS.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x5] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x6] rdSymW.res.st.regs = true := rfl
private theorem rdPresH : regFilePreserved [] rdSymH.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilS : rdSymS.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilH : rdSymH.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### The byte stream -/

/-- One stream byte: `lb t4, 0(sp)` and `[addi sp, slli, add, bge]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 1384) (hpc : s.pc = R + 24#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffa00 + j)) = slebBytes.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 44#64 else R + 24#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + (j + 1)) ∧
      t.getReg .x7 = accStep (s.getReg .x7) j ∧
      t.getReg .x29 = sbyte j ∧
      RegsPreserved [.x2, .x7, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x00010e83#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffa00 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x29 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 7) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_29 : s1.getReg .x29 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x29 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 7 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x7] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_29]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x7 (by decide), hs1_29]
    rfl
  · rw [hregB .x29 (by decide), hs1_29]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one code, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 1384) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 24#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffa00 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 44#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + e) ∧
        t.getReg .x7 = accFrom (s.getReg .x7) j (n + 1) ∧
        t.getReg .x29 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x7, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht7, ht29, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht7]; rfl,
      by rw [ht29, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht17, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 24#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht7', ht29, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht29,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht7', ht17]; rfl

/-! ### One code: evaluation and dwords -/

private theorem rp_mono {c c' : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ c') :
    RegsPreserved c' s t := fun r hr => h r (fun hm => hr (hc r hm))

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 720) (hk' : k < 720) :
    BitVec.ofNat 64 (0xffe8f0 + 8 * k) ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- `addi t0, t2, 20; bltu t0, t4, store` (`2` steps). -/
private theorem rd_T {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R + 44#64) (v b : Word) (h7 : s.getReg .x7 = v) (h29 : s.getReg .x29 = b) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if BitVec.ult (v + 20#64) b = true then R + 80#64 else R + 52#64) ∧
      t.getReg .x5 = v + 20#64 ∧ RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst (by simp [rdSymT.res]) (by simp [rdSymT.res]), ?_, ?_,
    SymState.regsPreserved rdPresT s _, SymState.memEq_of_nil rdMemNilT s _⟩
  · rw [SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, h7, h29]
    by_cases hc : BitVec.ult (v + 20#64) b = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, h7]

/-- `slli t0, t0, 3; addi t6, t0, 736; blt t6, zero, rep` (`3` steps). -/
private theorem rd_C {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R + 52#64) (x : Word) (h5 : s.getReg .x5 = x + 20#64) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if BitVec.slt (t6Of x) 0#64 = true then R + 16#64 else R + 64#64) ∧
      t.getReg .x31 = t6Of x ∧ RegsPreserved [.x5, .x31] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 13 3 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst (by simp [rdSymC.res]) (by simp [rdSymC.res]), ?_, ?_,
    SymState.regsPreserved rdPresC s _, SymState.memEq_of_nil rdMemNilC s _⟩
  · rw [SymState.toState_pc]
    simp only [rdSymC.res, E.eval, CmpOp.eval, BinOp.eval, h5, t6Of]
    by_cases hc : BitVec.slt ((x + 20#64) <<< ((3#64).toNat % 64) + 736#64) 0#64 = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [SymState.toState_getReg]
    simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, h5, t6Of]

set_option maxHeartbeats 1000000 in
/-- From `eval` to `store`: `t0` is dword `d` (`2`, `8` or `9` steps). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (k d : Nat) (hd : d < 720) (hw : WordOk k d) (s : MachineState) (hpc : s.pc = R + 44#64)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (h7 : s.getReg .x7 = cAcc k) (h29 : s.getReg .x29 = lastB k)
    (h30 : s.getReg .x30 = 0x0300000000000000#64)
    (hwords : ∀ j < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 80#64 ∧ t.getReg .x5 = decWord d ∧ RegsPreserved [.x5, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨s1, hst1, hs1pc, hs1_5, hreg1, hmem1⟩ := rd_T hcode s hpc (cAcc k) (lastB k) h7 h29
  unfold WordOk at hw
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hw
    rw [if_pos hw.1] at hs1pc
    exact ⟨s1, Steps.of_eq hst1 (by simp [cpSteps, hcp]) (by simp [cpSteps, hcp]), hs1pc,
      by rw [hs1_5, hw.2], rp_mono hreg1 (by decide), hmem1⟩
  · rw [if_neg hcp] at hw
    obtain ⟨hlt, hsl, hp1, hpd, hoff, hcase⟩ := hw
    rw [hlt, if_neg (by decide)] at hs1pc
    obtain ⟨s2, hst2, hs2pc, hs2_31, hreg2, hmem2⟩ := rd_C hcode s1 hs1pc (cAcc k) hs1_5
    rw [hsl, if_neg (by decide)] at hs2pc
    rw [hoff] at hs2_31
    -- `sub t0, t1, t6`
    have hstS := symRun_reloc rdSymS rdIndepS (CodeAt.sub hcode 16 1 (by decide)) s2
      (by rw [hs2pc]) (by simp [Result.obligs, rdSymS.res, Oblig.all])
    set s3 := rdSymS.res.st.toState s2 (rdSymS.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs3
    have hregS : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved rdPresS s2 _
    have hmemS : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilS s2 _
    have hs3pc : s3.pc = R + 68#64 := by
      rw [hs3, SymState.toState_pc]; simp only [rdSymS.res, E.eval]; bv_omega
    have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
      rw [hreg2 .x6 (by decide), hreg1 .x6 (by decide), h6]
    have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) := by
      rw [hs3, SymState.toState_getReg]
      simp only [rdSymS.res, RegFile.get, E.eval, BinOp.eval, hs2_6, hs2_31]
      rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    -- `ld t0, -8(t0)`
    have e8 : BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d)) + 8#64 :=
      (bv_ofNat_add _ _).symm
    obtain ⟨s4, hst4, hs4pc, hs4_5, hs4r, hs4m⟩ := ld_step (A := 0xffe8f0 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s3 = some (.base (.LD .x5 .x5 0xff8#12)) by
        rw [CodeAt.fetch_at hcode 17 0xff82b283#32 rfl s3 (by rw [hs3pc])]; rfl)
      (by rw [hs3_5, e8, BitVec.add_assoc, show (8#64 : Word) + signExtend12 0xff8#12 = 0#64 by decide, BitVec.add_zero])
      (by omega) (by omega)
    have hs4pc' : s4.pc = R + 72#64 := by rw [hs4pc, hs3pc]; bv_omega
    have hs4_5' : s4.getReg .x5 = decWord (d - cpDist d) := by
      rw [hs4_5, hmemS, hmem2, hmem1, hwords _ (by omega)]
    have hs4_31 : s4.getReg .x31 = BitVec.ofNat 64 (8 * (cpDist d - 1)) := by
      rw [hs4r .x31 (by decide), hregS .x31 (by decide), hs2_31]
    -- `bne t6, zero, store`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 18 1 (by decide)) s4
      (by rw [hs4pc']) (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s5 := rdSymE.res.st.toState s4 (rdSymE.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs5
    have hregE : RegsPreserved [] s4 s5 := SymState.regsPreserved rdPresE s4 _
    have hmemE : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilE s4 _
    have hreg5 : RegsPreserved [.x5, .x31] s s5 := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hregE r (by simp), hs4r r hr.1, hregS r (by simp [hr.1]), hreg2 r (by simp [hr.1, hr.2]), hreg1 r (by simp [hr.1])]
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hmemE, hs4m, hmemS, hmem2, hmem1]
    have hs5_5 : s5.getReg .x5 = decWord (d - cpDist d) := by rw [hregE .x5 (by simp), hs4_5']
    by_cases hc1 : cpDist d = 1
    · rw [if_pos hc1] at hcase
      have h0 : s4.getReg .x31 = 0#64 := by rw [hs4_31, hc1]
      have hs5pc : s5.pc = R + 76#64 := by
        rw [hs5, SymState.toState_pc]
        simp only [rdSymE.res, E.eval, CmpOp.eval, h0, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true]; bv_omega
      -- `add t0, t0, t5`
      have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 19 1 (by decide)) s5
        (by rw [hs5pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
      set s6 := rdSymA.res.st.toState s5 (rdSymA.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs6
      have hregA : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved rdPresA s5 _
      have hmemA : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilA s5 _
      have hs5_30 : s5.getReg .x30 = 0x0300000000000000#64 := by rw [hreg5 .x30 (by decide), h30]
      refine ⟨s6, Steps.of_eq (((((hst1.trans hst2).trans hstS).trans hst4).trans hstE).trans hstA)
        (by simp [rdSymS.res, rdSymE.res, rdSymA.res, cpSteps, hc1])
        (by simp [rdSymS.res, rdSymE.res, rdSymA.res, cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs6, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
      · rw [hs6, SymState.toState_getReg]
        simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs5_5, hs5_30]
        rw [hc1]; exact hcase
      · exact hreg5.trans hregA (fun _ h => h) (fun r h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; simp [h])
      · intro a; rw [hmemA, hmem5]
    · rw [if_neg hc1] at hcase
      have hce : CmpOp.eval .ne (s4.getReg .x31) 0#64 = true := by
        simp only [CmpOp.eval]
        apply bne_iff_ne.mpr
        rw [hs4_31]; intro h
        have h' := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h'
        simp only [BitVec.toNat_ofNat] at h'
        omega
      have hs5pc : s5.pc = R + 80#64 := by
        rw [hs5, SymState.toState_pc]
        simp only [rdSymE.res, E.eval, hce, ↓reduceIte]; bv_omega
      refine ⟨s5, Steps.of_eq ((((hst1.trans hst2).trans hstS).trans hst4).trans hstE)
        (by simp [rdSymS.res, rdSymE.res, cpSteps, hcp, hc1])
        (by simp [rdSymS.res, rdSymE.res, cpSteps, hcp, hc1]), hs5pc, ?_, hreg5, hmem5⟩
      exact hs5_5.trans hcase

set_option maxHeartbeats 1000000 in
/-- One dword: its value, then `[sd t0, 0(t1); addi t1, t1, 8; bltu t1, a7, eval]`. -/
private theorem rd_word {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (k d : Nat) (hd : d < 720) (hw : WordOk k d) (e : Nat) (s : MachineState) (hpc : s.pc = R + 44#64)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (h7 : s.getReg .x7 = cAcc k) (h29 : s.getReg .x29 = lastB k)
    (h30 : s.getReg .x30 = 0x0300000000000000#64)
    (h17 : 0xffe8f0 + 8 * d + 8 < (s.getReg .x17).toNat ↔ d + 1 < e)
    (hwords : ∀ j < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) :
    ∃ t, Steps image s (wSteps d) (wSteps d) t ∧
      t.pc = (if d + 1 < e then R + 44#64 else R + 92#64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x31] s t := by
  obtain ⟨s3, hstV, hs3pc, hs3_5, hregV, hmemV⟩ := rd_value hcode k d hd hw s hpc h6 h7 h29 h30 hwords
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by rw [hregV .x6 (by decide), h6]
  have hs3_17 : s3.getReg .x17 = s.getReg .x17 := hregV .x17 (by decide)
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 20 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (hstV.trans hstW) (by simp only [rdSymW.res, wSteps]; omega)
    (by simp only [rdSymW.res, wSteps]; omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_6, hs3_17, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xffe8f0 + 8 * d + 8)) (s.getReg .x17) = decide (d + 1 < e) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr h17
    by_cases hc : d + 1 < e
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_6, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ↓reduceIte, hs3_5]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_6, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a]
  · exact RegsPreserved.trans (c := [.x5, .x6, .x31]) hregV hregW (by decide) (by decide)

/-- The dwords `d .. itW (k + 1) - 1` of item `k`. -/
private theorem rd_words {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) (k : Nat) (hk : k < 461) :
    ∀ n d (s : MachineState), d + n + 1 = itW (k + 1) → itW k ≤ d → s.pc = R + 44#64 →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) → s.getReg .x7 = cAcc k → s.getReg .x29 = lastB k →
      s.getReg .x30 = 0x0300000000000000#64 →
      (∀ d', itW k ≤ d' → d' < itW (k + 1) → (0xffe8f0 + 8 * d' + 8 < (s.getReg .x17).toNat ↔ d' + 1 < itW (k + 1))) →
      (∀ j < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) →
      ∃ t, Steps image s (wStepsFrom d (n + 1)) (wStepsFrom d (n + 1)) t ∧ t.pc = R + 92#64 ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW (k + 1)) ∧
        (∀ j < itW (k + 1), t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 8 * d ∨ 0xffe8f0 + 8 * itW (k + 1) ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x6, .x31] s t := by
  obtain ⟨hlt, hlast720, -, -, -, -, -, -, hwds⟩ := itemOk_all k hk
  have hle : itW (k + 1) ≤ 720 := by split at hlast720 <;> omega
  intro n
  induction n with
  | zero =>
    intro d s hdn hkd hpc h6 h7 h29 h30 h17 hwords
    obtain ⟨t, hst, htpc, ht6, htw, htm, hreg⟩ := rd_word hcode k d (by omega)
      (hwds d (List.mem_range'_1.mpr ⟨hkd, by unfold rl; omega⟩)) (itW (k + 1)) s hpc h6 h7 h29 h30
      (h17 d hkd (by omega)) hwords
    refine ⟨t, Steps.of_eq hst (by simp [wStepsFrom]) (by simp [wStepsFrom]), by rw [htpc, if_neg (by omega)],
      by rw [ht6, show d + 1 = itW (k + 1) by omega], ?_, ?_, hreg⟩
    · intro j hj
      by_cases hjd : j = d
      · rw [hjd]; exact htw
      · rw [htm _ (dw_addr_ne hjd (by omega) (by omega))]; exact hwords j (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hkd hpc h6 h7 h29 h30 h17 hwords
    obtain ⟨t1, hst1, ht1pc, ht16, ht1w, ht1m, hreg1⟩ := rd_word hcode k d (by omega)
      (hwds d (List.mem_range'_1.mpr ⟨hkd, by unfold rl; omega⟩)) (itW (k + 1)) s hpc h6 h7 h29 h30
      (h17 d hkd (by omega)) hwords
    have ht1pc' : t1.pc = R + 44#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht6, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) (by omega) ht1pc' ht16
      (by rw [hreg1 .x7 (by decide), h7]) (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30])
      (by rw [hreg1 .x17 (by decide)]; exact h17)
      (fun j hj => by
        by_cases hjd : j = d
        · rw [hjd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hjd (by omega) (by omega))]; exact hwords j (by omega))
    refine ⟨t, hst1.trans hst, htpc, ht6, htw, fun a ha => ?_, hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a (by omega), ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

private abbrev LC : List Reg := [.x2, .x5, .x6, .x7, .x29, .x31]
private abbrev LI : List Reg := [.x2, .x5, .x6, .x7, .x17, .x29, .x31]

set_option maxHeartbeats 1000000 in
/-- The code of item `k` from `head`: `li t2, 0`, its bytes, its dwords, and `bltu t1, t3, head`. -/
private theorem rd_code {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) (k : Nat) (hk : k < 461)
    (s : MachineState) (hpc : s.pc = R + 20#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + cs k))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW k))
    (h17 : ∀ d', itW k ≤ d' → d' < itW (k + 1) → (0xffe8f0 + 8 * d' + 8 < (s.getReg .x17).toNat ↔ d' + 1 < itW (k + 1)))
    (h28 : s.getReg .x28 = 0xffff70#64) (h30 : s.getReg .x30 = 0x0300000000000000#64)
    (hwords : ∀ j < itW k, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j)
    (hbytes : ∀ i, cs k ≤ i → i < 1384 → s.getByte (BitVec.ofNat 64 (0xfffa00 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s (codeSteps k) (codeSteps k) t ∧
      t.pc = (if k + 1 < 461 then R + 20#64 else R + 96#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + itO (k + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW (k + 1)) ∧
      (∀ j < itW (k + 1), t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 8 * itW k ∨ 0xffe8f0 + 8 * itW (k + 1) ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved LC s t := by
  obtain ⟨hlt, hlast720, hcs, hle, hmsb, hlast, -, -, -⟩ := itemOk_all k hk
  -- `li t2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 5 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 24#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_7 : s1.getReg .x7 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x7] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_7, hs2_29, hregB, hmemB⟩ :=
    rd_bytes hcode (itO (k + 1)) hle hlast (itO (k + 1) - cs k - 1) (cs k) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_7, show itO (k + 1) - cs k - 1 + 1 = itO (k + 1) - cs k by omega] at hs2_7
  -- the dwords
  obtain ⟨s3, hstL, hs3pc, hs3_6, hs3w, hs3m, hregL⟩ := rd_words hcode k hk (rl k - 1) (itW k) s2
    (by unfold rl; omega) le_rfl hs2pc
    (by rw [hregB .x6 (by decide), hregD .x6 (by decide), h6]) hs2_7 hs2_29
    (by rw [hregB .x30 (by decide), hregD .x30 (by decide), h30])
    (by rw [hregB .x17 (by decide), hregD .x17 (by decide)]; exact h17)
    (fun j hj => by rw [hmemB, hmemD]; exact hwords j hj)
  have h28' : s3.getReg .x28 = 0xffff70#64 := by
    rw [hregL .x28 (by decide), hregB .x28 (by decide), hregD .x28 (by decide), h28]
  -- `bltu t1, t3, head`
  have hstH := symRun_reloc rdSymH rdIndepH (CodeAt.sub hcode 23 1 (by decide)) s3
    (by rw [hs3pc]) (by simp [Result.obligs, rdSymH.res, Oblig.all])
  set t := rdSymH.res.st.toState s3 (rdSymH.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with ht
  have hregH : RegsPreserved [] s3 t := SymState.regsPreserved rdPresH s3 _
  have hmemH : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilH s3 _
  have e1 : rl k - 1 + 1 = rl k := by unfold rl; omega
  have e2 : itO (k + 1) - cs k - 1 + 1 = itO (k + 1) - cs k := by omega
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstL).trans hstH)
    (by simp only [rdSymD.res, rdSymH.res, codeSteps, e1, e2] <;> omega)
    (by simp only [rdSymD.res, rdSymH.res, codeSteps, e1, e2] <;> omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymH.res, E.eval, CmpOp.eval, hs3_6, h28']
    have hult : BitVec.ult (BitVec.ofNat 64 (0xffe8f0 + 8 * itW (k + 1))) 0xffff70#64 = decide (k + 1 < 461) := by
      have h720 : itW (k + 1) ≤ 720 := by split at hlast720 <;> omega
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (n := 0xffff70) (by decide)]
      apply decide_eq_decide.mpr
      split at hlast720 <;> omega
    by_cases hc : k + 1 < 461
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [hregH .x2 (by decide), hregL .x2 (by decide), hs2_2]
  · rw [hregH .x6 (by decide), hs3_6]
  · intro j hj; rw [hmemH]; exact hs3w j hj
  · intro a ha; rw [hmemH, hs3m a ha, hmemB, hmemD]
  · exact ((hregD.trans hregB (c := LC) (by decide) (by decide)).trans hregL (c := LC) (by decide) (by decide)).trans
      hregH (c := LC) (by decide) (by decide)

set_option maxHeartbeats 1000000 in
/-- Item `k` from `head`: its repeat prefix (`li t2, 0`, the byte, `addi, bltu, slli, addi, blt`, `sub a7, t1, t6`),
then its code. -/
private theorem rd_item {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) (k : Nat) (hk : k < 461)
    (s : MachineState) (hpc : s.pc = R + 20#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + itO k))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW k))
    (h17 : (s.getReg .x17).toNat ≤ 0xffe8f0 + 8 * itW k)
    (h28 : s.getReg .x28 = 0xffff70#64) (h30 : s.getReg .x30 = 0x0300000000000000#64)
    (hwords : ∀ j < itW k, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j)
    (hbytes : ∀ i, itO k ≤ i → i < 1384 → s.getByte (BitVec.ofNat 64 (0xfffa00 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s (itSteps k) (itSteps k) t ∧
      t.pc = (if k + 1 < 461 then R + 20#64 else R + 96#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + itO (k + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW (k + 1)) ∧
      (t.getReg .x17).toNat ≤ 0xffe8f0 + 8 * itW (k + 1) ∧
      (∀ j < itW (k + 1), t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 + 8 * itW k ∨ 0xffe8f0 + 8 * itW (k + 1) ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved LI s t := by
  obtain ⟨hlt, hlast720, hcs', hle, -, -, hpre, -, -⟩ := itemOk_all k hk
  have h720 : itW (k + 1) ≤ 720 := by split at hlast720 <;> omega
  by_cases hr : rl k = 1
  · have hcs : cs k = itO k := if_pos hr
    obtain ⟨t, hst, htpc, ht2, ht6, htw, htm, hreg⟩ := rd_code hcode k hk s hpc (by rw [hsp, hcs]) h6
      (fun d' h1 h2 => by unfold rl at hr; constructor <;> intro <;> omega) h28 h30 hwords
      (fun i h1 h2 => hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq hst (by simp [itSteps, hr]) (by simp [itSteps, hr]), htpc, ht2, ht6, ?_, htw, htm,
      rp_mono hreg (by decide)⟩
    rw [hreg .x17 (by decide)]; omega
  · obtain ⟨hn1, hnu, hns, hneg⟩ := hpre hr
    have hcs : cs k = itO k + 1 := if_neg hr
    -- `li t2, 0`
    have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 5 1 (by decide)) s
      (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
    set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = R + 24#64 := by
      rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
    have hs1_7 : s1.getReg .x7 = 0#64 := by
      rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
    have hregD : RegsPreserved [.x7] s s1 := SymState.regsPreserved rdPresD s _
    have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
    -- the prefix byte
    obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_7, hs2_29, hregB, hmemB⟩ :=
      rd_bytes hcode (itO k + 1) (by omega) (by rw [Nat.add_sub_cancel]; exact hn1) 0 (itO k) s1 (by omega)
        (fun j' h1 h2 => absurd h2 (by omega)) hs1pc (by rw [hregD .x2 (by decide), hsp])
        (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
    rw [hs1_7] at hs2_7
    rw [Nat.add_sub_cancel] at hs2_29
    obtain ⟨s3, hst3, hs3pc, hs3_5, hreg3, hmem3⟩ := rd_T hcode s2 hs2pc (pAcc k) (sbyte (itO k)) hs2_7 hs2_29
    rw [hnu, if_neg (by decide)] at hs3pc
    obtain ⟨s4, hst4, hs4pc, hs4_31, hreg4, hmem4⟩ := rd_C hcode s3 hs3pc (pAcc k) hs3_5
    rw [hns, if_pos rfl] at hs4pc
    -- `sub a7, t1, t6`
    have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 4 1 (by decide)) s4
      (by rw [hs4pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
    set s5 := rdSymQ.res.st.toState s4 (rdSymQ.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs5
    have hregQ : RegsPreserved [.x17] s4 s5 := SymState.regsPreserved rdPresQ s4 _
    have hmemQ : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilQ s4 _
    have hs5pc : s5.pc = R + 20#64 := by
      rw [hs5, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
    have hreg5 : RegsPreserved LI s s5 :=
      (((hregD.trans hregB (c := LI) (by decide) (by decide)).trans hreg3 (c := LI) (by decide) (by decide)).trans
        hreg4 (c := LI) (by decide) (by decide)).trans hregQ (c := LI) (by decide) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hmemQ, hmem4, hmem3, hmemB, hmemD]
    have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW k) := by
      rw [hreg4 .x6 (by decide), hreg3 .x6 (by decide), hregB .x6 (by decide), hregD .x6 (by decide), h6]
    have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW (k + 1)) := by
      rw [hs5, SymState.toState_getReg]
      simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs4_6, hs4_31]
      rw [BitVec.sub_eq_add_neg, hneg, bv_ofNat_add]; congr 1; unfold rl; omega
    obtain ⟨t, hst, htpc, ht2, ht6, htw, htm, hreg⟩ := rd_code hcode k hk s5 hs5pc
      (by rw [hregQ .x2 (by decide), hreg4 .x2 (by decide), hreg3 .x2 (by decide), hs2_2, hcs])
      (by rw [hregQ .x6 (by decide), hs4_6])
      (fun d' h1 h2 => by rw [hs5_17, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [hreg5 .x28 (by decide), h28]) (by rw [hreg5 .x30 (by decide), h30])
      (fun j hj => by rw [hmem5]; exact hwords j hj)
      (fun i h1 h2 => by rw [getByte_of_memEq hmem5]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (((((hstD.trans hstB).trans hst3).trans hst4).trans hstQ).trans hst)
      (by simp only [rdSymD.res, rdSymQ.res, itSteps, hr, if_false] <;> omega)
      (by simp only [rdSymD.res, rdSymQ.res, itSteps, hr, if_false] <;> omega), htpc, ht2, ht6, ?_, htw, fun a ha => ?_, ?_⟩
    · rw [hreg .x17 (by decide), hs5_17, bv_ofNat_toNat_of_lt (by omega)]
    · rw [htm a ha, hmem5]
    · exact hreg5.trans hreg (c := LI) (by decide) (by decide)

set_option maxHeartbeats 1000000 in
/-- Items `k .. 460`. -/
private theorem rd_items {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n k (s : MachineState), k + n = 460 → s.pc = R + 20#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffa00 + itO k) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * itW k) →
      (s.getReg .x17).toNat ≤ 0xffe8f0 + 8 * itW k →
      s.getReg .x28 = 0xffff70#64 → s.getReg .x30 = 0x0300000000000000#64 →
      (∀ j < itW k, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) →
      (∀ i, itO k ≤ i → i < 1384 → s.getByte (BitVec.ofNat 64 (0xfffa00 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (itStepsFrom k (n + 1)) (itStepsFrom k (n + 1)) t ∧ t.pc = R + 96#64 ∧
        (∀ j < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * j)) = decWord j) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 + 8 * itW k ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved LI s t := by
  intro n
  induction n with
  | zero =>
    intro k s hkn hpc hsp h6 h17 h28 h30 hwords hbytes
    obtain rfl : k = 460 := by omega
    obtain ⟨t, hst, htpc, -, -, -, htw, htm, hreg⟩ := rd_item hcode 460 (by decide) s hpc hsp h6 h17 h28 h30 hwords hbytes
    have h720 : itW 461 = 720 := by decide
    refine ⟨t, Steps.of_eq hst (by simp [itStepsFrom]) (by simp [itStepsFrom]), by rw [htpc, if_neg (by decide)], ?_, ?_, hreg⟩
    · intro j hj; exact htw j (by rw [h720]; exact hj)
    · intro a ha; exact htm a (by rw [h720]; omega)
  | succ n ih =>
    intro k s hkn hpc hsp h6 h17 h28 h30 hwords hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, ht117, ht1w, ht1m, hreg1⟩ :=
      rd_item hcode k (by omega) s hpc hsp h6 h17 h28 h30 hwords hbytes
    obtain ⟨hlt, hlast720, -, -, -, -, -, -, -⟩ := itemOk_all k (by omega)
    obtain ⟨-, -, hcs1, -, -, -, -, hin, -⟩ := itemOk_all (k + 1) (by omega)
    obtain ⟨-, -, hcs0, -, -, -, -, -, -⟩ := itemOk_all k (by omega)
    have h720 : itW (k + 1) < 720 := by rw [if_pos (by omega)] at hlast720; exact hlast720
    have hcsk : itO k ≤ cs k := by unfold cs; split <;> omega
    obtain ⟨t, hst, htpc, htw, htm, hreg⟩ := ih (k + 1) t1 (by omega) (by rw [ht1pc, if_pos (by omega)]) ht12 ht16 ht117
      (by rw [hreg1 .x28 (by decide), h28]) (by rw [hreg1 .x30 (by decide), h30]) ht1w
      (fun i h1 h2 => by
        unfold MachineState.getByte
        rw [ht1m _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, htw, fun a ha => ?_, hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a (by omega), ht1m a (by omega)]

set_option maxHeartbeats 1000000 in
/-- The decoder from `rodec` to its tail word (`14040` steps). -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffa00#64) (h16 : s.getReg .x16 = 0xfff070#64) (hleb : LebAt s) :
    ∃ t, Steps image s 14040 14040 t ∧ t.pc = R + 100#64 ∧ t.getReg .x2 = 0xffe8f0#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffe8f0 + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s t := by
  -- `addi t3, sp, 1392; addi t1, a6, -1920; li t6, 3; slli t5, t6, 56`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 4 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 16#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x6, .x28, .x30, .x31] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_6 : s1.getReg .x6 = 0xffe8f0#64 := by
    rw [hs1, SymState.toState_getReg]; (simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, h16]) <;> rfl
  have hs1_28 : s1.getReg .x28 = 0xffff70#64 := by
    rw [hs1, SymState.toState_getReg]; (simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]) <;> rfl
  have hs1_30 : s1.getReg .x30 = 0x0300000000000000#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  have hs1_31 : s1.getReg .x31 = 3#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  -- `sub a7, t1, t6`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 4 1 (by decide)) s1
    hs1pc (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s2 := rdSymQ.res.st.toState s1 (rdSymQ.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs2
  have hregQ : RegsPreserved [.x17] s1 s2 := SymState.regsPreserved rdPresQ s1 _
  have hmemQ : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilQ s1 _
  have hs2pc : s2.pc = R + 20#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hs2_17 : s2.getReg .x17 = 0xffe8ed#64 := by
    rw [hs2, SymState.toState_getReg]; (simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs1_6, hs1_31]) <;> rfl
  -- the items
  obtain ⟨s3, hstL, hs3pc, hs3w, hs3m, hregL⟩ := rd_items hcode 460 0 s2 rfl hs2pc
    (by rw [hregQ .x2 (by decide), hregP .x2 (by decide), hsp, itO_0] <;> rfl)
    (by rw [hregQ .x6 (by decide), hs1_6, itW_0] <;> rfl)
    (by rw [hs2_17, itW_0]; decide)
    (by rw [hregQ .x28 (by decide), hs1_28]) (by rw [hregQ .x30 (by decide), hs1_30])
    (fun j hj => by rw [itW_0] at hj; exact absurd hj (Nat.not_lt_zero j))
    (fun i _ h2 => by rw [getByte_of_memEq hmemQ, getByte_of_memEq hmemP]; exact hleb i h2)
  have hs3_16 : s3.getReg .x16 = 0xfff070#64 := by
    rw [hregL .x16 (by decide), hregQ .x16 (by decide), hregP .x16 (by decide), h16]
  -- `addi sp, a6, -1920`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 24 1 (by decide)) s3
    (by rw [hs3pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s3 (rdSymX.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s3 t := SymState.regsPreserved rdPresX s3 _
  have hmemX : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilX s3 _
  have hsteps : itStepsFrom 0 (460 + 1) = 14034 := itStepsFrom_all
  refine ⟨t, Steps.of_eq (((hstP.trans hstQ).trans hstL).trans hstX)
    (by rw [hsteps]; rfl) (by rw [hsteps]; rfl),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; (simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs3_16]) <;> rfl
  · intro k hk
    rw [hmemX]; exact hs3w k hk
  · intro a ha
    rw [hmemX, hs3m a (by rw [itW_0]; omega), hmemQ, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31])
      (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31])
        (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31]) hregP hregQ (by decide) (by decide))
        hregL (by decide) (by decide))
      hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`14042` steps). -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 100#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffa00#64) (h16 : s.getReg .x16 = 0xfff070#64) (hleb : LebAt s) :
    ∃ t, Steps image s 14042 14042 t ∧ t.pc = R + 100#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = 0xffe8f0#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffe8f0 + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (by rw [hs1r .x16 (by decide), h16]) (hleb.of_getMem_eq fun a _ => hs1m a)
  have h3 := Steps.of_j (hfT s2 hs2pc)
  refine ⟨s2.setPC (s2.pc + signExtend21 offT), Steps.of_eq ((h1.trans h2).trans h3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.pc + signExtend21 offT = _; rw [hs2pc]
  · rw [MachineState.getReg_setPC, hreg .x1 (by decide), hs1_1]
  · rw [MachineState.getReg_setPC, hs2sp]
  · intro k hk; rw [MachineState.getMem_setPC]; exact hro k hk
  · intro a ha; rw [MachineState.getMem_setPC, hmem a ha, hs1m]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1r r (fun h => hr (by rw [h]; simp))]

/-! ### The decoder in the sign image -/

theorem codeAt_SG_rodec : CodeAt signImage 0x2efc#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1983).take 25 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 1983)

/-- `j ht_tree` (`0x22f0`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x2f60#64 [0xb90ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2008).take 1 = [0xb90ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2008)

/-- The decoder run of sign: from `sg_start+9` (`jal ra, rodec`) to `ht_tree`. -/
theorem sg_rodec (s : MachineState) (hpc : s.pc = 0x1024#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 SG_BASE) (h16 : s.getReg .x16 = 0xfff070#64)
    (hleb : LebAt s) :
    ∃ t, Steps signImage s 14042 14042 t ∧ t.pc = SG_PC_ht_tree ∧
      t.getReg .x1 = 0x1028#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MS ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (RO_MS + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < RO_MS ∨ RO_MS + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s t := by
  have hfC : fetch signImage s = some (.base (.JAL .x1 0x1ed8#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_sg_start 9 0x6d9010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  obtain ⟨t, h, p, r1, r2, ro, m, r⟩ := rd_call codeAt_SG_rodec s 0x1ed8#21 0x1ff390#21 hfC (by rw [hpc]; decide)
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_rodecTail 0 0xb90ff06f#32 rfl t (by rw [ht]; decide)]; rfl) hsp h16 hleb
  exact ⟨t, h, by rw [p]; decide, by rw [r1, hpc]; decide, r2, ro, m, r⟩

/-- The tables and the data of the verifier, from the decoded dwords and the last 18 dwords of `roWords`. -/
theorem tabs_of_dec {t : MachineState} (hw : ∀ k < 720, t.getMem (BitVec.ofNat 64 (RO_MS + 8 * k)) = decWord k)
    (htl : ∀ i < 18, t.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))) = S2769.Machine.roWords.getD (160 + i) 0) :
    RodataAt t ∧ MsTabs t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  refine ⟨fun i hi => ?_, fun j hj i hi => ?_⟩
  · by_cases h : i < 160
    · rw [show RODATA_LO + 8 * i = RO_MS + 8 * (560 + i) by omega, hw _ (by omega), decWord, if_neg (by omega),
        Nat.add_sub_cancel_left]
    · have e := htl (i - 160) (by omega)
      rwa [show 160 + (i - 160) = i by omega] at e
  · rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = RO_MS + 8 * (80 * j + i) by omega, hw _ (by omega), decWord, if_pos (by omega)]

end ShrincsGolfCandidate.S2769.Machine.SgDec
