import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# [zG] Start-up decoder of the sign image (`rodec`)

The sign image carries `slebBytes` (1728 bytes, at `SG_BASE = 0xfff940`) in place of `sroBytes` (5904 bytes, the
search tables `msBytes` and the verifier data `roBytes`, at `RO_MS = 0xffe8f0`). Its first 1581 bytes are the
dwords 0 to 719 of `sroBytes` as a stream (the format of the decoder of our entry on de5c11b5, `S2795/Machine/Rodec.lean`
there: big-endian 7-bit groups, last byte with bit 7 set; `D + 40` in `-88 .. -1` copies the dword that many places back,
the one-byte code `-41` is "the previous dword plus `3 <<< 56`", otherwise `D + 40` is the dword), then 3 zero bytes, then the
last 18 dwords as they are, at their place.

`sg_start` calls `ht_tree` at word 9 with `a6 = 0xfff070`; that call goes to `rodec`, placed in the first 22 words of the unused `sg_pad`. It
decodes IN PLACE to `RO_MS` (the write end stays at or below the read pointer; after the last streamed dword it passes it,
which is the loop's exit test), sets `sp = a6 - 1920 = RO_MS` and tail-jumps to `ht_tree`. Only `t0 .. t5`, `sp` and `ra` change.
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

/-- Stream offset of dword `d` (`lebOff 720 = 1581`). -/
def lebOffs : List Nat := [
  0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 19, 23, 24, 29, 30, 34, 37, 39,
  41, 45, 46, 51, 55, 59, 62, 64, 65, 66, 67, 72, 76, 80, 82, 84, 85, 89, 90, 95,
  99, 103, 105, 107, 108, 109, 110, 115, 119, 123, 125, 127, 128, 132, 133, 138, 142, 146, 148, 150,
  151, 155, 156, 160, 164, 168, 170, 171, 172, 176, 177, 187, 191, 192, 193, 194, 195, 196, 197, 198,
  199, 201, 202, 203, 204, 205, 206, 207, 208, 211, 214, 216, 217, 218, 219, 224, 225, 229, 232, 234,
  235, 236, 237, 242, 243, 247, 250, 252, 253, 254, 255, 260, 261, 265, 267, 269, 270, 271, 272, 277,
  278, 282, 284, 286, 287, 291, 292, 297, 298, 302, 304, 306, 307, 311, 312, 317, 318, 322, 324, 326,
  327, 328, 329, 334, 335, 339, 341, 343, 344, 345, 346, 350, 351, 355, 356, 357, 358, 362, 363, 373,
  377, 379, 380, 381, 382, 383, 384, 385, 386, 389, 392, 394, 395, 399, 400, 405, 406, 409, 412, 414,
  415, 419, 420, 425, 429, 433, 436, 438, 439, 440, 441, 446, 450, 454, 456, 458, 459, 463, 464, 469,
  473, 477, 479, 481, 482, 483, 484, 489, 493, 497, 499, 501, 502, 506, 507, 512, 516, 520, 522, 524,
  525, 526, 527, 531, 535, 539, 540, 541, 542, 546, 547, 557, 561, 562, 563, 564, 565, 566, 567, 568,
  569, 571, 572, 573, 574, 575, 576, 577, 578, 581, 584, 586, 589, 599, 600, 605, 606, 609, 612, 614,
  616, 620, 621, 626, 630, 634, 637, 639, 640, 644, 645, 650, 654, 658, 660, 662, 663, 667, 668, 673,
  677, 681, 683, 685, 686, 690, 691, 696, 700, 704, 706, 708, 709, 713, 714, 719, 723, 727, 729, 731,
  732, 733, 734, 738, 742, 746, 748, 749, 750, 754, 755, 765, 769, 770, 771, 772, 773, 774, 775, 776,
  777, 778, 780, 781, 782, 783, 784, 785, 786, 789, 792, 794, 795, 799, 800, 805, 806, 809, 812, 814,
  816, 820, 821, 825, 829, 832, 835, 837, 839, 843, 844, 854, 858, 862, 864, 865, 866, 870, 871, 873,
  877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896,
  897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916,
  917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 936, 937, 938, 939, 940,
  941, 942, 943, 948, 949, 950, 951, 952, 953, 954, 955, 959, 960, 964, 966, 968, 969, 973, 974, 984,
  985, 989, 990, 991, 992, 996, 997, 998, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013,
  1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033,
  1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1054, 1055, 1056, 1057, 1058,
  1059, 1060, 1061, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1089,
  1090, 1094, 1096, 1098, 1099, 1100, 1101, 1111, 1112, 1116, 1117, 1118, 1119, 1123, 1124, 1125, 1129, 1130, 1131, 1132,
  1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152,
  1153, 1154, 1156, 1157, 1158, 1160, 1162, 1165, 1168, 1173, 1182, 1189, 1199, 1202, 1203, 1205, 1206, 1207, 1208, 1209,
  1210, 1212, 1214, 1217, 1220, 1225, 1235, 1242, 1252, 1255, 1257, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1267, 1270,
  1273, 1278, 1288, 1295, 1305, 1306, 1307, 1309, 1310, 1311, 1313, 1314, 1315, 1316, 1317, 1318, 1321, 1322, 1323, 1324,
  1325, 1326, 1328, 1330, 1331, 1340, 1349, 1354, 1359, 1363, 1371, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382,
  1383, 1385, 1387, 1389, 1391, 1393, 1394, 1395, 1397, 1399, 1408, 1417, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1433,
  1434, 1435, 1436, 1437, 1446, 1455, 1457, 1458, 1459, 1468, 1470, 1471, 1472, 1481, 1482, 1483, 1484, 1485, 1486, 1487,
  1488, 1497, 1499, 1500, 1501, 1510, 1512, 1513, 1514, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1535, 1537, 1538,
  1539, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1563, 1569, 1570, 1571, 1572, 1576, 1577, 1578, 1579, 1580,
  1581
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal, `1` for "previous + `3 <<< 56`". -/
def cpDists : List Nat := [
  0, 0, 0, 0, 2, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
  0, 20, 0, 0, 0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 24, 0, 24, 0, 0,
  0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 37, 60, 0, 0, 0, 0, 5, 6, 2, 2, 2, 2, 2, 2,
  0, 15, 3, 80, 2, 3, 2, 2, 0, 0, 0, 48, 77, 48, 0, 3, 0, 0, 0, 72,
  80, 20, 0, 75, 0, 0, 0, 8, 5, 8, 0, 80, 0, 0, 0, 24, 80, 24, 0, 75,
  0, 0, 0, 72, 0, 72, 0, 80, 0, 0, 0, 72, 0, 72, 0, 83, 0, 0, 0, 8,
  5, 8, 0, 88, 0, 0, 0, 8, 5, 8, 0, 88, 0, 88, 45, 68, 0, 88, 0, 0,
  0, 7, 7, 80, 2, 3, 2, 2, 0, 0, 0, 48, 0, 48, 0, 3, 0, 0, 0, 72,
  0, 20, 0, 0, 0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 80, 0, 80, 0, 0,
  0, 0, 0, 8, 5, 8, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 8,
  5, 8, 0, 0, 0, 72, 37, 60, 0, 72, 0, 0, 5, 6, 2, 2, 2, 2, 2, 2,
  0, 0, 3, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 16,
  13, 10, 0, 0, 0, 0, 65, 60, 0, 80, 0, 0, 5, 6, 2, 2, 2, 2, 2, 2,
  0, 0, 0, 0, 5, 6, 2, 2, 0, 0, 0, 64, 0, 64, 0, 3, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 28, 0, 48, 0, 0,
  5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  0, 47, 79, 80, 5, 6, 2, 2, 80, 80, 80, 80, 77, 80, 0, 3, 80, 80, 80, 80,
  80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 0, 0, 0, 0, 0, 0, 0, 80,
  0, 88, 41, 36, 0, 88, 88, 0, 5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  0, 39, 79, 80, 5, 6, 2, 2, 80, 80, 80, 80, 77, 80, 0, 3, 80, 80, 80, 80,
  80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 0, 80,
  0, 0, 0, 8, 5, 8, 0, 80, 0, 88, 49, 44, 0, 88, 88, 0, 5, 6, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  67, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 13, 0, 48, 18, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 14, 20, 0, 32, 32, 0, 0, 0,
  0, 0, 0, 0, 32, 12, 0, 16, 16, 0, 0, 32, 32, 32, 32, 0, 32, 32, 32, 32,
  32, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 0, 0, 2, 0,
  0, 0, 0, 0, 0, 2, 11, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 43, 44, 0, 0, 3, 4, 0, 27, 3, 4, 3, 2, 3, 2,
  0, 0, 3, 4, 0, 0, 3, 4, 0, 2, 3, 2, 16, 2, 3, 2, 0, 0, 3, 4,
  0, 2, 3, 2, 12, 2, 3, 2, 40, 0, 0, 4, 40, 41, 0, 4, 12, 2, 3, 2
]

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

/-- `t1` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, the literal or the copy (plain, or "previous + `3 <<< 56`" for the
byte `-57`), and the in-place and exit conditions. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 1581 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 40#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 40#64 = decWord d
  else
    BitVec.ult (dwAcc d + 40#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 40#64) <<< 3) + BitVec.ofNat 64 (0xffe8f0 + 8 * d) = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d)) ∧
      (if cpDist d = 1 then
        sbyte (lebOff (d + 1) - 1) = 0xffffffffffffffd7#64 ∧ decWord (d - cpDist d) + 0x0300000000000000#64 = decWord d
      else
        sbyte (lebOff (d + 1) - 1) ≠ 0xffffffffffffffd7#64 ∧ decWord (d - cpDist d) = decWord d)) ∧
  (if d + 1 < 720 then 0xffe8f0 + 8 * (d + 1) ≤ 0xfff940 + lebOff (d + 1) else 0xfff940 + lebOff (d + 1) < 0xffe8f0 + 8 * (d + 1))

theorem dwOk_all : ∀ d < 720, DwOk d := by decide +kernel

theorem lebOff_0 : lebOff 0 = 0 := by decide
theorem lebOff_720 : lebOff 720 = 1581 := by decide

/-- Extra steps of a copy (`slli, add, ld, bne`, and `add` for "previous + `3 <<< 56`"). -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 5 else 4

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + cpSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 720 = 13812 := by decide +kernel

/-- The stream at `SG_BASE`. -/
def LebAt (s : MachineState) : Prop := ∀ i < 1581, s.getByte (BitVec.ofNat 64 (0xfff940 + i)) = slebBytes.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s) (heq : ∀ a : Word, 0xfff940 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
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

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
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
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### The `21` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [0x88080293#32, 0x30000eb7#32, 0x01ce9e93#32, 0xfd700f13#32, 0x00000313#32, 0x00010383#32, 0x00110113#32, 0x00731313#32, 0x00730333#32, 0xfe03d8e3#32, 0x02830e13#32, 0x007e6c63#32, 0x003e1e13#32, 0x005e0e33#32, 0x000e3e03#32, 0x01e39463#32, 0x01de0e33#32, 0x01c2b023#32, 0x00828293#32, 0xfc5172e3#32, 0x88080113#32]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 4
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 4).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 6).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 10).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 12).take 2
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 15).take 1
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 16).take 1
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 17).take 3
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 20).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 5
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x5, .x29, .x30] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x6] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x6] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x28] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x28] rdSymC.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x28] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x5] rdSymW.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### The dword stream -/

/-- One stream byte: `lb t2, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 1581) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfff940 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfff940 + j)) = slebBytes.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 40#64 else R + 20#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfff940 + (j + 1)) ∧
      t.getReg .x6 = accStep (s.getReg .x6) j ∧
      t.getReg .x7 = sbyte j ∧
      RegsPreserved [.x2, .x6, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x7 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 5 0x00010383#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfff940 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x7 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 6) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_7 : s1.getReg .x7 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x7 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 6 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x6] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_7]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x6 (by decide), hs1_7]
    rfl
  · rw [hregB .x7 (by decide), hs1_7]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 1581) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 20#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfff940 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfff940 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 40#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfff940 + e) ∧
        t.getReg .x6 = accFrom (s.getReg .x6) j (n + 1) ∧
        t.getReg .x7 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x6, .x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht6, ht7, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht6]; rfl,
      by rw [ht7, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht16, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 20#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht6', ht7, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht7,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht6', ht16]; rfl

/-- From the last byte to the store: `t3` is dword `d`, a literal (`2` steps), a copy (`6`), or the
previous dword plus `3 <<< 56` (`7`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 40#64)
    (ha1 : s.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha2 : s.getReg .x6 = dwAcc d) (ha4 : s.getReg .x7 = sbyte (lebOff (d + 1) - 1))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffd7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 68#64 ∧ t.getReg .x28 = decWord d ∧ RegsPreserved [.x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 10 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x28] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_28 : s1.getReg .x28 = dwAcc d + 40#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 40#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 68#64 else R + 48#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 40#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, cpSteps, hcp]) (by simp [rdSymT.res, cpSteps, hcp]), hs1pc,
      by rw [hs1_28, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hcase⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    -- `slli t3, t3, 3; add t3, t3, t0`
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 12 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 56#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hregT .x5 (by decide), ha1]
      rfl
    -- `ld t3, 0(t3)`
    obtain ⟨s3, hst3, hs3pc, hs3_28, hs3r, hs3m⟩ := ld_step (A := 0xffe8f0 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x28 .x28 0#12)) by
        rw [CodeAt.fetch_at hcode 14 0x000e3e03#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_28 (by omega) (by omega)
    have hs3pc' : s3.pc = R + 60#64 := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_28' : s3.getReg .x28 = decWord (d - cpDist d) := by
      rw [hs3_28, hmemC, hmemT, hwords _ (by omega)]
    have hreg3 : RegsPreserved [.x28] s s3 := fun r hr => by
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hs3m, hmemC, hmemT]
    have hs3_7 : s3.getReg .x7 = sbyte (lebOff (d + 1) - 1) := by rw [hreg3 .x7 (by decide), ha4]
    have hs3_30 : s3.getReg .x30 = 0xffffffffffffffd7#64 := by rw [hreg3 .x30 (by decide), h30]
    -- `bne t2, t5, store`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 15 1 (by decide)) s3
      (by rw [hs3pc']) (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffd7#64) = true
        then R + 68#64 else R + 64#64 := by
      rw [hs4, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs3_7, hs3_30]
      by_cases hc : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffd7#64) = true
      · simp only [hc, ↓reduceIte]; bv_omega
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
    have hs4_28 : s4.getReg .x28 = decWord (d - cpDist d) := by rw [hregE .x28 (by simp), hs3_28']
    have hreg4 : RegsPreserved [.x28] s s4 := fun r hr => by rw [hregE r (by simp), hreg3 r hr]
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmemE, hmem3]
    by_cases hc1 : cpDist d = 1
    · rw [if_pos hc1] at hcase
      obtain ⟨hsb, hw⟩ := hcase
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffd7#64) = false := by
        rw [hsb]; exact bne_self_eq_false _
      rw [hne, if_neg (by decide)] at hs4pc
      -- `add t3, t3, t4`
      have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 16 1 (by decide)) s4
        (by rw [hs4pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x28] s4 s5 := SymState.regsPreserved rdPresA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilA s4 _
      have hs4_29 : s4.getReg .x29 = 0x0300000000000000#64 := by
        rw [hregE .x29 (by simp), hreg3 .x29 (by decide), h29]
      refine ⟨s5, Steps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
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
      have hne : (sbyte (lebOff (d + 1) - 1) != 0xffffffffffffffd7#64) = true := bne_iff_ne.mpr hsb
      rw [if_pos hne] at hs4pc
      refine ⟨s4, Steps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1]), hs4pc, ?_, hreg4, hmem4⟩
      rw [hs4_28, hw]

/-- One dword: `li t1, 0`, its bytes, its value, then `[sd, addi, bgeu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfff940 + lebOff d))
    (ha1 : s.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (h29 : s.getReg .x29 = 0x0300000000000000#64) (h30 : s.getReg .x30 = 0xffffffffffffffd7#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 1581 →
      s.getByte (BitVec.ofNat 64 (0xfff940 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 720 then R + 16#64 else R + 80#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfff940 + lebOff (d + 1)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _, hexit⟩ := dwOk_all d hd
  -- `li t1, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 4 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 20#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_6 : s1.getReg .x6 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x6] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_6, hs2_7, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_6, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_6
  have hs2_5 : s2.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
    rw [hregB .x5 (by decide), hregD .x5 (by decide), ha1]
  have hs2_29 : s2.getReg .x29 = 0x0300000000000000#64 := by
    rw [hregB .x29 (by decide), hregD .x29 (by decide), h29]
  have hs2_30 : s2.getReg .x30 = 0xffffffffffffffd7#64 := by
    rw [hregB .x30 (by decide), hregD .x30 (by decide), h30]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_28, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_5 hs2_6 hs2_7 hs2_29 hs2_30
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by rw [hregV .x5 (by decide), hs2_5]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xfff940 + lebOff (d + 1)) := by rw [hregV .x2 (by decide), hs2_2]
  -- `[sd t3, 0(t0); addi t0, t0, 8; bgeu sp, t0, dw]`
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 17 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_5, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x5] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_5, hs3_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff940 + lebOff (d + 1))) (BitVec.ofNat 64 (0xffe8f0 + 8 * d + 8)) =
        decide ¬(d + 1 < 720) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      by_cases hc : d + 1 < 720
      · rw [if_pos hc] at hexit
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => absurd hc h⟩
      · rw [if_neg hc] at hexit
        exact decide_eq_decide.mpr ⟨fun _ => hc, fun _ => by omega⟩
    by_cases hc : d + 1 < 720
    · simp only [hult, hc, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; bv_omega
    · simp only [hult, hc, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hs3_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_5, bv_ofNat_add]
    congr 1
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ↓reduceIte, hs3_28]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_5, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x5, .x6, .x7, .x28]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 720) (hk' : k < 720) :
    BitVec.ofNat 64 (0xffe8f0 + 8 * k) ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) :=
  ofNat_ne' (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes from `lebOff (d + 1)` on alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d + 1 < 720)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : lebOff (d + 1) ≤ i)
    (hi' : i < 1581) :
    t.getByte (BitVec.ofNat 64 (0xfff940 + i)) = s.getByte (BitVec.ofNat 64 (0xfff940 + i)) := by
  obtain ⟨_, _, _, _, _, hexit⟩ := dwOk_all d (by omega)
  rw [if_pos hd] at hexit
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 719`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 719 → s.pc = R + 16#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfff940 + lebOff d) →
      s.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) →
      s.getReg .x29 = 0x0300000000000000#64 → s.getReg .x30 = 0xffffffffffffffd7#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 1581 →
        s.getByte (BitVec.ofNat 64 (0xfff940 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 80#64 ∧ t.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * 720) ∧
        (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffe8f0 + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x28] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 h29 h30 hwords hbytes
    obtain rfl : d = 719 := by omega
    obtain ⟨t, hst, htpc, _, ht5, htw, htm, hreg⟩ := rd_dword hcode 719 (by decide) s hpc hsp ha1 h29 h30
      hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, ht5, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 719
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 h29 h30 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht15, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 h29 h30
      hwords hbytes
    have ht1pc' : t1.pc = R + 16#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht5, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht15
      (by rw [hreg1 .x29 (by decide), h29]) (by rw [hreg1 .x30 (by decide), h30])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h1 h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht5, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-- The decoder from `rodec` to its tail word (`13817` steps). -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfff940#64) (h16 : s.getReg .x16 = 0xfff070#64) (hleb : LebAt s) :
    ∃ t, Steps image s 13817 13817 t ∧ t.pc = R + 84#64 ∧ t.getReg .x2 = 0xffe8f0#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffe8f0 + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x29, .x30] s t := by
  -- `addi t0, a6, -1920; lui t4, 0x30000; slli t4, t4, 28; addi t5, zero, -41`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 4 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 16#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x5, .x29, .x30] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, h16]; rfl
  have hs1_29 : s1.getReg .x29 = 0x0300000000000000#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  have hs1_30 : s1.getReg .x30 = 0xffffffffffffffd7#64 := by
    rw [hs1, SymState.toState_getReg]
    rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_5, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 719 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_5 hs1_29 hs1_30 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  have hs2_16 : s2.getReg .x16 = 0xfff070#64 := by rw [hregL .x16 (by decide), hregP .x16 (by decide), h16]
  -- `addi sp, a6, -1920`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 20 1 (by decide)) s2
    hs2pc (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s2 (rdSymX.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s2 t := SymState.regsPreserved rdPresX s2 _
  have hmemX : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilX s2 _
  refine ⟨t, Steps.of_eq ((hstP.trans hstL).trans hstX)
    (by rw [dwStepsFrom_all]; rfl) (by rw [dwStepsFrom_all]; rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs2_16]; rfl
  · intro k hk
    rw [hmemX]; exact hs2w k hk
  · intro a ha
    rw [hmemX, hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30])
      (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30]) hregP hregL (by decide) (by decide))
      hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`13819` steps). -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 84#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfff940#64) (h16 : s.getReg .x16 = 0xfff070#64) (hleb : LebAt s) :
    ∃ t, Steps image s 13819 13819 t ∧ t.pc = R + 84#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = 0xffe8f0#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffe8f0 + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30] s t := by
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

theorem codeAt_SG_rodec : CodeAt signImage 0x2f9c#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2023).take 21 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 21 (signImage.code.drop 2023)

/-- `j ht_tree` (`0x233c`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x2ff0#64 [0xb4cff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2044).take 1 = [0xb4cff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2044)

/-- The decoder run of sign: from `sg_start+9` (`jal ra, rodec`) to `ht_tree`. -/
theorem sg_rodec (s : MachineState) (hpc : s.pc = 0x1024#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 SG_BASE) (h16 : s.getReg .x16 = 0xfff070#64)
    (hleb : LebAt s) :
    ∃ t, Steps signImage s 13819 13819 t ∧ t.pc = SG_PC_ht_tree ∧
      t.getReg .x1 = 0x1028#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MS ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (RO_MS + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < RO_MS ∨ RO_MS + 8 * 720 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30] s t := by
  have hfC : fetch signImage s = some (.base (.JAL .x1 0x1f78#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_sg_start 9 0x779010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  obtain ⟨t, h, p, r1, r2, ro, m, r⟩ := rd_call codeAt_SG_rodec s 0x1f78#21 0x1ff34c#21 hfC (by rw [hpc]; decide)
    (fun t ht => by rw [CodeAt.fetch_at codeAt_SG_rodecTail 0 0xb4cff06f#32 rfl t (by rw [ht]; decide)]; rfl) hsp h16 hleb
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
