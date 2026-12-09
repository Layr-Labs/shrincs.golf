import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# The table decoder of the sg image

The image carries a stream of 1705 bytes in place of the first 720 table words; the last 18 table words follow as they are, after 7 zero bytes.
Each word of the stream is a big-endian string of 7-bit groups whose last byte has bit 7 set. Read with `lb`, the last byte counts as
`group - 128`, so the accumulator ends as `D = groups - 128`. `D + 63` in `-65 .. -1` means "copy the word that many places back",
and for one place back "the previous word plus a constant"; otherwise `D + 63` is the word itself. The decoder expands the stream in
place into the table at `0xffe8f0`: word `d` is stored below the first stream byte of word `d + 1` (`inplace_all`).

The signer calls the decoder at startup, before it reads the search tables.

The stream format, the decoder and this proof are those of bal7hazar's entry 08116ff9 on the 2,790-byte line (`S2795/Machine/Rodec.lean`
there, as 166625bd carries it), with the constants of this image and with the last 18 table words kept out of the stream.
That file descends from the dword stage of the start-up decoder of b5e8e3c8 (`M167_2832/Machine/Rodec.lean`), which 7f3595f8 introduced
and whose 7-bit groups come from [pull request #620](https://github.com/Layr-Labs/shrincs.golf/pull/620) and [pull request #600](https://github.com/Layr-Labs/shrincs.golf/pull/600).
-/

namespace ShrincsGolfCandidate.S2769.Machine.RodecS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Stream data facts -/

/-- Stream offset of word `d` (`lebOff 720 = 1705`), in rows of 40 so that a lookup stays shallow. -/
def lebOffs : List (List Nat) := [
  [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 19, 23, 24, 29, 30, 34, 37, 39, 41, 45, 46, 51, 55, 59, 62, 64, 66, 67, 68, 73, 77, 81, 83, 85, 87, 91, 92, 97],
  [101, 105, 107, 109, 111, 112, 113, 118, 122, 126, 128, 130, 131, 135, 136, 141, 145, 149, 151, 153, 154, 158, 159, 163, 167, 171, 173, 174, 175, 179, 180, 190, 194, 195, 196, 197, 198, 199, 200, 201],
  [202, 204, 205, 206, 207, 208, 209, 210, 211, 214, 217, 219, 221, 225, 226, 231, 232, 236, 239, 241, 243, 247, 248, 253, 257, 261, 264, 266, 268, 269, 270, 275, 279, 283, 285, 287, 289, 293, 294, 299],
  [303, 307, 309, 311, 312, 316, 317, 322, 326, 330, 332, 334, 335, 339, 340, 345, 349, 353, 355, 357, 358, 359, 360, 365, 369, 373, 375, 377, 378, 379, 380, 384, 388, 392, 394, 395, 396, 400, 401, 411],
  [415, 417, 418, 419, 420, 421, 422, 423, 424, 427, 430, 432, 433, 437, 438, 443, 444, 447, 450, 452, 454, 458, 459, 464, 468, 472, 475, 477, 478, 479, 480, 485, 489, 493, 495, 497, 499, 503, 504, 509],
  [513, 517, 519, 521, 522, 523, 524, 529, 533, 537, 539, 541, 542, 546, 547, 552, 556, 560, 562, 564, 565, 566, 567, 571, 575, 579, 581, 582, 583, 587, 588, 598, 602, 603, 604, 605, 606, 607, 608, 609],
  [610, 612, 613, 614, 615, 616, 617, 618, 619, 622, 625, 627, 630, 640, 641, 646, 647, 650, 653, 655, 657, 661, 662, 667, 671, 675, 678, 680, 681, 685, 686, 691, 695, 699, 701, 703, 704, 708, 709, 714],
  [718, 722, 724, 726, 727, 731, 732, 737, 741, 745, 747, 749, 750, 754, 755, 760, 764, 768, 770, 772, 773, 774, 775, 779, 783, 787, 789, 790, 791, 795, 796, 806, 810, 811, 812, 813, 814, 815, 816, 817],
  [818, 819, 820, 821, 822, 823, 824, 825, 826, 829, 832, 834, 835, 839, 840, 845, 846, 849, 852, 854, 856, 860, 861, 865, 869, 872, 875, 877, 879, 883, 884, 894, 898, 902, 904, 905, 906, 910, 911, 913],
  [917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956],
  [957, 958, 959, 960, 961, 962, 963, 964, 965, 968, 971, 973, 975, 979, 980, 985, 986, 989, 992, 994, 996, 1000, 1001, 1006, 1010, 1013, 1016, 1018, 1020, 1024, 1025, 1029, 1033, 1037, 1039, 1041, 1042, 1046, 1047, 1057],
  [1061, 1065, 1067, 1068, 1069, 1073, 1074, 1076, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111],
  [1112, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1124, 1127, 1129, 1131, 1135, 1136, 1141, 1142, 1145, 1148, 1150, 1152, 1156, 1157, 1162, 1166, 1169, 1172, 1174, 1176, 1180, 1181, 1186, 1190, 1194, 1196, 1198, 1199, 1203, 1204, 1208],
  [1212, 1216, 1218, 1220, 1221, 1222, 1223, 1233, 1237, 1241, 1243, 1244, 1245, 1249, 1250, 1252, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279],
  [1280, 1281, 1283, 1284, 1285, 1286, 1288, 1291, 1294, 1299, 1308, 1315, 1325, 1328, 1329, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1339, 1342, 1345, 1350, 1360, 1367, 1377, 1380, 1382, 1384, 1385, 1386, 1387, 1388, 1389, 1390, 1392, 1395],
  [1398, 1403, 1413, 1420, 1430, 1431, 1432, 1434, 1435, 1436, 1438, 1439, 1440, 1441, 1442, 1443, 1446, 1447, 1448, 1449, 1450, 1451, 1453, 1455, 1456, 1465, 1474, 1479, 1484, 1488, 1496, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1507],
  [1508, 1509, 1511, 1513, 1515, 1517, 1518, 1519, 1521, 1523, 1532, 1541, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1570, 1579, 1581, 1582, 1583, 1592, 1594, 1595, 1596, 1605, 1606, 1607, 1608, 1609, 1610, 1611],
  [1612, 1621, 1623, 1624, 1625, 1634, 1636, 1637, 1638, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1659, 1661, 1662, 1663, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1687, 1693, 1694, 1695, 1696, 1700, 1701, 1702, 1703, 1704],
  [1705]]

def lebOff (d : Nat) : Nat := (lebOffs.getD (d / 40) []).getD (d % 40) 0


/-- How many words back word `d` is copied from; `0` for a literal, `1` for "the previous word plus the constant". -/
def cpDists : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 32, 12, 0, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 40, 41, 0, 0, 0, 0, 0, 0]]

def cpDist (d : Nat) : Nat := (cpDists.getD (d / 40) []).getD (d % 40) 0


theorem data_length : sgData.length = 1856 := by decide +kernel

/-- The stream sits at `0xfff8c0`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 1705, s.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) = sgData.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (sgData.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the decoder writes: the table. -/
abbrev decWord (d : Nat) : Word := sroWords.getD d 0

/-- `t2` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, and the literal, the copy or the previous dword plus `3 <<< 56`. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 1705 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 63#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 63#64 = decWord d
  else
    BitVec.ult (dwAcc d + 63#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 63#64) <<< 3) + BitVec.ofNat 64 (0xffe8f0 + 8 * d) = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d)) ∧
      (if cpDist d = 1 then
        ((dwAcc d + 63#64) <<< 3) + 8#64 = 0#64 ∧ decWord (d - cpDist d) + 0x300000000000000#64 = decWord d
      else
        ((dwAcc d + 63#64) <<< 3) + 8#64 ≠ 0#64 ∧ decWord (d - cpDist d) = decWord d))

theorem dwOk_c0 : ∀ e < 40, DwOk (0 + e) := by decide +kernel
theorem dwOk_c1 : ∀ e < 40, DwOk (40 + e) := by decide +kernel
theorem dwOk_c2 : ∀ e < 40, DwOk (80 + e) := by decide +kernel
theorem dwOk_c3 : ∀ e < 40, DwOk (120 + e) := by decide +kernel
theorem dwOk_c4 : ∀ e < 40, DwOk (160 + e) := by decide +kernel
theorem dwOk_c5 : ∀ e < 40, DwOk (200 + e) := by decide +kernel
theorem dwOk_c6 : ∀ e < 40, DwOk (240 + e) := by decide +kernel
theorem dwOk_c7 : ∀ e < 40, DwOk (280 + e) := by decide +kernel
theorem dwOk_c8 : ∀ e < 40, DwOk (320 + e) := by decide +kernel
theorem dwOk_c9 : ∀ e < 40, DwOk (360 + e) := by decide +kernel
theorem dwOk_c10 : ∀ e < 40, DwOk (400 + e) := by decide +kernel
theorem dwOk_c11 : ∀ e < 40, DwOk (440 + e) := by decide +kernel
theorem dwOk_c12 : ∀ e < 40, DwOk (480 + e) := by decide +kernel
theorem dwOk_c13 : ∀ e < 40, DwOk (520 + e) := by decide +kernel
theorem dwOk_c14 : ∀ e < 40, DwOk (560 + e) := by decide +kernel
theorem dwOk_c15 : ∀ e < 40, DwOk (600 + e) := by decide +kernel
theorem dwOk_c16 : ∀ e < 40, DwOk (640 + e) := by decide +kernel
theorem dwOk_c17 : ∀ e < 40, DwOk (680 + e) := by decide +kernel

theorem dwOk_all : ∀ d < 720, DwOk d := by
  intro d hd
  have key : ∀ (a n : Nat), (∀ e < n, DwOk (a + e)) → a ≤ d → d < a + n → DwOk d := by
    intro a n h h1 h2
    have h3 := h (d - a) (by omega)
    rwa [show a + (d - a) = d by omega] at h3
  by_cases h0 : d < 40
  · exact key 0 40 dwOk_c0 (by omega) (by omega)
  by_cases h1 : d < 80
  · exact key 40 40 dwOk_c1 (by omega) (by omega)
  by_cases h2 : d < 120
  · exact key 80 40 dwOk_c2 (by omega) (by omega)
  by_cases h3 : d < 160
  · exact key 120 40 dwOk_c3 (by omega) (by omega)
  by_cases h4 : d < 200
  · exact key 160 40 dwOk_c4 (by omega) (by omega)
  by_cases h5 : d < 240
  · exact key 200 40 dwOk_c5 (by omega) (by omega)
  by_cases h6 : d < 280
  · exact key 240 40 dwOk_c6 (by omega) (by omega)
  by_cases h7 : d < 320
  · exact key 280 40 dwOk_c7 (by omega) (by omega)
  by_cases h8 : d < 360
  · exact key 320 40 dwOk_c8 (by omega) (by omega)
  by_cases h9 : d < 400
  · exact key 360 40 dwOk_c9 (by omega) (by omega)
  by_cases h10 : d < 440
  · exact key 400 40 dwOk_c10 (by omega) (by omega)
  by_cases h11 : d < 480
  · exact key 440 40 dwOk_c11 (by omega) (by omega)
  by_cases h12 : d < 520
  · exact key 480 40 dwOk_c12 (by omega) (by omega)
  by_cases h13 : d < 560
  · exact key 520 40 dwOk_c13 (by omega) (by omega)
  by_cases h14 : d < 600
  · exact key 560 40 dwOk_c14 (by omega) (by omega)
  by_cases h15 : d < 640
  · exact key 600 40 dwOk_c15 (by omega) (by omega)
  by_cases h16 : d < 680
  · exact key 640 40 dwOk_c16 (by omega) (by omega)
  exact key 680 40 dwOk_c17 (by omega) (by omega)

/-- Dword `d` is stored below the first stream byte of dword `d + 1`. -/
theorem inplace_all : ∀ d < 719, 0xffe8f0 + 8 * d + 8 ≤ 0xfff8c0 + lebOff (d + 1) := by decide +kernel

theorem lebOff_155 : lebOff 720 = 1705 := by decide

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 6 else 5

def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + cpSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 720 = 13101 := by decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfff8c0 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfff8c0#64 sgData) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfff8c0#64 sgData (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfff8c0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff8c0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfff8c0) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

/-! ### `lb` from a register base -/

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

/-! ### `ld` from a register base -/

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


/-! ### The decoder words and their blocks -/

private def rdBlkP : List (BitVec 32) := (CODE_rodec_sg.drop 0).take 5
private def rdBlkD : List (BitVec 32) := (CODE_rodec_sg.drop 5).take 1
private def rdBlkB : List (BitVec 32) := (CODE_rodec_sg.drop 7).take 4
private def rdBlkT : List (BitVec 32) := (CODE_rodec_sg.drop 11).take 2
private def rdBlkC : List (BitVec 32) := (CODE_rodec_sg.drop 13).take 3
private def rdBlkE : List (BitVec 32) := (CODE_rodec_sg.drop 17).take 1
private def rdBlkA : List (BitVec 32) := (CODE_rodec_sg.drop 18).take 1
private def rdBlkW : List (BitVec 32) := (CODE_rodec_sg.drop 19).take 3
private def rdBlkX : List (BitVec 32) := (CODE_rodec_sg.drop 22).take 2

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 6
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 4
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 3

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x6, .x28, .x30] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x7] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x7] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x5] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x5, .x31] rdSymC.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x5] rdSymA.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x6] rdSymW.res.st.regs = true := rfl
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

/-- One stream byte: `lb t4, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (s : MachineState) (j : Nat) (hj : j < 1705) (hpc : s.pc = R + 24#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfff8c0 + j)) = sgData.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 44#64 else R + 24#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + (j + 1)) ∧
      t.getReg .x7 = accStep (s.getReg .x7) j ∧
      t.getReg .x29 = sbyte j ∧
      RegsPreserved [.x2, .x7, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x00010e83#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfff8c0 + j) := by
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
  have hs1_14 : s1.getReg .x29 = sbyte j := by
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
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x7 (by decide), hs1_14]
    rfl
  · rw [hregB .x29 (by decide), hs1_14]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (e : Nat) (he : e ≤ 1705) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 24#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) = sgData.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 44#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + e) ∧
        t.getReg .x7 = accFrom (s.getReg .x7) j (n + 1) ∧
        t.getReg .x29 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x7, .x29] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, ht14, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl,
      by rw [ht14, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 24#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', ht14, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht14,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- From the last byte to the store: `t0` is dword `d`, a literal (`2` steps), a copy (`7`) or the previous dword plus
`3 <<< 56` (`8`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 44#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha2 : s.getReg .x7 = dwAcc d) (ha4 : s.getReg .x29 = sbyte (lebOff (d + 1) - 1))
    (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 76#64 ∧ t.getReg .x5 = decWord d ∧ RegsPreserved [.x5, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_15 : s1.getReg .x5 = dwAcc d + 63#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 63#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 76#64 else R + 52#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 63#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, cpSteps, hcp]) (by simp [rdSymT.res, cpSteps, hcp]), hs1pc,
      by rw [hs1_15, hval.2],
      fun r hr => hregT r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)), hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hw⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 13 3 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x5, .x31] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 64#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_15 : s2.getReg .x5 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_15, hregT .x6 (by decide), ha1]
      rfl
    have hs2_31 : s2.getReg .x31 = ((dwAcc d + 63#64) <<< 3) + 8#64 := by
      rw [hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_15]
      rfl
    obtain ⟨s3, hst3, hs3pc, hs3_15, hs3r, hs3m⟩ := ld_step (A := 0xffe8f0 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x5 .x5 0#12)) by
        rw [CodeAt.fetch_at hcode 16 0x0002b283#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_15 (by omega) (by omega)
    have hs3pc' : s3.pc = R + BitVec.ofNat 64 (4 * 17) := by rw [hs3pc, hs2pc]; bv_omega
    have hs3_31 : s3.getReg .x31 = ((dwAcc d + 63#64) <<< 3) + 8#64 := by rw [hs3r .x31 (by decide), hs2_31]
    have hs3_5 : s3.getReg .x5 = decWord (d - cpDist d) := by rw [hs3_15, hmemC, hmemT, hwords _ (by omega)]
    -- `bne t6, zero, store`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 17 1 (by decide)) s3
      hs3pc' (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s4 := rdSymE.res.st.toState s3 (rdSymE.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs4
    have hregE : RegsPreserved [] s3 s4 := SymState.regsPreserved rdPresE s3 _
    have hmemE : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilE s3 _
    have hs4pc : s4.pc = if ((dwAcc d + 63#64) <<< 3) + 8#64 = 0#64 then R + 72#64 else R + 76#64 := by
      rw [hs4, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs3_31]
      by_cases hc : ((dwAcc d + 63#64) <<< 3) + 8#64 = 0#64
      · rw [if_pos hc]; simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
      · rw [if_neg hc, if_pos (bne_iff_ne.mpr hc)]; bv_omega
    have hs4_5 : s4.getReg .x5 = decWord (d - cpDist d) := by rw [hregE .x5 (by decide), hs3_5]
    by_cases hc1 : cpDist d = 1
    · rw [if_pos hc1] at hw
      obtain ⟨hz, hw⟩ := hw
      rw [if_pos hz] at hs4pc
      -- `add t0, t0, t5`
      have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 18 1 (by decide)) s4
        (by rw [hs4pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
      set s5 := rdSymA.res.st.toState s4 (rdSymA.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs5
      have hregA : RegsPreserved [.x5] s4 s5 := SymState.regsPreserved rdPresA s4 _
      have hmemA : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilA s4 _
      have hs4_30 : s4.getReg .x30 = 0x300000000000000#64 := by
        rw [hregE .x30 (by decide), hs3r .x30 (by decide), hregC .x30 (by decide), hregT .x30 (by decide), ha5]
      refine ⟨s5, Steps.of_eq ((((hstT.trans hstC).trans hst3).trans hstE).trans hstA)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, rdSymA.res, cpSteps, hc1]), ?_, ?_, ?_, ?_⟩
      · rw [hs5, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
      · rw [hs5, SymState.toState_getReg]
        simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs4_5, hs4_30]
        exact hw
      · intro r hr
        have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
        rw [hregA r (by simpa using h5), hregE r (by simp), hs3r r h5, hregC r hr, hregT r (by simpa using h5)]
      · intro a; rw [hmemA, hmemE, hs3m, hmemC, hmemT]
    · rw [if_neg hc1] at hw
      obtain ⟨hnz, hw⟩ := hw
      rw [if_neg hnz] at hs4pc
      refine ⟨s4, Steps.of_eq (((hstT.trans hstC).trans hst3).trans hstE)
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1])
        (by simp [rdSymT.res, rdSymC.res, rdSymE.res, cpSteps, hcp, hc1]), hs4pc, ?_, ?_, ?_⟩
      · rw [hs4_5, hw]
      · intro r hr
        have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
        rw [hregE r (by simp), hs3r r h5, hregC r hr, hregT r (by simpa using h5)]
      · intro a; rw [hmemE, hs3m, hmemC, hmemT]

/-- One dword: `li t2, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + lebOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha3 : s.getReg .x28 = BitVec.ofNat 64 0xffff70) (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 1705 →
      s.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) = sgData.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 720 then R + 20#64 else R + 88#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + lebOff (d + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) ∧
      t.getReg .x7 = dwAcc d ∧ t.getReg .x5 = decWord d ∧
      t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x31] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _⟩ := dwOk_all d hd
  -- `li t2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 5 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 24#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x7 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x7] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hs2_14, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_12
  have hs2_11 : s2.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
    rw [hregB .x6 (by decide), hregD .x6 (by decide), ha1]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_15, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_11 hs2_12 hs2_14
    (by rw [hregB .x30 (by decide), hregD .x30 (by decide), ha5])
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_11 : s3.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by rw [hregV .x6 (by decide), hs2_11]
  have hs3_13 : s3.getReg .x28 = BitVec.ofNat 64 0xffff70 := by
    rw [hregV .x28 (by decide), hregB .x28 (by decide), hregD .x28 (by decide), ha3]
  -- `[sd t0, 0(t1); addi t1, t1, 8; bltu t1, t3, rodec_dw]`
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 19 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x6] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_11, hs3_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xffe8f0 + 8 * d + 8)) (BitVec.ofNat 64 0xffff70) =
        decide (d + 1 < 720) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 720
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hregV .x2 (by decide), hs2_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_11, bv_ofNat_add]
    congr 1
  · rw [hregW .x7 (by decide), hregV .x7 (by decide), hs2_12]; rfl
  · rw [hregW .x5 (by decide), hs3_15]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ↓reduceIte, hs3_15]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x6, .x7, .x29, .x5, .x31]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x6, .x7, .x29, .x5, .x31]) (by decide) (by decide)).trans hregW (by decide) (by decide)


private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 720) (hk' : k < 720) :
    BitVec.ofNat 64 (0xffe8f0 + 8 * k) ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes above it alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 720)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 1705)
    (hlo : 0xffe8f0 + 8 * d + 8 ≤ 0xfff8c0 + i) :
    t.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) = s.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 719`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg) :
    ∀ n d (s : MachineState), d + n = 719 → s.pc = R + 20#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + lebOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) →
      s.getReg .x28 = BitVec.ofNat 64 0xffff70 → s.getReg .x30 = 0x300000000000000#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 1705 →
        s.getByte (BitVec.ofNat 64 (0xfff8c0 + i)) = sgData.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 88#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfff8c0 + 1705) ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * 720) ∧
        (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x31] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hwords hbytes
    obtain rfl : d = 719 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, _, _, htw, htm, hreg⟩ := rd_dword hcode 719 (by decide) s hpc hsp ha1 ha3 ha5
      hwords hbytes
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, lebOff_155], ht11, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 719
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    have hin := inplace_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, _, _, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3 ha5
      hwords hbytes
    have ht1pc' : t1.pc = R + 20#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht11, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (by rw [hreg1 .x28 (by decide), ha3]) (by rw [hreg1 .x30 (by decide), ha5])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h2 (by omega)]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht11, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### The whole decoder -/

/-- The decoder from its entry `R` to the instruction after its last one, at `R + 96` (`13108` steps): `sp` is the address of the table,
the first 720 table words are there, the rest of memory is as it was, and only `sp` and `t0` to `t6` are written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfff8c0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 13108 13108 t ∧ t.pc = R + 96#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xffe8f0 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s t := by
  -- `addi t3, sp, 1712`, `t1 = 0xffe8f0` with `lui` and `addi`, the constant in `t5`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 5 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 20#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x6, .x28, .x30] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 0xffff70 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_30 : s1.getReg .x30 = 0x300000000000000#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval]
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, _, hs2_6, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 719 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_6 hs1_28 hs1_30 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  -- `sp = 0xffe8f0` with `lui` and `addi`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 22 2 (by decide)) s2
    hs2pc (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s2 (rdSymX.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s2 t := SymState.regsPreserved rdPresX s2 _
  have hmemX : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilX s2 _
  refine ⟨t, Steps.of_eq ((hstP.trans hstL).trans hstX)
    (by rw [dwStepsFrom_all]; rfl) (by rw [dwStepsFrom_all]; rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs2_6]
  · exact fun k hk => (hmemX _).trans (hs2w k hk)
  · intro a ha
    rw [hmemX, hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31])
      (RegsPreserved.trans (c := [.x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]) hregP hregL (by decide) (by decide))
      hregX (by decide) (by decide)

theorem readBuffer_of_mem {s t : MachineState} (b n : Nat) (hb : b + n + 8 < 2 ^ 64)
    (h : ∀ a : Word, a.toNat < b + n → t.getMem a = s.getMem a) : readBuffer t b n = readBuffer s b n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD _ _ _ _ hi, readBuffer_getLsbD _ _ _ _ hi]
  unfold MachineState.getByte
  rw [h _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]

/-! ### The decoder in the sign image -/

/-! ### The decoder in the image -/

shrincs_block tailSym := symRun {} CODE_rodec_sg_tail SG_PC_rodec_tail 10

/-- The decoder as the program runs it, with the instructions after it. -/
theorem sg_run (s : MachineState) (hpc : s.pc = SG_PC_rodec) (hsp : s.getReg .x2 = 0xfff8c0#64) (hleb : LebAt s) :
    ∃ t, Steps signImage s 13110 13110 t ∧ t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xffe8f0 ∧
      t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r, r ∉ [Reg.x2, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] → t.getReg r = s.getReg r) := by
  obtain ⟨t, h1, hp, h2, hw, hm, hr⟩ := rd_run codeAt_SG_rodec s hpc hsp hleb
  have h3 := symRun_sound tailSym codeAt_SG_rodec_tail t (hp.trans (by decide)) trivial
  have mT : ∀ a, (tailSym.res.toState t).getMem a = t.getMem a := fun _ => rfl
  refine ⟨_, Steps.of_eq (h1.trans h3) (by simp [tailSym.res]) (by simp [tailSym.res]), rfl, h2, rfl, fun k hk => (mT _).trans (hw k hk),
    fun a ha => (mT a).trans (hm a ha), fun r hr' => ?_⟩
  have e : (tailSym.res.toState t).getReg r = t.getReg r := by
    revert hr'; cases r <;> intro hr' <;> first | rfl | (exact absurd (by simp) hr')
  exact e.trans (hr r (fun h => hr' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)))

end ShrincsGolfCandidate.S2769.Machine.RodecS
