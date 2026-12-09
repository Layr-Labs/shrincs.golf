import ShrincsGolfCandidate.Match.Machine.NibbleTail
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# The table decoder of the sign image

The image carries a stream of 1128 bytes in place of the first 720 table words; the first code has 13 additional zero groups, and the last 18 table words use four bits per width.
Each code of the stream is a big-endian string of 7-bit groups whose last byte has bit 7 set. Read with `lb`, the last byte counts as
`group - 128`, so the accumulator ends as `D = groups - 128`, and `c = D + 16` is the code:

* `c ≥ 0` (as an unsigned number below the last byte): the word is `c`;
* `-96 ≤ c ≤ -1`: a copy, from `k = c + 96 + 1` places back. For `k = 1` the word is "the previous word plus a constant"; for
  `2 ≤ k < 80` it is word `d - k`; for `k ≥ 80` it is a row prediction, word `d - k` minus word `d - k - 8` plus word `d - 8`.
  The search tables are rows of 8 words and 80 words is one table, so a row that differs from the row above it as the same row
  of the table before does costs one byte per word, or two bytes per row with a repeat prefix;
* `c < -96`: a repeat prefix. The next code gives the next `-c - 96` words, not one: the decoder keeps the end of the run in `a7` and
  goes through the code again, from its accumulator, for each word of the run. A run of equal words, of zeros, of copies from the
  same distance (a row that two search tables share) or of steps by the constant costs one byte more than one such word.

The decoder expands the stream in place into the table at `0xffe8f0`: word `d` is stored below the first stream byte that is still
unread after its code (`inplace_all`).

Where it runs is the design of matejbester's entries 8b411e8e and fa16be2e (a tree first filed as 46c63cf3): `sg_start` calls `ht_tree` at word 9 with
`a6 = 0xfff070`; that call goes to the decoder, which takes the table address from `a6` (`addi t1, a6, -1920` at the start,
`addi sp, a6, -1920` at the end) and ends with a jump to `ht_tree`. `rd_call`, `sg_rodec` and `tabs_of_dec` at the end of this file are
those of 8b411e8e, which fa16be2e keeps, restated for this decoder; `sp`, `ra`, `s0`, `a7` and `t0` to `t6` change. This file replaces
`SgDec.lean` of fa16be2e, the direct base of this tree; that file proves the repeat-prefix decoder which its authors wrote from the note of
our entry ab5ce882.

The stream format with the repeat prefix and the proof of the loop are those of our entry ab5ce882 (`SgDec.lean` there; written as
`RodecS.lean` on the line of our e0111d9b and first filed in 9982531f, since withdrawn), with `a7` in place of `a5`, which holds an
argument of `ht_tree` here. The stream of 7-bit groups, the literal, copy and "plus a
constant" codes, the in-place expansion and the shape of the proof are those of bal7hazar's entry 08116ff9 on the 2,790-byte line
(`S2795/Machine/Rodec.lean` there, as 166625bd carries it). That file descends from the dword stage of the start-up decoder of b5e8e3c8
(`M167_2832/Machine/Rodec.lean`), which 7f3595f8 introduced and whose 7-bit groups come from pull requests #620 and #600. The repeat
prefix is three instructions: `sub a7, t1, t6` before the loop head, `bltz t6` after the code is scaled, `bltu t1, a7` after the store.
The row prediction is six more: `addi t6, t6, -632`, `bltz t6`, two loads, `sub` and `add`; the source address stays in `s0` for the
second load (`a6` cannot hold it here, it is an argument of `ht_tree`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


/-! ### Stream data facts -/

/-- Stream offset of the first byte of the code that gives word `d`, in rows of 40 so that a lookup stays shallow. -/
def cdBegs : List (List Nat) := [
  [0, 15, 16, 17, 19, 19, 19, 19, 20, 23, 26, 28, 30, 34, 35, 40, 41, 45, 48, 50, 52, 56, 57, 62, 66, 70, 73, 75, 76, 77, 78, 83, 87, 91, 93, 95, 96, 100, 101, 106],
  [110, 114, 116, 118, 119, 120, 121, 126, 130, 134, 136, 138, 140, 144, 145, 150, 154, 158, 160, 162, 163, 167, 168, 172, 176, 180, 182, 183, 184, 188, 189, 199, 204, 204, 204, 204, 204, 204, 204, 204],
  [205, 207, 208, 209, 211, 211, 211, 211, 212, 215, 218, 221, 221, 221, 222, 227, 228, 232, 235, 238, 238, 238, 238, 238, 239, 243, 246, 249, 249, 249, 249, 249, 250, 254, 256, 259, 259, 259, 259, 259],
  [260, 264, 266, 268, 269, 270, 271, 272, 273, 277, 279, 281, 282, 283, 284, 285, 286, 290, 292, 295, 295, 295, 296, 297, 298, 302, 304, 306, 307, 308, 309, 310, 311, 315, 317, 318, 319, 323, 324, 334],
  [338, 340, 341, 342, 344, 344, 344, 344, 345, 348, 351, 353, 354, 364, 366, 371, 372, 375, 378, 380, 381, 385, 386, 387, 391, 395, 398, 401, 401, 401, 401, 401, 402, 406, 408, 411, 411, 411, 411, 411],
  [412, 416, 418, 421, 421, 421, 422, 423, 424, 428, 430, 432, 433, 434, 435, 436, 437, 441, 443, 446, 446, 446, 446, 446, 447, 451, 453, 454, 455, 459, 460, 461, 463, 463, 463, 463, 463, 463, 463, 463],
  [464, 466, 468, 468, 468, 468, 468, 468, 469, 472, 475, 477, 480, 481, 482, 488, 488, 488, 489, 491, 494, 494, 494, 494, 494, 494, 495, 497, 499, 499, 499, 499, 499, 499, 500, 502, 505, 505, 505, 505],
  [505, 505, 506, 508, 510, 510, 510, 510, 510, 510, 511, 513, 515, 515, 515, 515, 515, 515, 516, 518, 520, 520, 520, 520, 520, 520, 521, 523, 523, 523, 523, 523, 525, 525, 525, 525, 525, 525, 525, 525],
  [526, 528, 530, 531, 533, 533, 533, 533, 534, 537, 540, 542, 543, 547, 548, 553, 554, 557, 560, 562, 564, 568, 569, 570, 574, 577, 580, 582, 584, 588, 589, 590, 591, 595, 597, 598, 599, 603, 604, 606],
  [611, 611, 611, 611, 611, 611, 611, 611, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 613, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615],
  [616, 619, 619, 619, 619, 619, 619, 619, 620, 624, 624, 624, 624, 624, 625, 631, 631, 631, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 634, 636, 637, 638, 639, 649],
  [650, 654, 656, 657, 658, 659, 660, 662, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669],
  [670, 673, 673, 673, 673, 673, 673, 673, 674, 678, 678, 678, 678, 678, 679, 685, 685, 685, 685, 685, 685, 685, 685, 685, 685, 685, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687],
  [687, 687, 688, 690, 691, 692, 693, 703, 704, 708, 710, 711, 712, 716, 717, 719, 724, 724, 724, 724, 724, 724, 724, 724, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726],
  [727, 728, 730, 731, 733, 735, 737, 740, 743, 748, 757, 764, 774, 777, 778, 780, 781, 782, 783, 784, 786, 788, 790, 793, 796, 801, 811, 818, 828, 831, 833, 836, 836, 836, 837, 839, 840, 841, 843, 846],
  [849, 854, 864, 871, 881, 882, 883, 885, 886, 887, 889, 892, 892, 892, 892, 893, 897, 897, 897, 897, 897, 898, 900, 902, 903, 912, 921, 926, 931, 935, 943, 946, 948, 948, 948, 948, 950, 950, 950, 951],
  [952, 954, 956, 958, 960, 962, 963, 964, 966, 968, 977, 986, 996, 996, 996, 996, 996, 996, 996, 996, 996, 996, 996, 997, 1006, 1015, 1017, 1018, 1019, 1028, 1030, 1031, 1032, 1041, 1042, 1043, 1044, 1046, 1046, 1046],
  [1047, 1056, 1058, 1059, 1060, 1069, 1071, 1072, 1073, 1078, 1080, 1080, 1080, 1080, 1080, 1080, 1081, 1090, 1092, 1093, 1094, 1102, 1102, 1102, 1102, 1102, 1102, 1102, 1103, 1104, 1113, 1119, 1120, 1121, 1122, 1127, 1127, 1127, 1127, 1127]]

def cdBeg (d : Nat) : Nat := (cdBegs.getD (d / 40) []).getD (d % 40) 0

/-- Stream offset after the code that gives word `d`. -/
def cdEnds : List (List Nat) := [
  [15, 16, 17, 18, 20, 20, 20, 20, 23, 26, 28, 30, 34, 35, 40, 41, 45, 48, 50, 52, 56, 57, 62, 66, 70, 73, 75, 76, 77, 78, 83, 87, 91, 93, 95, 96, 100, 101, 106, 110],
  [114, 116, 118, 119, 120, 121, 126, 130, 134, 136, 138, 140, 144, 145, 150, 154, 158, 160, 162, 163, 167, 168, 172, 176, 180, 182, 183, 184, 188, 189, 199, 203, 205, 205, 205, 205, 205, 205, 205, 205],
  [207, 208, 209, 210, 212, 212, 212, 212, 215, 218, 220, 222, 222, 222, 227, 228, 232, 235, 237, 239, 239, 239, 239, 239, 243, 246, 248, 250, 250, 250, 250, 250, 254, 256, 258, 260, 260, 260, 260, 260],
  [264, 266, 268, 269, 270, 271, 272, 273, 277, 279, 281, 282, 283, 284, 285, 286, 290, 292, 294, 296, 296, 296, 297, 298, 302, 304, 306, 307, 308, 309, 310, 311, 315, 317, 318, 319, 323, 324, 334, 338],
  [340, 341, 342, 343, 345, 345, 345, 345, 348, 351, 353, 354, 364, 366, 371, 372, 375, 378, 380, 381, 385, 386, 387, 391, 395, 398, 400, 402, 402, 402, 402, 402, 406, 408, 410, 412, 412, 412, 412, 412],
  [416, 418, 420, 422, 422, 422, 423, 424, 428, 430, 432, 433, 434, 435, 436, 437, 441, 443, 445, 447, 447, 447, 447, 447, 451, 453, 454, 455, 459, 460, 461, 462, 464, 464, 464, 464, 464, 464, 464, 464],
  [466, 467, 469, 469, 469, 469, 469, 469, 472, 475, 477, 480, 481, 482, 487, 489, 489, 489, 491, 493, 495, 495, 495, 495, 495, 495, 497, 498, 500, 500, 500, 500, 500, 500, 502, 504, 506, 506, 506, 506],
  [506, 506, 508, 509, 511, 511, 511, 511, 511, 511, 513, 514, 516, 516, 516, 516, 516, 516, 518, 519, 521, 521, 521, 521, 521, 521, 522, 524, 524, 524, 524, 524, 526, 526, 526, 526, 526, 526, 526, 526],
  [528, 530, 531, 532, 534, 534, 534, 534, 537, 540, 542, 543, 547, 548, 553, 554, 557, 560, 562, 564, 568, 569, 570, 574, 577, 580, 582, 584, 588, 589, 590, 591, 595, 597, 598, 599, 603, 604, 606, 610],
  [612, 612, 612, 612, 612, 612, 612, 612, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 614, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616],
  [618, 620, 620, 620, 620, 620, 620, 620, 623, 625, 625, 625, 625, 625, 630, 632, 632, 632, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 636, 637, 638, 639, 649, 650],
  [654, 656, 657, 658, 659, 660, 662, 666, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 668, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670],
  [672, 674, 674, 674, 674, 674, 674, 674, 677, 679, 679, 679, 679, 679, 684, 686, 686, 686, 686, 686, 686, 686, 686, 686, 686, 686, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688],
  [688, 688, 690, 691, 692, 693, 703, 704, 708, 710, 711, 712, 716, 717, 719, 723, 725, 725, 725, 725, 725, 725, 725, 725, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727],
  [728, 730, 731, 733, 735, 737, 740, 743, 748, 757, 764, 774, 777, 778, 780, 781, 782, 783, 784, 786, 788, 790, 793, 796, 801, 811, 818, 828, 831, 833, 835, 837, 837, 837, 839, 840, 841, 843, 846, 849],
  [854, 864, 871, 881, 882, 883, 885, 886, 887, 889, 891, 893, 893, 893, 893, 896, 898, 898, 898, 898, 898, 900, 902, 903, 912, 921, 926, 931, 935, 943, 946, 947, 949, 949, 949, 949, 951, 951, 951, 952],
  [954, 956, 958, 960, 962, 963, 964, 966, 968, 977, 986, 995, 997, 997, 997, 997, 997, 997, 997, 997, 997, 997, 997, 1006, 1015, 1017, 1018, 1019, 1028, 1030, 1031, 1032, 1041, 1042, 1043, 1044, 1045, 1047, 1047, 1047],
  [1056, 1058, 1059, 1060, 1069, 1071, 1072, 1073, 1078, 1079, 1081, 1081, 1081, 1081, 1081, 1081, 1090, 1092, 1093, 1094, 1101, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1104, 1113, 1119, 1120, 1121, 1122, 1126, 1128, 1128, 1128, 1128, 1128]]

def cdEnd (d : Nat) : Nat := (cdEnds.getD (d / 40) []).getD (d % 40) 0

/-- How many words back word `d` is copied from; `0` for a literal, `1` for "the previous word plus the constant", `80` or more for a row prediction. -/
def cpDists : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0],
  [0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 80, 80, 0, 3, 0, 0, 0, 80, 80, 80, 80, 80, 0, 0, 0, 80, 80, 80, 80, 80, 0, 0, 0, 80, 80, 80, 80, 80],
  [0, 0, 0, 72, 93, 0, 80, 80, 0, 0, 0, 0, 85, 0, 80, 88, 0, 0, 0, 96, 96, 96, 80, 96, 0, 0, 0, 0, 5, 0, 80, 80, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 3, 0, 0, 0, 72, 0, 0, 80, 0, 0, 0, 0, 80, 80, 80, 80, 80, 0, 0, 0, 80, 80, 80, 80, 80],
  [0, 0, 0, 96, 96, 96, 80, 80, 0, 0, 0, 0, 96, 0, 80, 96, 0, 0, 0, 80, 80, 80, 80, 80, 0, 0, 0, 0, 0, 0, 80, 80, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77, 80, 0, 80, 80, 80, 0, 0, 80, 80, 80, 80, 80, 80, 0, 64, 80, 80, 80, 80, 80, 80, 0, 0, 80, 80, 80, 80],
  [80, 80, 0, 0, 80, 80, 80, 80, 80, 80, 0, 0, 80, 80, 80, 80, 80, 80, 0, 0, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 80, 80, 0, 0, 33, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 0, 0, 80, 0, 0, 80],
  [0, 0, 41, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 80, 80, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 0, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80],
  [80, 80, 0, 0, 5, 0, 0, 80, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 0, 32, 32, 0, 0, 0],
  [0, 0, 0, 0, 32, 12, 0, 0, 0, 0, 0, 32, 32, 32, 32, 0, 32, 32, 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, 40, 0, 0, 0, 40, 41, 0, 12, 12, 12, 12, 12]]

def cpDist (d : Nat) : Nat := (cpDists.getD (d / 40) []).getD (d % 40) 0

/-- `0`: the code of word `d` is read for it; `1`: so, after a repeat prefix; `2`: word `d` uses the code of the word before. -/
def modes : List (List Nat) := [
  [0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2],
  [0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 1, 2, 2, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 1, 2, 2, 2, 2],
  [0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2],
  [0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2],
  [2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2],
  [0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 1, 2, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 0, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 1, 2, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2]]

def mode (d : Nat) : Nat := (modes.getD (d / 40) []).getD (d % 40) 0

/-- The end of the current run (`a7`) when word `d` is stored. -/
def reVs : List (List Nat) := [
  [16771309, 16771309, 16771309, 16771309, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376],
  [16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771376, 16771952, 16771952, 16771952, 16771952, 16771952, 16771952, 16771952, 16771952],
  [16771952, 16771952, 16771952, 16771952, 16772016, 16772016, 16772016, 16772016, 16772016, 16772016, 16772016, 16772064, 16772064, 16772064, 16772064, 16772064, 16772064, 16772064, 16772064, 16772144, 16772144, 16772144, 16772144, 16772144, 16772144, 16772144, 16772144, 16772208, 16772208, 16772208, 16772208, 16772208, 16772208, 16772208, 16772208, 16772272, 16772272, 16772272, 16772272, 16772272],
  [16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772272, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448, 16772448],
  [16772448, 16772448, 16772448, 16772448, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772656, 16772848, 16772848, 16772848, 16772848, 16772848, 16772848, 16772848, 16772848, 16772912, 16772912, 16772912, 16772912, 16772912],
  [16772912, 16772912, 16772912, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16772960, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773104, 16773232, 16773232, 16773232, 16773232, 16773232, 16773232, 16773232, 16773232],
  [16773232, 16773232, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773296, 16773376, 16773376, 16773376, 16773376, 16773376, 16773440, 16773440, 16773440, 16773440, 16773440, 16773440, 16773440, 16773440, 16773504, 16773504, 16773504, 16773504, 16773504, 16773504, 16773504, 16773504, 16773568, 16773568, 16773568, 16773568],
  [16773568, 16773568, 16773568, 16773568, 16773632, 16773632, 16773632, 16773632, 16773632, 16773632, 16773632, 16773632, 16773696, 16773696, 16773696, 16773696, 16773696, 16773696, 16773696, 16773696, 16773760, 16773760, 16773760, 16773760, 16773760, 16773760, 16773760, 16773808, 16773808, 16773808, 16773808, 16773808, 16773872, 16773872, 16773872, 16773872, 16773872, 16773872, 16773872, 16773872],
  [16773872, 16773872, 16773872, 16773872, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936, 16773936],
  [16774256, 16774256, 16774256, 16774256, 16774256, 16774256, 16774256, 16774256, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774384, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512, 16774512],
  [16774512, 16774576, 16774576, 16774576, 16774576, 16774576, 16774576, 16774576, 16774576, 16774624, 16774624, 16774624, 16774624, 16774624, 16774624, 16774656, 16774656, 16774656, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784],
  [16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16774784, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775024, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152, 16775152],
  [16775152, 16775216, 16775216, 16775216, 16775216, 16775216, 16775216, 16775216, 16775216, 16775264, 16775264, 16775264, 16775264, 16775264, 16775264, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775360, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488],
  [16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775488, 16775664, 16775664, 16775664, 16775664, 16775664, 16775664, 16775664, 16775664, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792],
  [16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16775792, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064],
  [16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776064, 16776232, 16776232, 16776232, 16776232, 16776232, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776280, 16776400, 16776400, 16776400, 16776400, 16776424, 16776424, 16776424, 16776424],
  [16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776424, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776616, 16776752, 16776752, 16776752],
  [16776752, 16776752, 16776752, 16776752, 16776752, 16776752, 16776752, 16776752, 16776752, 16776752, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776880, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16776976, 16777072, 16777072, 16777072, 16777072, 16777072]]

def reV (d : Nat) : Nat := (reVs.getD (d / 40) []).getD (d % 40) 0

theorem data_length : slebBytes.length = 1200 := by decide +kernel

/-- The stream sits at `0xfffb50`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 1200, s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8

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

/-- `t2` after the bytes of the code of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (cdBeg d) (cdEnd d - cdBeg d)

/-- Stream offset when dword `d` starts: the end of the code of the dword before. -/
def strOff (d : Nat) : Nat := if d = 0 then 0 else cdEnd (d - 1)

/-- `a7` when dword `d` starts. -/
def reIn (d : Nat) : Nat := if d = 0 then 16771309 else reV (d - 1)

/-- Dword `d`: the last-byte marks of its code; the literal, the copy, the row prediction or the previous dword plus `3 <<< 56`; how it
starts (in a run, after a repeat prefix, or alone); whether the next dword is in its run; bounds. -/
abbrev DwOk (d : Nat) : Prop :=
  cdBeg d < cdEnd d ∧ cdEnd d ≤ 1128 ∧
  (∀ j ∈ List.range' (cdBeg d) (cdEnd d - cdBeg d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (cdEnd d - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 16#64) (sbyte (cdEnd d - 1)) = true ∧ dwAcc d + 16#64 = decWord d
  else
    BitVec.ult (dwAcc d + 16#64) (sbyte (cdEnd d - 1)) = false ∧ cpDist d ≤ d ∧
      BitVec.slt (((dwAcc d + 16#64) <<< 3) + 768#64) 0#64 = false ∧
      BitVec.ofNat 64 (0xffe8f0 + 8 * d) - (((dwAcc d + 16#64) <<< 3) + 768#64) = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) ∧
      (if cpDist d = 1 then
        ((dwAcc d + 16#64) <<< 3) + 768#64 = 0#64 ∧ BitVec.slt (((dwAcc d + 16#64) <<< 3) + 768#64 + 0xfffffffffffffd88#64) 0#64 = true ∧ decWord (d - cpDist d) + 0x300000000000000#64 = decWord d
      else
        ((dwAcc d + 16#64) <<< 3) + 768#64 ≠ 0#64 ∧
        (if cpDist d < 80 then
          BitVec.slt (((dwAcc d + 16#64) <<< 3) + 768#64 + 0xfffffffffffffd88#64) 0#64 = true ∧ decWord (d - cpDist d) = decWord d
        else
          BitVec.slt (((dwAcc d + 16#64) <<< 3) + 768#64 + 0xfffffffffffffd88#64) 0#64 = false ∧ cpDist d + 8 ≤ d ∧
            decWord (d - cpDist d) - decWord (d - cpDist d - 8) + decWord (d - 8) = decWord d))) ∧
  (if mode d = 2 then 0 < d ∧ cdBeg d = cdBeg (d - 1) ∧ cdEnd d = cdEnd (d - 1) ∧ reV d = reIn d
   else if mode d = 1 then
    cdBeg d = strOff d + 1 ∧ BitVec.slt (sbyte (strOff d)) 0#64 = true ∧
      BitVec.ult (accStep 0#64 (strOff d) + 16#64) (sbyte (strOff d)) = false ∧
      BitVec.slt (((accStep 0#64 (strOff d) + 16#64) <<< 3) + 768#64) 0#64 = true ∧
      BitVec.ofNat 64 (0xffe8f0 + 8 * d) - (((accStep 0#64 (strOff d) + 16#64) <<< 3) + 768#64) = BitVec.ofNat 64 (reV d)
   else cdBeg d = strOff d ∧ reV d = reIn d) ∧
  (0xffe8f0 + 8 * d + 8 < reV d ↔ (d + 1 < 720 ∧ mode (d + 1) = 2)) ∧
  reV d ≤ 0xffff70 ∧ strOff d ≤ cdEnd d

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8192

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

/-- Dword `d` is stored below the first stream byte that is unread after its code. -/
theorem inplace_all : ∀ d < 719, 0xffe8f0 + 8 * d + 8 ≤ 0xfffb50 + cdEnd d := by decide +kernel

theorem cdEnd_last : cdEnd 719 = 1128 := by decide

theorem mode_first : mode 0 ≠ 2 := by decide

/-- Steps for dword `d`: its bytes (after a repeat prefix, `12` steps, if it has one), its value, the store; and for dwords `d .. d + n - 1`. -/
def cpSteps (d : Nat) : Nat := if cpDist d = 0 then 0 else if cpDist d = 1 then 9 else if cpDist d < 80 then 8 else 12

def hdSteps (d : Nat) : Nat := if mode d = 2 then 0 else (if mode d = 1 then 12 else 0) + 1 + 5 * (cdEnd d - cdBeg d)

def wSteps (d : Nat) : Nat := if 0xffe8f0 + 8 * d + 8 < reV d then 3 else 4

def dwSteps (d : Nat) : Nat := hdSteps d + (2 + cpSteps d) + wSteps d

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 720 = 13169 := by decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffb50 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffb50#64 slebBytes) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfffb50#64 slebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffb50#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffb50 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffb50) :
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

/-! ### `ld` from 8, 72 and 64 bytes below a register -/

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0xff8#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 (A + 8)) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0xff8#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0xff8#12 = 0xfffffffffffffff8#64 from rfl]
    bv_omega
  have hv : accessValid (s.getReg rs1 + signExtend12 0xff8#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0xff8#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0xff8#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0xff8#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ld_step72 {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0xfb8#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 (A + 72)) (hlt : A + 72 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0xfb8#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0xfb8#12 = 0xffffffffffffffb8#64 from rfl]
    bv_omega
  have hv : accessValid (s.getReg rs1 + signExtend12 0xfb8#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0xfb8#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0xfb8#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0xfb8#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ld_step64 {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0xfc0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 (A + 64)) (hlt : A + 64 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0xfc0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0xfc0#12 = 0xffffffffffffffc0#64 from rfl]
    bv_omega
  have hv : accessValid (s.getReg rs1 + signExtend12 0xfc0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0xfc0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0xfc0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0xfc0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]


/-! ### The decoder words and their blocks -/

private def rdBlkP : List (BitVec 32) := (CODE_rodec_sg.drop 0).take 5
private def rdBlkR : List (BitVec 32) := (CODE_rodec_sg.drop 4).take 1
private def rdBlkD : List (BitVec 32) := (CODE_rodec_sg.drop 5).take 1
private def rdBlkB : List (BitVec 32) := (CODE_rodec_sg.drop 7).take 4
private def rdBlkT : List (BitVec 32) := (CODE_rodec_sg.drop 11).take 2
private def rdBlkC : List (BitVec 32) := (CODE_rodec_sg.drop 13).take 2
private def rdBlkN : List (BitVec 32) := (CODE_rodec_sg.drop 15).take 1
private def rdBlkS : List (BitVec 32) := (CODE_rodec_sg.drop 16).take 1
private def rdBlkE : List (BitVec 32) := (CODE_rodec_sg.drop 18).take 1
private def rdBlkA : List (BitVec 32) := (CODE_rodec_sg.drop 19).take 1
private def rdBlkQ : List (BitVec 32) := (CODE_rodec_sg.drop 20).take 2
private def rdBlkU : List (BitVec 32) := (CODE_rodec_sg.drop 23).take 1
private def rdBlkY : List (BitVec 32) := (CODE_rodec_sg.drop 25).take 1
private def rdBlkW : List (BitVec 32) := (CODE_rodec_sg.drop 26).take 3
private def rdBlkV : List (BitVec 32) := (CODE_rodec_sg.drop 29).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 6
shrincs_block rdSymR := symRun {} rdBlkR 0x1000#64 2
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymN := symRun {} rdBlkN 0x1000#64 2
shrincs_block rdSymS := symRun {} rdBlkS 0x1000#64 2
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 2
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 2
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 3
shrincs_block rdSymU := symRun {} rdBlkU 0x1000#64 2
shrincs_block rdSymY := symRun {} rdBlkY 0x1000#64 2
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymV := symRun {} rdBlkV 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepR : allPcIndep rdBlkR = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepN : allPcIndep rdBlkN = true := rfl
private theorem rdIndepS : allPcIndep rdBlkS = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepU : allPcIndep rdBlkU = true := rfl
private theorem rdIndepY : allPcIndep rdBlkY = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepV : allPcIndep rdBlkV = true := rfl
private theorem rdPresP : regFilePreserved [.x6, .x28, .x30, .x31, .x17] rdSymP.res.st.regs = true := rfl
private theorem rdPresR : regFilePreserved [.x17] rdSymR.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x7] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x7] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x5] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x5, .x31] rdSymC.res.st.regs = true := rfl
private theorem rdPresN : regFilePreserved [] rdSymN.res.st.regs = true := rfl
private theorem rdPresS : regFilePreserved [.x8] rdSymS.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [] rdSymE.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x5] rdSymA.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x31] rdSymQ.res.st.regs = true := rfl
private theorem rdPresU : regFilePreserved [.x5] rdSymU.res.st.regs = true := rfl
private theorem rdPresY : regFilePreserved [.x5] rdSymY.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x6] rdSymW.res.st.regs = true := rfl
private theorem rdPresV : regFilePreserved [] rdSymV.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilR : rdSymR.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilN : rdSymN.res.st.mem = [] := rfl
private theorem rdMemNilS : rdSymS.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilU : rdSymU.res.st.mem = [] := rfl
private theorem rdMemNilY : rdSymY.res.st.mem = [] := rfl
private theorem rdMemNilV : rdSymV.res.st.mem = [] := rfl

/-! ### The dword stream -/

/-- One stream byte: `lb t4, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (s : MachineState) (j : Nat) (hj : j < 1128) (hpc : s.pc = R + 24#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffb50 + j)) = slebBytes.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 44#64 else R + 24#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + (j + 1)) ∧
      t.getReg .x7 = accStep (s.getReg .x7) j ∧
      t.getReg .x29 = sbyte j ∧
      RegsPreserved [.x2, .x7, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 6 0x00010e83#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffb50 + j) := by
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

/-- The bytes of one code, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (e : Nat) (he : e ≤ 1128) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 24#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 44#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + e) ∧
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

set_option maxHeartbeats 1000000 in
/-- From the last byte of the code to the store: `t0` is dword `d`, a literal (`2` steps), the previous dword plus `3 <<< 56` (`11`),
a copy (`10`) or a row prediction (`14`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 44#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha2 : s.getReg .x7 = dwAcc d) (ha4 : s.getReg .x29 = sbyte (cdEnd d - 1))
    (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + cpSteps d) (2 + cpSteps d) t ∧
      t.pc = R + 104#64 ∧ t.getReg .x5 = decWord d ∧ RegsPreserved [.x5, .x8, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval, _⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x5] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_17 : s1.getReg .x5 = dwAcc d + 16#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 16#64) (sbyte (cdEnd d - 1)) = true
      then R + 104#64 else R + 52#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 16#64) (sbyte (cdEnd d - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, cpSteps, hcp]) (by simp [rdSymT.res, cpSteps, hcp]), hs1pc,
      by rw [hs1_17, hval.2],
      fun r hr => hregT r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)), hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, hnn, haddr, hw⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    -- `slli t0, t0, 3; addi t6, t0, 768`
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 13 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x5, .x31] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 60#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_31 : s2.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) := by
      rw [hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_17]
      rfl
    -- `bltz t6, rep`: not a repeat prefix
    have hstN := symRun_reloc rdSymN rdIndepN (CodeAt.sub hcode 15 1 (by decide)) s2
      (by rw [hs2pc]) (by simp [Result.obligs, rdSymN.res, Oblig.all])
    set s3 := rdSymN.res.st.toState s2 (rdSymN.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs3
    have hregN : RegsPreserved [] s2 s3 := SymState.regsPreserved rdPresN s2 _
    have hmemN : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilN s2 _
    have hs3pc : s3.pc = R + 64#64 := by
      rw [hs3, SymState.toState_pc]
      simp only [rdSymN.res, E.eval, CmpOp.eval, hs2_31]
      simp only [hnn, ↓reduceIte, Bool.false_eq_true]; bv_omega
    have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
      rw [hregN .x6 (by decide), hregC .x6 (by decide), hregT .x6 (by decide), ha1]
    have hs3_31 : s3.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) := by rw [hregN .x31 (by decide), hs2_31]
    -- `sub s0, t1, t6`: `s0 - 8` is the address of the dword `cpDist d` places back
    have hstS := symRun_reloc rdSymS rdIndepS (CodeAt.sub hcode 16 1 (by decide)) s3
      (by rw [hs3pc]) (by simp [Result.obligs, rdSymS.res, Oblig.all])
    set s4 := rdSymS.res.st.toState s3 (rdSymS.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs4
    have hregS : RegsPreserved [.x8] s3 s4 := SymState.regsPreserved rdPresS s3 _
    have hmemS : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilS s3 _
    have hs4pc : s4.pc = R + 68#64 := by
      rw [hs4, SymState.toState_pc]; simp only [rdSymS.res, E.eval]; bv_omega
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) := by
      rw [← haddr, hs4, SymState.toState_getReg]
      simp only [rdSymS.res, RegFile.get, E.eval, BinOp.eval, hs3_6, hs3_31]
    have hs4_31 : s4.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) := by rw [hregS .x31 (by decide), hs3_31]
    have hs4_6 : s4.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by rw [hregS .x6 (by decide), hs3_6]
    -- `ld t0, -8(s0)`
    obtain ⟨s5, hst5, hs5pc, hs5_15, hs5r, hs5m⟩ := ld_step (A := 0xffe8f0 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s4 = some (.base (.LD .x5 .x8 0xff8#12)) by
        rw [CodeAt.fetch_at hcode 17 0xff843283#32 rfl s4 (by rw [hs4pc])]; rfl)
      hs4_8 (by omega) (by omega)
    have hs5pc' : s5.pc = R + BitVec.ofNat 64 (4 * 18) := by rw [hs5pc, hs4pc]; bv_omega
    have hs5_31 : s5.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) := by rw [hs5r .x31 (by decide), hs4_31]
    have hs5_5 : s5.getReg .x5 = decWord (d - cpDist d) := by
      rw [hs5_15, hmemS, hmemN, hmemC, hmemT, hwords _ (by omega)]
    -- `bne t6, zero, +8`
    have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 18 1 (by decide)) s5
      hs5pc' (by simp [Result.obligs, rdSymE.res, Oblig.all])
    set s6 := rdSymE.res.st.toState s5 (rdSymE.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs6
    have hregE : RegsPreserved [] s5 s6 := SymState.regsPreserved rdPresE s5 _
    have hmemE : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilE s5 _
    have hs6pc : s6.pc = if (((dwAcc d + 16#64) <<< 3) + 768#64) = 0#64 then R + 76#64 else R + 80#64 := by
      rw [hs6, SymState.toState_pc]
      simp only [rdSymE.res, E.eval, CmpOp.eval, hs5_31]
      by_cases hc : (((dwAcc d + 16#64) <<< 3) + 768#64) = 0#64
      · rw [if_pos hc]; simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
      · rw [if_neg hc, if_pos (bne_iff_ne.mpr hc)]; bv_omega
    have hs6_5 : s6.getReg .x5 = decWord (d - cpDist d) := by rw [hregE .x5 (by decide), hs5_5]
    have hs6_31 : s6.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) := by rw [hregE .x31 (by decide), hs5_31]
    have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) := by
      rw [hregE .x8 (by decide), hs5r .x8 (by decide), hs4_8]
    have hs6_6 : s6.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
      rw [hregE .x6 (by decide), hs5r .x6 (by decide), hs4_6]
    have hm6 : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hmemE, hs5m, hmemS, hmemN, hmemC, hmemT]
    have hr6 : RegsPreserved [.x5, .x8, .x31] s s6 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
      have h8 : r ≠ .x8 := fun h => hr (by rw [h]; simp)
      have h31 : r ≠ .x31 := fun h => hr (by rw [h]; simp)
      rw [hregE r (by simp), hs5r r h5, hregS r (by simpa using h8), hregN r (by simp), hregC r (by simp [h5, h31]),
        hregT r (by simpa using h5)]
    -- the state before `addi t6, t6, -632`: for one place back, `add t0, t0, t5` has run
    have hmid : ∃ s7, Steps image s (if cpDist d = 1 then 9 else 8) (if cpDist d = 1 then 9 else 8) s7 ∧ s7.pc = R + 80#64 ∧
        s7.getReg .x5 = (if cpDist d = 1 then decWord d else decWord (d - cpDist d)) ∧
        s7.getReg .x31 = (((dwAcc d + 16#64) <<< 3) + 768#64) ∧ s7.getReg .x8 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d) + 8) ∧
        s7.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) ∧
        RegsPreserved [.x5, .x8, .x31] s s7 ∧ (∀ a, s7.getMem a = s.getMem a) := by
      by_cases hc1 : cpDist d = 1
      · rw [if_pos hc1] at hw
        obtain ⟨hz, _, hw⟩ := hw
        rw [if_pos hz] at hs6pc
        -- `add t0, t0, t5`
        have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 19 1 (by decide)) s6
          (by rw [hs6pc]) (by simp [Result.obligs, rdSymA.res, Oblig.all])
        set s7 := rdSymA.res.st.toState s6 (rdSymA.res.pc.eval s6 + ((R + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs7
        have hregA : RegsPreserved [.x5] s6 s7 := SymState.regsPreserved rdPresA s6 _
        have hmemA : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemNilA s6 _
        have hs6_30 : s6.getReg .x30 = 0x300000000000000#64 := by
          rw [hregE .x30 (by decide), hs5r .x30 (by decide), hregS .x30 (by decide), hregN .x30 (by decide),
            hregC .x30 (by decide), hregT .x30 (by decide), ha5]
        refine ⟨s7, Steps.of_eq ((((((hstT.trans hstC).trans hstN).trans hstS).trans hst5).trans hstE).trans hstA)
          (by simp [rdSymT.res, rdSymC.res, rdSymN.res, rdSymS.res, rdSymE.res, rdSymA.res, hc1])
          (by simp [rdSymT.res, rdSymC.res, rdSymN.res, rdSymS.res, rdSymE.res, rdSymA.res, hc1]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs7, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
        · rw [if_pos hc1, hs7, SymState.toState_getReg]
          simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs6_5, hs6_30]
          exact hw
        · rw [hregA .x31 (by decide), hs6_31]
        · rw [hregA .x8 (by decide), hs6_8]
        · rw [hregA .x6 (by decide), hs6_6]
        · intro r hr
          have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
          rw [hregA r (by simpa using h5), hr6 r hr]
        · intro a; rw [hmemA, hm6]
      · rw [if_neg hc1] at hw
        obtain ⟨hnz, _⟩ := hw
        rw [if_neg hnz] at hs6pc
        refine ⟨s6, Steps.of_eq (((((hstT.trans hstC).trans hstN).trans hstS).trans hst5).trans hstE)
          (by simp [rdSymT.res, rdSymC.res, rdSymN.res, rdSymS.res, rdSymE.res, hc1])
          (by simp [rdSymT.res, rdSymC.res, rdSymN.res, rdSymS.res, rdSymE.res, hc1]), hs6pc, ?_, hs6_31, hs6_8, hs6_6, hr6, hm6⟩
        rw [if_neg hc1, hs6_5]
    obtain ⟨s7, hst7, hs7pc, hs7_5, hs7_31, hs7_8, hs7_6, hr7, hm7⟩ := hmid
    -- `addi t6, t6, -632; bltz t6, store`: a copy from fewer than 80 places back is the dword
    have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 20 2 (by decide)) s7
      (by rw [hs7pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
    set s8 := rdSymQ.res.st.toState s7 (rdSymQ.res.pc.eval s7 + ((R + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs8
    have hregQ : RegsPreserved [.x31] s7 s8 := SymState.regsPreserved rdPresQ s7 _
    have hmemQ : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil rdMemNilQ s7 _
    have hs8pc : s8.pc = if BitVec.slt ((((dwAcc d + 16#64) <<< 3) + 768#64) + 0xfffffffffffffd88#64) 0#64 = true then R + 104#64 else R + 88#64 := by
      rw [hs8, SymState.toState_pc]
      simp only [rdSymQ.res, E.eval, CmpOp.eval, BinOp.eval, RegFile.get, hs7_31]
      by_cases hc : BitVec.slt ((((dwAcc d + 16#64) <<< 3) + 768#64) + 0xfffffffffffffd88#64) 0#64 = true
      · simp only [hc, ↓reduceIte]; bv_omega
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
    by_cases hlow : cpDist d < 80
    · have hq : BitVec.slt ((((dwAcc d + 16#64) <<< 3) + 768#64) + 0xfffffffffffffd88#64) 0#64 = true := by
        by_cases hc1 : cpDist d = 1
        · rw [if_pos hc1] at hw; exact hw.2.1
        · rw [if_neg hc1, if_pos hlow] at hw; exact hw.2.1
      have hv : s7.getReg .x5 = decWord d := by
        rw [hs7_5]
        by_cases hc1 : cpDist d = 1
        · rw [if_pos hc1]
        · rw [if_neg hc1]; rw [if_neg hc1, if_pos hlow] at hw; exact hw.2.2
      rw [if_pos hq] at hs8pc
      refine ⟨s8, Steps.of_eq (hst7.trans hstQ)
        (by by_cases hc1 : cpDist d = 1 <;> simp [rdSymQ.res, cpSteps, hcp, hc1, hlow])
        (by by_cases hc1 : cpDist d = 1 <;> simp [rdSymQ.res, cpSteps, hcp, hc1, hlow]), hs8pc, ?_, ?_, ?_⟩
      · rw [hregQ .x5 (by decide), hv]
      · intro r hr
        have h31 : r ≠ .x31 := fun h => hr (by rw [h]; simp)
        rw [hregQ r (by simpa using h31), hr7 r hr]
      · intro a; rw [hmemQ, hm7]
    · -- a row prediction: `ld t6, -72(s0); sub t0, t0, t6; ld t6, -64(t1); add t0, t0, t6`
      have hc1 : cpDist d ≠ 1 := by omega
      rw [if_neg hc1, if_neg hlow] at hw
      obtain ⟨_, hq, hle8, hw⟩ := hw
      rw [hq, if_neg (by decide)] at hs8pc
      rw [if_neg hc1] at hs7_5 hst7
      have hs8_8 : s8.getReg .x8 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - cpDist d - 8) + 72) := by
        rw [hregQ .x8 (by decide), hs7_8, show 0xffe8f0 + 8 * (d - cpDist d) + 8 = 0xffe8f0 + 8 * (d - cpDist d - 8) + 72 by omega]
      obtain ⟨s9, hst9, hs9pc, hs9_31, hs9r, hs9m⟩ := ld_step72 (A := 0xffe8f0 + 8 * (d - cpDist d - 8)) (by decide)
        (show fetch image s8 = some (.base (.LD .x31 .x8 0xfb8#12)) by
          rw [CodeAt.fetch_at hcode 22 0xfb843f83#32 rfl s8 (by rw [hs8pc])]; rfl)
        hs8_8 (by omega) (by omega)
      have hs9pc' : s9.pc = R + BitVec.ofNat 64 (4 * 23) := by rw [hs9pc, hs8pc]; bv_omega
      have hs9_31' : s9.getReg .x31 = decWord (d - cpDist d - 8) := by
        rw [hs9_31, hmemQ, hm7, hwords _ (by omega)]
      have hs9_5 : s9.getReg .x5 = decWord (d - cpDist d) := by
        rw [hs9r .x5 (by decide), hregQ .x5 (by decide), hs7_5]
      -- `sub t0, t0, t6`
      have hstU := symRun_reloc rdSymU rdIndepU (CodeAt.sub hcode 23 1 (by decide)) s9
        hs9pc' (by simp [Result.obligs, rdSymU.res, Oblig.all])
      set s10 := rdSymU.res.st.toState s9 (rdSymU.res.pc.eval s9 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs10
      have hregU : RegsPreserved [.x5] s9 s10 := SymState.regsPreserved rdPresU s9 _
      have hmemU : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil rdMemNilU s9 _
      have hs10pc : s10.pc = R + 96#64 := by
        rw [hs10, SymState.toState_pc]; simp only [rdSymU.res, E.eval]; bv_omega
      have hs10_5 : s10.getReg .x5 = decWord (d - cpDist d) - decWord (d - cpDist d - 8) := by
        rw [hs10, SymState.toState_getReg]
        simp only [rdSymU.res, RegFile.get, E.eval, BinOp.eval, hs9_5, hs9_31']
      have hs10_6 : s10.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d - 8) + 64) := by
        rw [hregU .x6 (by decide), hs9r .x6 (by decide), hregQ .x6 (by decide), hs7_6, show 0xffe8f0 + 8 * d = 0xffe8f0 + 8 * (d - 8) + 64 by omega]
      -- `ld t6, -64(t1)`: the dword 8 places back
      obtain ⟨s11, hst11, hs11pc, hs11_31, hs11r, hs11m⟩ := ld_step64 (A := 0xffe8f0 + 8 * (d - 8)) (by decide)
        (show fetch image s10 = some (.base (.LD .x31 .x6 0xfc0#12)) by
          rw [CodeAt.fetch_at hcode 24 0xfc033f83#32 rfl s10 (by rw [hs10pc])]; rfl)
        hs10_6 (by omega) (by omega)
      have hs11pc' : s11.pc = R + BitVec.ofNat 64 (4 * 25) := by rw [hs11pc, hs10pc]; bv_omega
      have hs11_31' : s11.getReg .x31 = decWord (d - 8) := by
        rw [hs11_31, hmemU, hs9m, hmemQ, hm7, hwords _ (by omega)]
      have hs11_5 : s11.getReg .x5 = decWord (d - cpDist d) - decWord (d - cpDist d - 8) := by
        rw [hs11r .x5 (by decide), hs10_5]
      -- `add t0, t0, t6`
      have hstY := symRun_reloc rdSymY rdIndepY (CodeAt.sub hcode 25 1 (by decide)) s11
        hs11pc' (by simp [Result.obligs, rdSymY.res, Oblig.all])
      set s12 := rdSymY.res.st.toState s11 (rdSymY.res.pc.eval s11 + ((R + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs12
      have hregY : RegsPreserved [.x5] s11 s12 := SymState.regsPreserved rdPresY s11 _
      have hmemY : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil rdMemNilY s11 _
      refine ⟨s12, Steps.of_eq (((((hst7.trans hstQ).trans hst9).trans hstU).trans hst11).trans hstY)
        (by simp [rdSymQ.res, rdSymU.res, rdSymY.res, cpSteps, hcp, hc1, hlow])
        (by simp [rdSymQ.res, rdSymU.res, rdSymY.res, cpSteps, hcp, hc1, hlow]), ?_, ?_, ?_, ?_⟩
      · rw [hs12, SymState.toState_pc]; simp only [rdSymY.res, E.eval]; bv_omega
      · rw [hs12, SymState.toState_getReg]
        simp only [rdSymY.res, RegFile.get, E.eval, BinOp.eval, hs11_5, hs11_31']
        exact hw
      · intro r hr
        have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
        have h31 : r ≠ .x31 := fun h => hr (by rw [h]; simp)
        rw [hregY r (by simpa using h5), hs11r r h31, hregU r (by simpa using h5), hs9r r h31, hregQ r (by simpa using h31),
          hr7 r hr]
      · intro a; rw [hmemY, hs11m, hmemU, hs9m, hmemQ, hm7]

/-- The store: `[sd t0, 0(t1); addi t1, t1, 8; bltu t1, a7, eval]` (`3` steps), and `bltu t1, t3, head` if the run is over. -/
private theorem rd_store {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (s : MachineState) (hpc : s.pc = R + 104#64)
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha3 : s.getReg .x28 = BitVec.ofNat 64 0xffff70)
    (hre : s.getReg .x17 = BitVec.ofNat 64 (reV d)) :
    ∃ t, Steps image s (wSteps d) (wSteps d) t ∧
      t.pc = (if 0xffe8f0 + 8 * d + 8 < reV d then R + 44#64 else if d + 1 < 720 then R + 20#64 else R + 120#64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = s.getReg .x5 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x6] s t := by
  obtain ⟨_, _, _, _, _, _, _, hrv, _⟩ := dwOk_all d hd
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 26 3 (by decide)) s
    (by rw [hpc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set s1 := rdSymW.res.st.toState s (rdSymW.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs1
  have hregW : RegsPreserved [.x6] s s1 := SymState.regsPreserved rdPresW s _
  have hult : BitVec.ult (BitVec.ofNat 64 (0xffe8f0 + 8 * d + 8)) (BitVec.ofNat 64 (reV d)) =
      decide (0xffe8f0 + 8 * d + 8 < reV d) := by
    unfold BitVec.ult
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hs1pc : s1.pc = if 0xffe8f0 + 8 * d + 8 < reV d then R + 44#64 else R + 116#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, ha1, hre, bv_ofNat_add]
    by_cases hc : 0xffe8f0 + 8 * d + 8 < reV d
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, ha1, bv_ofNat_add]
    congr 1
  have hs1m : s1.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = s.getReg .x5 := by
    rw [hs1, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, ha1, BitVec.add_zero, ↓reduceIte]
  have hs1f : ∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → s1.getMem a = s.getMem a := by
    intro a ha
    rw [hs1, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, ha1, BitVec.add_zero, ha, ↓reduceIte]
  by_cases hc : 0xffe8f0 + 8 * d + 8 < reV d
  · rw [if_pos hc] at hs1pc
    exact ⟨s1, Steps.of_eq hstW (by simp [rdSymW.res, wSteps, hc]) (by simp [rdSymW.res, wSteps, hc]),
      by rw [if_pos hc]; exact hs1pc, hs1_6, hs1m, hs1f, hregW⟩
  · rw [if_neg hc] at hs1pc
    -- `bltu t1, t3, head`
    have hstV := symRun_reloc rdSymV rdIndepV (CodeAt.sub hcode 29 1 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymV.res, Oblig.all])
    set t := rdSymV.res.st.toState s1 (rdSymV.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with ht
    have hregV : RegsPreserved [] s1 t := SymState.regsPreserved rdPresV s1 _
    have hmemV : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilV s1 _
    have hult2 : BitVec.ult (BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1))) (BitVec.ofNat 64 0xffff70) = decide (d + 1 < 720) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    refine ⟨t, Steps.of_eq (hstW.trans hstV) (by simp [rdSymW.res, rdSymV.res, wSteps, hc])
      (by simp [rdSymW.res, rdSymV.res, wSteps, hc]), ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hc, ht, SymState.toState_pc]
      simp only [rdSymV.res, E.eval, CmpOp.eval, hs1_6, hregW .x28 (by decide), ha3]
      by_cases hc2 : d + 1 < 720
      · simp only [hult2, hc2, decide_true, ↓reduceIte]; bv_omega
      · simp only [hult2, hc2, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
    · rw [hregV .x6 (by decide), hs1_6]
    · rw [hmemV, hs1m]
    · intro a ha; rw [hmemV, hs1f a ha]
    · exact hregW.trans hregV (by decide) (by decide)

/-- A repeat prefix: `li t2, 0`, its byte, `addi t0`/`bltu`, `slli`/`addi t6`, `bltz t6, rep` and `sub a7, t1, t6` (`12` steps). -/
private theorem rd_pref {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (hm : mode d = 1) (s : MachineState) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + strOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (hbytes : ∀ i, strOff d ≤ i → i < 1128 → s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = R + 20#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + (strOff d + 1)) ∧
      t.getReg .x17 = BitVec.ofNat 64 (reV d) ∧
      RegsPreserved [.x2, .x7, .x29, .x5, .x31, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨hlt, hle, _, _, _, hctl, _⟩ := dwOk_all d hd
  rw [if_neg (by omega), if_pos hm] at hctl
  obtain ⟨hcb, hneg, hnl, hrep, hrv⟩ := hctl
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
  -- the byte
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_7, hs2_29, hregB, hmemB⟩ :=
    rd_byte hcode s1 (strOff d) (by omega) hs1pc (by rw [hregD .x2 (by decide), hsp])
      (by rw [getByte_of_memEq hmemD]; exact hbytes _ le_rfl (by omega))
  rw [hneg, if_pos rfl] at hs2pc
  rw [hs1_7] at hs2_7
  -- `addi t0, t2, 16; bltu t0, t4, store`: not a literal
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 2 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s3 := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with hs3
  have hregT : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved rdPresT s2 _
  have hmemT : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilT s2 _
  have hs3_5 : s3.getReg .x5 = accStep 0#64 (strOff d) + 16#64 := by
    rw [hs3, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_7]
  have hs3pc : s3.pc = R + 52#64 := by
    rw [hs3, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_7, hs2_29]
    simp only [hnl, ↓reduceIte, Bool.false_eq_true]; bv_omega
  -- `slli t0, t0, 3; addi t6, t0, 768`
  have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 13 2 (by decide)) s3
    (by rw [hs3pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
  set s4 := rdSymC.res.st.toState s3 (rdSymC.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs4
  have hregC : RegsPreserved [.x5, .x31] s3 s4 := SymState.regsPreserved rdPresC s3 _
  have hmemC : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilC s3 _
  have hs4pc : s4.pc = R + 60#64 := by
    rw [hs4, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
  have hs4_31 : s4.getReg .x31 = ((accStep 0#64 (strOff d) + 16#64) <<< 3) + 768#64 := by
    rw [hs4, SymState.toState_getReg]
    simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs3_5]
    rfl
  -- `bltz t6, rep`: taken
  have hstN := symRun_reloc rdSymN rdIndepN (CodeAt.sub hcode 15 1 (by decide)) s4
    (by rw [hs4pc]) (by simp [Result.obligs, rdSymN.res, Oblig.all])
  set s5 := rdSymN.res.st.toState s4 (rdSymN.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs5
  have hregN : RegsPreserved [] s4 s5 := SymState.regsPreserved rdPresN s4 _
  have hmemN : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilN s4 _
  have hs5pc : s5.pc = R + 16#64 := by
    rw [hs5, SymState.toState_pc]
    simp only [rdSymN.res, E.eval, CmpOp.eval, hs4_31]
    simp only [hrep, ↓reduceIte]; bv_omega
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) := by
    rw [hregN .x6 (by decide), hregC .x6 (by decide), hregT .x6 (by decide), hregB .x6 (by decide),
      hregD .x6 (by decide), ha1]
  have hs5_31 : s5.getReg .x31 = ((accStep 0#64 (strOff d) + 16#64) <<< 3) + 768#64 := by
    rw [hregN .x31 (by decide), hs4_31]
  -- `sub a7, t1, t6`
  have hstR := symRun_reloc rdSymR rdIndepR (CodeAt.sub hcode 4 1 (by decide)) s5
    (by rw [hs5pc]) (by simp [Result.obligs, rdSymR.res, Oblig.all])
  set t := rdSymR.res.st.toState s5 (rdSymR.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have hregR : RegsPreserved [.x17] s5 t := SymState.regsPreserved rdPresR s5 _
  have hmemR : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilR s5 _
  refine ⟨t, Steps.of_eq (((((hstD.trans hstB).trans hstT).trans hstC).trans hstN).trans hstR)
    (by simp [rdSymD.res, rdSymT.res, rdSymC.res, rdSymN.res, rdSymR.res])
    (by simp [rdSymD.res, rdSymT.res, rdSymC.res, rdSymN.res, rdSymR.res]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymR.res, E.eval]; bv_omega
  · rw [hregR .x2 (by decide), hregN .x2 (by decide), hregC .x2 (by decide), hregT .x2 (by decide), hs2_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymR.res, RegFile.get, E.eval, BinOp.eval, hs5_6, hs5_31]
    exact hrv
  · exact ((((RegsPreserved.trans (c := [.x2, .x7, .x29, .x5, .x31, .x17]) hregD hregB (by decide) (by decide)).trans
      hregT (c := [.x2, .x7, .x29, .x5, .x31, .x17]) (by decide) (by decide)).trans
      hregC (c := [.x2, .x7, .x29, .x5, .x31, .x17]) (by decide) (by decide)).trans
      hregN (c := [.x2, .x7, .x29, .x5, .x31, .x17]) (by decide) (by decide)).trans
      hregR (c := [.x2, .x7, .x29, .x5, .x31, .x17]) (by decide) (by decide)
  · intro a; rw [hmemR, hmemN, hmemC, hmemT, hmemB, hmemD]

/-- From the loop head to the value of dword `d`: its repeat prefix if it has one, `li t2, 0` and the bytes of its code. -/
private theorem rd_head {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (hm : mode d ≠ 2) (s : MachineState) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + strOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (hre : s.getReg .x17 = BitVec.ofNat 64 (reIn d))
    (hbytes : ∀ i, strOff d ≤ i → i < 1128 → s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s (hdSteps d) (hdSteps d) t ∧ t.pc = R + 44#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + cdEnd d) ∧
      t.getReg .x7 = dwAcc d ∧ t.getReg .x29 = sbyte (cdEnd d - 1) ∧
      t.getReg .x17 = BitVec.ofNat 64 (reV d) ∧
      RegsPreserved [.x2, .x7, .x29, .x5, .x31, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨hlt, hle, hmsb, hlast, _, hctl, _⟩ := dwOk_all d hd
  rw [if_neg hm] at hctl
  -- the prefix, if there is one
  have hpre : ∃ s0 k, k = (if mode d = 1 then 12 else 0) ∧ strOff d ≤ cdBeg d ∧ Steps image s k k s0 ∧ s0.pc = R + 20#64 ∧
      s0.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + cdBeg d) ∧ s0.getReg .x17 = BitVec.ofNat 64 (reV d) ∧
      RegsPreserved [.x2, .x7, .x29, .x5, .x31, .x17] s s0 ∧ (∀ a, s0.getMem a = s.getMem a) := by
    by_cases h1 : mode d = 1
    · rw [if_pos h1] at hctl
      obtain ⟨t, hst, htpc, ht2, ht15, hreg, hmem⟩ := rd_pref hcode d hd h1 s hpc hsp ha1 hbytes
      exact ⟨t, 12, by rw [if_pos h1], by omega, hst, htpc, by rw [ht2, hctl.1], ht15, hreg, hmem⟩
    · rw [if_neg h1] at hctl
      exact ⟨s, 0, by rw [if_neg h1], by omega, Steps.refl _, hpc, by rw [hsp, hctl.1], by rw [hre, hctl.2],
        fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨s0, k, hk, hcb, hst0, hs0pc, hs0_2, hs0_17, hreg0, hmem0⟩ := hpre
  -- `li t2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 5 1 (by decide)) s0
    (by rw [hs0pc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s0 (rdSymD.res.pc.eval s0 + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 24#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_7 : s1.getReg .x7 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x7] s0 s1 := SymState.regsPreserved rdPresD s0 _
  have hmemD : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil rdMemNilD s0 _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_7, hs2_29, hregB, hmemB⟩ :=
    rd_bytes hcode (cdEnd d) hle hlast (cdEnd d - cdBeg d - 1) (cdBeg d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hs0_2])
      (fun i h1 h2 => by
        rw [getByte_of_memEq hmemD, getByte_of_memEq hmem0]; exact hbytes i (by omega) (by omega))
  rw [hs1_7, show cdEnd d - cdBeg d - 1 + 1 = cdEnd d - cdBeg d by omega] at hs2_7
  refine ⟨s2, Steps.of_eq ((hst0.trans hstD).trans hstB) (by simp only [rdSymD.res, hdSteps, hk, if_neg hm]; omega)
    (by simp only [rdSymD.res, hdSteps, hk, if_neg hm]; omega), hs2pc, hs2_2, ?_, hs2_29, ?_, ?_, ?_⟩
  · rw [hs2_7]; rfl
  · rw [hregB .x17 (by decide), hregD .x17 (by decide), hs0_17]
  · exact (RegsPreserved.trans (c := [.x2, .x7, .x29, .x5, .x31, .x17]) hreg0 hregD (by decide) (by decide)).trans
      hregB (c := [.x2, .x7, .x29, .x5, .x31, .x17]) (by decide) (by decide)
  · intro a; rw [hmemB, hmemD, hmem0]

/-- One dword: its bytes unless it is in a run, its value, the store. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (d : Nat) (hd : d < 720) (s : MachineState)
    (hpc : s.pc = if mode d = 2 then R + 44#64 else R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + strOff d))
    (ha1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d))
    (ha3 : s.getReg .x28 = BitVec.ofNat 64 0xffff70) (ha5 : s.getReg .x30 = 0x300000000000000#64)
    (hre : s.getReg .x17 = BitVec.ofNat 64 (reIn d))
    (hrun : mode d = 2 → s.getReg .x7 = dwAcc d ∧ s.getReg .x29 = sbyte (cdEnd d - 1))
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k)
    (hbytes : ∀ i, strOff d ≤ i → i < 1128 →
      s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if 0xffe8f0 + 8 * d + 8 < reV d then R + 44#64 else if d + 1 < 720 then R + 20#64 else R + 120#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + cdEnd d) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * (d + 1)) ∧
      t.getReg .x7 = dwAcc d ∧ t.getReg .x29 = sbyte (cdEnd d - 1) ∧
      t.getReg .x17 = BitVec.ofNat 64 (reV d) ∧
      t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x8, .x31, .x17] s t := by
  obtain ⟨_, _, _, _, _, hctl, _⟩ := dwOk_all d hd
  -- the state at the value
  have hev : ∃ s1, Steps image s (hdSteps d) (hdSteps d) s1 ∧ s1.pc = R + 44#64 ∧
      s1.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + cdEnd d) ∧ s1.getReg .x7 = dwAcc d ∧
      s1.getReg .x29 = sbyte (cdEnd d - 1) ∧ s1.getReg .x17 = BitVec.ofNat 64 (reV d) ∧
      RegsPreserved [.x2, .x7, .x29, .x5, .x31, .x17] s s1 ∧ (∀ a, s1.getMem a = s.getMem a) := by
    by_cases hm : mode d = 2
    · rw [if_pos hm] at hpc hctl
      obtain ⟨h7, h29⟩ := hrun hm
      have e : strOff d = cdEnd d := by
        unfold strOff; rw [if_neg (by omega)]; exact hctl.2.2.1.symm
      exact ⟨s, Steps.of_eq (Steps.refl _) (by simp [hdSteps, hm]) (by simp [hdSteps, hm]), hpc, by rw [hsp, e], h7, h29,
        by rw [hre, hctl.2.2.2], fun _ _ => rfl, fun _ => rfl⟩
    · rw [if_neg hm] at hpc
      exact rd_head hcode d hd hm s hpc hsp ha1 hre hbytes
  obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_7, hs1_29, hs1_17, hreg1, hmem1⟩ := hev
  -- the value
  obtain ⟨s2, hstV, hs2pc, hs2_5, hregV, hmemV⟩ := rd_value hcode d hd s1 hs1pc
    (by rw [hreg1 .x6 (by decide), ha1]) hs1_7 hs1_29 (by rw [hreg1 .x30 (by decide), ha5])
    (fun k hk => by rw [hmem1]; exact hwords k hk)
  -- the store
  obtain ⟨t, hstW, htpc, ht6, htw, htf, hregW⟩ := rd_store hcode d hd s2 hs2pc
    (by rw [hregV .x6 (by decide), hreg1 .x6 (by decide), ha1])
    (by rw [hregV .x28 (by decide), hreg1 .x28 (by decide), ha3])
    (by rw [hregV .x17 (by decide), hs1_17])
  refine ⟨t, Steps.of_eq ((hst1.trans hstV).trans hstW) (by simp only [dwSteps]) (by simp only [dwSteps]), htpc,
    ?_, ht6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregW .x2 (by decide), hregV .x2 (by decide), hs1_2]
  · rw [hregW .x7 (by decide), hregV .x7 (by decide), hs1_7]
  · rw [hregW .x29 (by decide), hregV .x29 (by decide), hs1_29]
  · rw [hregW .x17 (by decide), hregV .x17 (by decide), hs1_17]
  · rw [htw, hs2_5]
  · intro a ha; rw [htf a ha, hmemV, hmem1]
  · exact (RegsPreserved.trans (c := [.x2, .x6, .x7, .x29, .x5, .x8, .x31, .x17]) hreg1 hregV (by decide) (by decide)).trans
      hregW (c := [.x2, .x6, .x7, .x29, .x5, .x8, .x31, .x17]) (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 720) (hk' : k < 720) :
    BitVec.ofNat 64 (0xffe8f0 + 8 * k) ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- The store of dword `d` leaves the stream bytes above it alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 720)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xffe8f0 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 1128)
    (hlo : 0xffe8f0 + 8 * d + 8 ≤ 0xfffb50 + i) :
    t.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 719`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg) :
    ∀ n d (s : MachineState), d + n = 719 →
      s.pc = (if mode d = 2 then R + 44#64 else R + 20#64) →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + strOff d) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * d) →
      s.getReg .x28 = BitVec.ofNat 64 0xffff70 → s.getReg .x30 = 0x300000000000000#64 →
      s.getReg .x17 = BitVec.ofNat 64 (reIn d) →
      (mode d = 2 → s.getReg .x7 = dwAcc d ∧ s.getReg .x29 = sbyte (cdEnd d - 1)) →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) →
      (∀ i, strOff d ≤ i → i < 1128 →
        s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = slebBytes.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 120#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + 1128) ∧
        t.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * 720) ∧
        (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
        (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x6, .x7, .x29, .x5, .x8, .x31, .x17] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hre hrun hwords hbytes
    obtain rfl : d = 719 := by omega
    obtain ⟨_, _, _, _, _, _, hnx, _⟩ := dwOk_all 719 (by decide)
    obtain ⟨t, hst, htpc, ht2, ht6, _, _, _, htw, htm, hreg⟩ := rd_dword hcode 719 (by decide) s hpc hsp ha1 ha3 ha5 hre hrun
      hwords hbytes
    refine ⟨t, hst, ?_, by rw [ht2, cdEnd_last], ht6, ?_, ?_, hreg⟩
    · rw [htpc, if_neg (fun h => absurd (hnx.mp h).1 (by decide)), if_neg (by decide)]
    · intro k hk
      by_cases hk5 : k = 719
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 ha5 hre hrun hwords hbytes
    obtain ⟨hlt, hle, _, _, _, _, hnx, _, hso⟩ := dwOk_all d (by omega)
    have hin := inplace_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_6, ht1_7, ht1_29, ht1_15, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp
      ha1 ha3 ha5 hre hrun hwords hbytes
    have hstr : strOff (d + 1) = cdEnd d := by
      unfold strOff; rw [if_neg (by omega), Nat.add_sub_cancel]
    have hrin : reIn (d + 1) = reV d := by
      unfold reIn; rw [if_neg (by omega), Nat.add_sub_cancel]
    obtain ⟨t, hst, htpc, ht2, ht6, htw, htm, hreg⟩ := ih (d + 1) t1 (by omega)
      (by
        rw [ht1pc]
        by_cases h : mode (d + 1) = 2
        · rw [if_pos h, if_pos (hnx.mpr ⟨by omega, h⟩)]
        · rw [if_neg h, if_neg (fun h' => h (hnx.mp h').2), if_pos (by omega)])
      (by rw [ht1_2, hstr]) ht1_6
      (by rw [hreg1 .x28 (by decide), ha3]) (by rw [hreg1 .x30 (by decide), ha5])
      (by rw [ht1_15, hrin])
      (fun h => by
        obtain ⟨_, _, _, _, _, hctl', _⟩ := dwOk_all (d + 1) (by omega)
        rw [if_pos h] at hctl'
        have e1 : cdBeg (d + 1) = cdBeg d := by
          have h1 := hctl'.2.1; rwa [Nat.add_sub_cancel] at h1
        have e2 : cdEnd (d + 1) = cdEnd d := by
          have h2 := hctl'.2.2.1; rwa [Nat.add_sub_cancel] at h2
        exact ⟨by rw [ht1_7]; unfold dwAcc; rw [e1, e2], by rw [ht1_29, e2]⟩)
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [hstr] at h1
        rw [data_byte_of_store (by omega) ht1m i h2 (by omega)]
        exact hbytes i (by omega) h2)
    refine ⟨t, hst1.trans hst, htpc, ht2, ht6, htw, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### The whole decoder -/

/-- Expand the 720 dwords and stop before the path-width bridge. -/
private theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R CODE_rodec_sg)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffb50#64) (h16 : s.getReg .x16 = 0xfff070#64) (hleb : LebAt s) :
    ∃ t, Steps image s 13174 13174 t ∧ t.pc = R + 120#64 ∧
      t.getReg .x2 = 0xffffb8#64 ∧ t.getReg .x6 = 0xffff70#64 ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (0xffe8f0 + 8 * k)) = decWord k) ∧
      (∀ a : Word, a.toNat < 0xffe8f0 ∨ 0xffff70 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x8, .x17, .x28, .x29, .x30, .x31] s t := by
  -- `addi t3, sp, 1056`, `addi t1, a6, -1920` (`t1 = 0xffe8f0`), `3` in `t6` and the constant in `t5`, `a7 = t1 - 3`: no run
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 5 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 20#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x6, .x28, .x30, .x31, .x17] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_6 : s1.getReg .x6 = BitVec.ofNat 64 (0xffe8f0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, h16]; rfl
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 0xffff70 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_30 : s1.getReg .x30 = 0x300000000000000#64 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval]
  have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 (reIn 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, h16]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_6, hs2w, hs2m, hregL⟩ :=
    rd_loop hcode 719 0 s1 rfl (by rw [hs1pc, if_neg mode_first])
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_6 hs1_28 hs1_30 hs1_17 (fun h => absurd h mode_first)
      (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i (by omega))
  refine ⟨s2, Steps.of_eq (hstP.trans hstL) (by rw [dwStepsFrom_all]; rfl)
    (by rw [dwStepsFrom_all]; rfl), hs2pc, hs2_2, hs2_6, hs2w,
    fun a ha => (hs2m a ha).trans (hmemP a), ?_⟩
  exact hregP.trans hregL (by decide) (by decide)

private abbrev nibbleData (i : Nat) : BitVec 8 := slebBytes.getD (1128+i) 0#8
private abbrev tailWord (i : Nat) : Word := S2769.Machine.roWords.getD (160+i) 0

private theorem nibble_words : ∀ k < 18, ∀ b < 4,
    NibbleTail.low (nibbleData (4*k+b)) = extractByte (tailWord k) (2*b) ∧
    NibbleTail.high (nibbleData (4*k+b)) = extractByte (tailWord k) (2*b+1) := by decide +kernel

shrincs_block sgNibblePrep := symRun {} CODE_rodec_sg_tail SG_PC_rodec_tail 5
shrincs_block sgNibbleExit := symRun {} CODE_SG_nibble_exit SG_PC_nibble_exit 5

/-- Decode the search tables and the path widths before entering the top-tree routine. -/
theorem sg_rodec (s : MachineState) (hpc : s.pc = 0x1024#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 SG_BASE) (h16 : s.getReg .x16 = 0xfff070#64)
    (hleb : LebAt s) :
    ∃ t, Steps signImage s 13755 13755 t ∧ t.pc = SG_PC_ht_tree ∧
      t.getReg .x1 = 0x1028#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MS ∧
      (∀ k < 720, t.getMem (BitVec.ofNat 64 (RO_MS + 8 * k)) = decWord k) ∧
      (∀ i < 18, t.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * (160 + i))) = tailWord i) ∧
      (∀ a : Word, a.toNat < RO_MS → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x8, .x17, .x28, .x29, .x30, .x31] s t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have hfC : fetch signImage s = some (.base (.JAL .x1 0x1e94#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_sg_start 9 0x695010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1e94#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, s2pc, s2sp, s2dst, mainWords, mainMem, mainRegs⟩ := rd_run codeAt_SG_rodec s1
    (by change s.pc + _ = _; rw [hpc]; decide) (by rw [hs1r .x2 (by decide), hsp])
    (by rw [hs1r .x16 (by decide), h16]) (hleb.of_getMem_eq fun a _ => hs1m a)
  have hprep := symRun_sound sgNibblePrep codeAt_SG_rodec_tail s2 s2pc trivial
  set v := sgNibblePrep.res.toState s2
  have vp : v.pc = SG_PC_nibble_loop := rfl
  have vr : RegsPreserved [.x31] s2 v := SymState.regsPreserved (by decide) s2 _
  have vm : ∀ a, v.getMem a = s2.getMem a := fun a => rfl
  have vh (i : Nat) (hi : i < 72) : v.getByte (BitVec.ofNat 64 (0xffffb8+i)) = nibbleData i := by
    let a := BitVec.ofNat 64 (0xffffb8+i)
    have hkeep : s2.getByte a = s1.getByte a := by
      unfold MachineState.getByte
      rw [mainMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      omega
    have load := hleb (1128+i) (by omega)
    have ha : BitVec.ofNat 64 (0xfffb50 + (1128+i)) = a := by unfold a; congr 1; omega
    rw [ha] at load
    exact (getByte_of_memEq vm a).trans (hkeep.trans ((getByte_of_memEq hs1m a).trans load))
  have hc : CodeAt signImage SG_PC_nibble_loop NibbleTail.loopWords := codeAt_SG_nibble_loop
  obtain ⟨u, hrun, up, ur, out, um, -⟩ := NibbleTail.run hc nibbleData v vp
    ((vr .x2 (by decide)).trans s2sp) ((vr .x6 (by decide)).trans s2dst) rfl vh
  have hx := symRun_sound sgNibbleExit codeAt_SG_nibble_exit u (up.trans (by decide)) trivial
  set t := sgNibbleExit.res.toState u
  have tr : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans ((um a ha).trans (vm a))
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x8, .x17, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := hs1r.trans mainRegs (by decide) (by decide)
  have rv : RegsPreserved clobbered s v := r2.trans vr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rv.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((h1.trans h2).trans hprep).trans hrun).trans hx) rfl rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1028#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), vr .x1 (by decide), mainRegs .x1 (by decide), hs]
  · have hu16 : u.getReg .x16 = 0xfff070#64 := by rw [ur .x16 (by decide), vr .x16 (by decide), mainRegs .x16 (by decide), hs1r .x16 (by decide), h16]
    change u.getReg .x16 + _ = _
    simp only [hu16, E.eval]
    decide
  · intro k hk
    have e : (BitVec.ofNat 64 (RO_MS + 8*k)).toNat < 0xffff70 := by rw [hM, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [tm0 _ e, hM, mainWords k hk]
  · intro i hi
    have e : RODATA_LO + 8 * (160+i) = 0xffff70 + 8*i := by omega
    rw [tm, e]
    exact NibbleTail.words out tailWord nibble_words i hi
  · intro a ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans (hs1m a))

/-- The tables and the data of the verifier, from the decoded dwords and the last 18 dwords of `roWords`. From `SgDec.lean` of 8b411e8e and of fa16be2e. -/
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
