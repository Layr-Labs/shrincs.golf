import ShrincsGolf
import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWSheetSplit
/-! # Number sheet of S = 2,760 (`Next60Num.lean`)

2,762 (`Next62Num`) with three changes. This file uses no parameter of the other sheets. Changes by lane: `NEXT60.md`.
* **Weighted middle words:** each of the 12 middle digits of the digest is a rank below 255 (`CodeW.roundN`), with the tables of `CodeW.tableFacts`.
* **No counter is sent:** the few-time tops offer up to `mF` pairs to the message hash of layer 0 (`Unsent0*.lean`, with the new numbers). A failed search there is a failed leaf of layer 0, so `2^-31` is enough for its lists.
* **992 leaves in layer 1, 412 in layer 3**; radix 138.
**Not proved here:**
* the search costs `X` and `XK`: the integer model of `CostEval.lean`, run outside of Lean; at the top of trees 0 to 2 and of the few-time tops with the bound of `MoU_le` and `sv_le`;
* the firewall gap `Gt`: proved from the means in `CodeWFireNum.gap_tab` (branch `match`), not yet on this branch;
* own cycles of the program.
Generated (scratchpad `mfts/n60/mk60.py`). -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Next60
open ShrincsGolf
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (coef prf slot LD ZR expsum cdv sm s3 fr at2 own fire)

/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2758
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 135
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 143
/-- Chain starts are taken mod `A * 2^121 - PSUB`. -/
def PSUB : Nat := 7
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 444 | 1 => 400 | 2 => 444 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries that make a leaf of layer `l` fail with at most `2^-B l`. No counter is sent. -/
def CT : Nat → Nat | 0 => 45635 | 1 => 53159 | 2 => 45635 | _ => 54132
def CR : Nat → Nat | 0 => 605321 | 1 => 859126 | 2 => 892051 | _ => 1293403
/-- **`mTop`**: top pairs that the search of tree 0, 1, 2 offers to the message hash of the leaf above: `CR` and 100 more, which pay for short lists (`room`). -/
def mT (l : Nat) : Nat := CR (l+1) + 100
/-- The same for a few-time top and layer 0 (`Unsent0Num.M0`). -/
def mF : Nat := CR 0 + 100
/-- The lists of trees 0, 1, 2 are too short with probability at most `2^-ER l`. -/
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
/-- Carry of the digest. -/
def T_MSG : Nat := 108200
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth: trees of layers 0 to 3, few-time top with 64 owners (16 and 32 owners use the first levels; tip-join bt4 = 3 on tree 4). -/
def mb : List (List Nat) := [[6, 8, 9, 7, 6, 5, 5], [6, 8, 9, 7, 6, 5, 4, 4], [5, 9, 9, 7, 6, 5, 4], [19, 8, 7, 6, 4, 4, 4], [6, 9, 9, 4, 4]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7476, 1455, 961, 403, 201, 112, 92], [7603, 1471, 972, 409, 205, 116, 72, 63], [6485, 1932, 1104, 436, 213, 119, 75], [7183, 1492, 543, 274, 134, 115, 112], [6308, 1891, 1077, 156, 75]]
/-- Nonce ranges. -/
def R : Nat → Nat | 0 => 11 | 1 => 10 | 2 => 10 | 3 => 12 | _ => 114
/-- **Search cost, computed outside of Lean**: a first search has `E[z^calls] ≤ z^(nodes + X i)`. Trees 0 to 2 and the few-time tops: lists only, for the success chance `1 - (1 - x) z` (`MoU_le`, `sv_le`), and 1 for the second hash of the accepted pair; the offers are in `Sr`. Then the top tree
and the few-time tops with 16, 32 and 64 owners. -/
def X : Nat → Nat | 0 => 32834 | 1 => 35662 | 2 => 30476 | 3 => 12478 | 4 => 13620 | 5 => 15111 | _ => 16685
/-- The same for the top tree at the keygen rate. -/
def XK : Nat := 12511
/-- Hard caps of the lists of trees 0 to 2, and of the few-time tops (`hard_values`). -/
def HB : Nat → Nat | 0 => 123384 | 1 => 152420 | 2 => 123636 | _ => 74680
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3375594372784055822939621682083396 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3329878497838854655930207939266466 | 2 => 3904133796984096631450854097079323 | _ => 3269656894528854493300944412468903
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 71219 | 1 => 135431 | 2 => 71219 | _ => 136596
def K_MSG : Nat := 3998
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 7603
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 164
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 194 | 1 => 167 | 2 => 194 | _ => 164
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- `z^n ≤ sn/10^12 * 2^ip`, grid `2^-14`: `rows`. -/
def ws : List (Nat × Nat × Nat × Nat) := [(394503, 1, 11231, 1608243479995), (821043, 3, 8320, 1421892602170), (875270, 3, 12116, 1669599360621), (885036, 3, 12800, 1718619298123), (604352, 2, 9536, 1496955411768), (955492, 4, 1347, 1058641676053), (601994, 2, 9371, 1486542231042), (930, 0, 66, 1002796120741), (680102, 2, 14839, 1873454167281), (1554129, 6, 10483, 1558147210836), (1964402, 8, 6434, 1312848275685), (1988658, 8, 8132, 1410628302139), (1119, 0, 79, 1003347792754), (930, 0, 66, 1002796120741), (1119, 0, 79, 1003347792754), (943031, 4, 475, 1020298788777)]
/-- Over 10^10: counter search; then `a0 b0 a2 b2 zF`. -/
def SrN : Nat → Nat | 0 => 11575610707 | 1 => 11898931406 | 2 => 11575610707 | _ => 11940694146
def ab : List Nat := [11513651362993, 419002, 1043239133489939, 7569037262227, 119848359652]
/-- Potential after `j` rejected positions, over 10^6. -/
def U : List Nat := [20321678867, 20407611519, 20494273960, 20581675530, 20669825725, 20758734206, 20848410802, 20938865510, 21030108504, 21122150135, 21215000935, 21308671624, 21403173111, 21498516501, 21594713094, 21691774398, 21789712125, 21888538202, 21988264773, 22088904203, 22190469085, 22292972247, 22396426747, 22500844478, 22605869158, 22618507702, 1000000]
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11779288427085613129952365, 85744844971272583548217794963629914601859190), (11779514717610127693201547, 85728796484457853971430035053517745557060731), (11946088842590482519274141, 74694159082460324008533967906807430700376013), (14135146112502735755942839, 12214895675368288588757502201831101958258721), (14135417661132153231841856, 12212152276535811030159769649034603522384412), (14335306611108579023128969, 10351042922864891422765080849709402962419106), (16962175335003282907131406, 1178441025337489981836167056221172419012439), (16962501193358583878210228, 1178123426772128591613787615167594038719283), (17202367933330294827754763, 966097748840157360488501145092126106085443)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 44
def kap : Nat → Nat | 0 => 7185920937 | 1 => 4311552562 | _ => 2586931538
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 26
def MN : Nat := 121
def SN : Nat := 99999

/-! ### Trees and codes -/
theorem tree_full : ∀ l < 4, deep l % 2 = 0 ∧ deep l / 2 + (N l - deep l) = 2 ^ (ht l - 1) ∧ N l % 4 = 0 := by decide +kernel
/-- `Sheet.counts`; words without the staggered 3-chain rule fail `FoldOK`. -/
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l := by decide +kernel
/-- Number of folded pairs (`foldM`). -/
def fM (l : Nat) : Nat := (L l - 3 + 1) / 2
/-- Failing 3-chain digit triples for staggered offsets 0, 3, 6 mod `m`. -/
def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))
def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum
/-- Words of 3 failing absorbing digits and `n` digits below `w` with digit sum `v`. -/
def coef2 (m w n v : Nat) : Nat :=
  (((List.range (3 * m)).map fun a => badCnt m a * 2^(160*a)).sum * ((2^(160*w) - 1) / (2^160 - 1)) ^ n) / 2^(160*v) % 2^160
theorem rule_counts : ∀ l < 4, fM l < w l - 1 ∧ ((List.range 3).map fun j => (L l - 3).choose j * coef2 (fM l) (w l - 1) (L l - 3 - j) (V l - j*(w l - 1))).sum + NS l =
  ((List.range 3).map fun j => (L l).choose j * coef (w l - 1) (L l - j) (V l - j*(w l - 1))).sum := by decide +kernel
def KH : Nat := 2^24 / A
/-- `Sheet.carries`, `BudVSkip.carry_room`, `RedBillMass.wots_numbers` -/
theorem carries : ∀ l < 4, 0 < CT l * NX l ∧ CT l * NX l ≤ A * 2^120 ∧ A * 2^120 < (CT l + 1) * NX l ∧ KH * CT l * NX l < 2^144 - 1 := by decide +kernel
/-- `Sheet.caps` and `htMaxCtr_lt` -/
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := by decide +kernel
/-- `UnsentLeak3.dead`: a search fails with chance at least `4^-24`. -/
theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
/-- **Room for short lists**: 100 more offers take off at least 1/600 of `2^-B`, and the lists fail with at most `2^-10` of it. -/
theorem room : ∀ l < 3, B (l+1) + 10 ≤ ER l ∧ 2^144 ≤ KH * NS (l+1) * 57000 ∧ (56999^100 : Nat) * 600 ≤ 599 * 57000^100 := by decide +kernel
/-- `dead_room` and `room` for the few-time tops and layer 0 (`Unsent0Law`: `dead0`, `fail0`, `count0`). -/
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 31 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 45000 ≤ 2^144 := by decide +kernel
/-- `Sheet.skips`, `BudFLeaf:79` -/
theorem skips : ∀ l < 4, (NX l - NS l) * 10^7 ≤ q l * NX l ∧ NS l ≤ NX l := by decide +kernel

/-! ### Digest -/
def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def npos : Nat → Nat
  | 0 => 2^18 * (deep 1 * deep 3)
  | 1 => 2^18 * (deep 1 * (N 3 - deep 3) + (N 1 - deep 1) * deep 3)
  | _ => 2^18 * ((N 1 - deep 1) * (N 3 - deep 3))
/-- The powers of two in `Z1` and `Z3` go to the raw bits. -/
def base : Nat := O1 * O3 * 255*255*255
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
/-- `Sheet.digest`, `Params.hmsg_constants`, `DigestProof.rads` -/
theorem digest : Z1 = 2^T1*O1 ∧ Z3 = 2^T3*O3 ∧ RAW = 18+T1+T3+52 ∧ RAW + W1 + W2 + W3 = 256 ∧ K_MSG = Q1 * Q3 / T_MSG ∧
  0 < Q1 ∧ 0 < Q2 ∧ 0 < Q3 ∧ 0 < K_MSG ∧ W1 < 64 ∧ W2 < 64 ∧ W3 < 64 ∧ Q1 * base < 2^W1 ∧ Q2 * 255^6 < 2^W2 ∧ Q3 * 255^6 < 2^W3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
/-- `BudVDigest.acc_nat`, `Security.sheet_acc` -/
theorem acc_nat : 2^RAW * base * 255^12 * (Q2 * K_MSG) = Z * (2^52 * 255^15) * (Q2 * K_MSG) ∧ 0 < acc ∧ acc ≤ 1 := by decide +kernel

/-! ### Size -/
theorem carried : A * 2^(120 - (mb.getD 3 []).getD 0 0) ≤ T_MSG * (THI * 2^TLO) ∧ ∀ l < 4, A * 2^120 ≤ CT l * (CHI l * 2^CLO l) := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
/-- Raw bits: salt, 133 chain values, path nodes less the matched bits, few-time top with 16 owners, carried remainders. -/
def rawBits : Nat := 97 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) +
  (120*4 - ((mb.getD 4 []).take 3).sum - 3) + TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def small : Nat := H1 * A^132 * A^(8+9+8+7+4) * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
/-- **Size**: 0.03 bit to spare, and one byte less does not fit. -/
theorem wire : 2^rawBits * small * 101 ≤ 2^(8*SZ) * 100 ∧ ¬ 2^rawBits * small ≤ 2^(8*(SZ-1)) := by decide +kernel
/-- A shallow leaf of layer 1 or 3 has no last matched level; the few-time top then has one level more, with 4 matched bits too. So every route sends the same number of bits. -/
theorem routes : (mb.getD 4 []).drop 3 = [4, 4] ∧ (mb.getD 1 []).getLastD 0 = 4 ∧ (mb.getD 3 []).getLastD 0 = 4 ∧ (∀ i < 5, (mb.getD i []).length = (ls.getD i []).length ∧ R i < 2^7) ∧
  ∀ i < 4, (mb.getD i []).length + 2 = ht i := by decide +kernel

/-! ### Calls of verify and keygen -/
def verifyCalls : Nat := 2 + (40 + 37 + 12*34 + 47) + (9+10+9+9) + 4*1 + (V 0+V 1+V 2+V 3)
/-- **Verify calls**: 2,262 of 2,262. -/
theorem verify : verifyCalls = 2262 ∧ verifyCalls * 5024 ≤ 4121 * SZ ∧ ¬ (verifyCalls + 1) * 5024 ≤ 4121 * SZ := by decide +kernel
/-- Calls of a tree without the search. -/
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prf (N l) + (N l - 2)
def keygen : Nat := tree 3 + 1
/-- **Keygen**, 726 calls to spare. -/
theorem keygen_ok : keygen + XK + 726 = BUDGET_KEYGEN := by decide +kernel

/-! ### Charges per hash call -/
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
def PF : Nat := A * 2^121 - PSUB
/-- Guard step 1 is the smallest radix that fits (`Sheet.charges`, `RedBillSite.seed_guard`). -/
theorem guard : (1:ℚ)/(H1*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ ¬ (1:ℚ)/((H1 - 1 : Nat)*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ A < H1 ∧ H1 < 256 := by decide +kernel
/-- `RedBillSite`: `chain_chain`, `start_chain`, `merkle_sq`, `wots_sq`, `chain_merkle`, with no doubled node. -/
theorem charges : (2:ℚ)*(1/(A*2^121) + 1/2^185) ≤ c ∧ (1:ℚ)/PF + 1/(A*2^121) + 1/2^185 ≤ c ∧
  (1:ℚ)/(A*2^120) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧ (KH:ℚ)/2^144 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧
  (1:ℚ)/(A*2^121) + 1/2^185 + (1/(A*2^120) + 1/2^184) ≤ c + c/2 ∧ 0 ≤ c ∧ c * 2^127 ≤ 1 := by decide +kernel
/-- **Matched siblings**: the charge `(1 + LMAX^2/M)/M` of `matched_law` in `Match/Law.lean`, with `M = A * 2^120`. -/
theorem matched_charge : (∀ i < 5, ∀ d < 9, (ls.getD i []).getD d 0 ≤ LMAX) ∧
  (1:ℚ)/(A*2^120) * (1 + LMAX^2/(A*2^120)) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c := by decide +kernel

/-! ### Chain starts (`RedBias`) -/
def groups : Nat := 2^28 * (N 0 / 4) + 2^18 * (N 1 / 4) + 2^9 * (N 2 / 4) + N 3 / 4
/-- All groups have 4 leaves, 5 calls and 9 coefficients. -/
theorem bias : PF < A * 2^121 ∧ 88 < PF ∧ PF^9 * 2^126 ≤ 2^(256*5) ∧ groups * 2^89 * 2 ≤ 2^126 := by decide +kernel

/-! ### Failed leaves (`TailNum`, `Tail`) -/
def nLeaf : Nat → Nat | 0 => N 3 * N 2 * N 1 * N 0 | 1 => N 3 * N 2 * N 1 | 2 => N 3 * N 2 | _ => N 3
def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
theorem tail0 : 3*nLeaf 0*10000 ≤ 9978*fs 0*2^B 0 ∧ 9978^320*2 ≤ 10000^320 ∧ 164 ≤ fs 0/320 ∧ fw 0 = fs 0 := by decide +kernel
theorem tail1 : nLeaf 1^fs 1*2^28 ≤ Nat.factorial (fs 1) * 2^(B 1*fs 1) ∧ nLeaf 1^fw 1*2^164 ≤ Nat.factorial (fw 1) * 2^(B 1*fw 1) := by decide +kernel
theorem tail2 : nLeaf 2^fs 2*2^33 ≤ Nat.factorial (fs 2) * 2^(B 2*fs 2) ∧ nLeaf 2^fw 2*2^164 ≤ Nat.factorial (fw 2) * 2^(B 2*fw 2) := by decide +kernel
theorem tail3 : fs 3 = 1 ∧ fw 3 = 6 ∧ (N 3 : ℚ) * pL 3 ≤ 27/32/2^25 ∧ (Nat.choose (N 3) 6 : ℚ) * pL 3^6 ≤ 1/2^161 := by decide +kernel
/-- `hsmall` of `TailNum.tail_with_cap`. -/
theorem skip_small : ∀ l < 3, (fw l : ℚ) * (2^B l * (q l / 10^7)^14) ≤ 1/2 ∧ fs l ≤ fw l := by decide +kernel
/-- Largest weight behind one leaf (`Tail.bw`), and the weight left to a key of the strong and of the weak tier. -/
def bw : Nat → Nat | 0 => 36 | 1 => 512*36 | 2 => 512*Z1*6 | _ => 2^18*Z1*6
def Zm : Nat := Z - (bw 0*(fs 0-1) + bw 1*(fs 1-1) + bw 2*(fs 2-1) + bw 3*(fs 3-1))
def Zw : Nat := Z - (bw 0*(fw 0-1) + bw 1*(fw 1-1) + bw 2*(fw 2-1) + bw 3*(fw 3-1))
/-- `Sheet.tails`, `Tail.loss_strong`, `Tail.loss_weak`, `CenStrong.Zw_le` -/
theorem tails : 2/2^164 + 2/2^28 + 2/2^33 + 27/32/2^25 ≤ (1/2^24 : ℚ) ∧ 3*(2/2^164) + 1/2^161 ≤ (1/2^160 : ℚ) ∧ 36 < Zw ∧ Zw ≤ Zm ∧ Zm ≤ Z ∧
  Zm + (bw 0*(fs 0-1) + bw 1*(fs 1-1) + bw 2*(fs 2-1) + bw 3*(fs 3-1)) ≤ Z ∧ Zw + (bw 0*(fw 0-1) + bw 1*(fw 1-1) + bw 2*(fw 2-1) + bw 3*(fw 3-1)) ≤ Z := by decide +kernel

/-! ### Completeness -/
/-- `Sheet.fresh`, `BudFPat.Z_pF` -/
theorem fresh : ∀ l < 4, (NS l^14 + (NX l - NS l)^14 * 2^B l) * Z ≤ wt l * (2^B l * NS l^14) ∧ (Z : ℚ) * pL l ≤ wt l := by decide +kernel
def Nc : Nat → Nat → Nat | 0, _ => 1 | n+1, j => (25*36 + wt 0 + wt 2 + wt 3 + 512*36*j) * Nc n j + wt 1 * Nc n (j+1)
theorem goodpos : (2/32*(6*N 3/Z3) + 2/32*(6*N 3/Z3)*(6*N 1/Z1) : ℚ) ≤ 3/16 ∧ 299 ≤ (33-7)*(N 3/32) := by decide +kernel
/-- `Sheet.rejcap`, `BudFTab.cap_num` -/
theorem rejcap : Nc 26 0 * 2^483 ≤ (Z - 3*Z/16)^26 ∧ Z - 3*Z/16 ≤ Zw := by decide +kernel
/-- `Sheet.fuel`, `BudFTab.fuel_num` **with 340 in place of 400**, as in 2,762 (here 468, so 400 is true too). `fuel_aux` needs only `e^-340 ≤ 2^-483`: `fuel_exp`. -/
theorem fuel_exp : 2^483 * 10^340 ≤ 27^340 := by decide +kernel
theorem fuel : (340:ℚ) ≤ 2^26 * (13/16) * acc ∧ 340 * 2^256 ≤ 2^26 * (Zw * (2^52 * 255^15 * (Q2 * K_MSG))) := by decide +kernel

/-! ### Shapes, hard caps and failure of the searches (`SkelSearch.shape`, `SignerCaps`) -/
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one)
open ShrincsGolfCandidate.Match.Caps
def shape (t nd : Nat) : Nat → Nat → Nat → Shp
  | 0, _, _ => .tip (R t)
  | m + 1, d, i => if m = 0 ∧ nd ≤ 2 * i then .tip (R t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then (if t = 4 then 3 else 0) else (mb.getD t []).getD d 0) (if d = 0 then (if t < 3 then mT t else if t = 3 then 1 else mF) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
/-- Layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def tr (i : Nat) : Shp := if i < 4 then shape i (deep i / 2) (ht i - 1) 0 0 else shape 4 (2^i) i 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2
/-- **Hard caps**; all below the keygen budget, as the cost proof needs. -/
theorem hard_values : (List.range 7).map (fun i => hard2 (tr i)) = [123384, 152420, 123636, 101364, 59416, 66232, 74680] ∧
  (∀ i < 7, hard2 (tr i) ≤ BUDGET_KEYGEN ∧ sqs (tr i) ≤ 2^40) ∧ (∀ i < 3, hard2 (tr i) ≤ HB i) ∧ ∀ i < 3, hard2 (tr (4+i)) ≤ HB 3 := by decide +kernel
/-- **`TIMES` = 2^21** covers every search. -/
theorem times : (∀ l < 3, mT l + hard2 (tr l) ≤ 2^21) ∧ ∀ i < 3, mF + hard2 (tr (4+i)) ≤ 2^21 := by decide +kernel
/-- `jt_le` for lists up to 16,000. -/
theorem jt_big (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 176) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (2 ^ b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a1 : (1 : ℝ) / 2 ^ 126 * pE b m n ≤ 1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10)) := mul_le_mul_of_nonneg_left ((pE_le b m n).trans h2) (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (176 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (176 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

/-- `jt_big` for a search that may fail more often: no second certificate. -/
theorem jt_small (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 80) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have p1 : pE b m n ≤ 1 := (pE_le b m n).trans (by unfold pT; exact pr_le_one _)
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * 1) := by gcongr
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (80 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (80 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

theorem s0_0 : jt (1 / 2 ^ 126) 6 7476 859226 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7476 859226 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7476 859225 668818 4084 395 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1455 7476 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1455 7476 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1455 7475 35879 3780 47 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 9 961 1455 ≤ 1 / 2 ^ 40 :=
  jt_small 9 961 1455 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 961 1454 10560 3388 40 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 403 961 ≤ 1 / 2 ^ 40 :=
  jt_small 7 403 961 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 403 960 22010 3367 40 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 201 403 ≤ 1 / 2 ^ 40 :=
  jt_small 6 201 403 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 402 24550 3162 41 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 112 201 ≤ 1 / 2 ^ 40 :=
  jt_small 5 112 201 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 112 200 29901 3051 44 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 5 92 112 ≤ 1 / 2 ^ 40 :=
  jt_small 5 92 112 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 92 111 24322 2777 41 40 (by decide +kernel))
theorem s0_z92 : jt (1 / 2 ^ 126) 0 11 92 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 92 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7603 892151 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7603 892151 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7603 892150 920131 4074 533 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1471 7603 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1471 7603 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1471 7602 36917 3771 48 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 9 972 1471 ≤ 1 / 2 ^ 46 :=
  jt_small 9 972 1471 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 972 1470 10862 3359 40 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 409 972 ≤ 1 / 2 ^ 46 :=
  jt_small 7 409 972 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 409 971 22831 3344 40 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 205 409 ≤ 1 / 2 ^ 46 :=
  jt_small 6 205 409 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 205 408 25459 3148 41 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 5 116 205 ≤ 1 / 2 ^ 46 :=
  jt_small 5 116 205 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 116 204 31467 3042 45 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 72 116 ≤ 1 / 2 ^ 46 :=
  jt_small 4 72 116 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 72 115 41015 3047 50 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 63 72 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 72 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 71 35400 2838 47 46 (by decide +kernel))
theorem s1_z63 : jt (1 / 2 ^ 126) 0 10 63 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z72 : jt (1 / 2 ^ 126) 0 10 72 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 72 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 6485 1293503 ≤ 1 / 2 ^ 51 :=
  jt_small 5 6485 1293503 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 6485 1293502 1365304 4086 777 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 1932 6485 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1932 6485 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1932 6484 22078 3704 40 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 9 1104 1932 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1104 1932 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1104 1931 12528 3418 40 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 436 1104 ≤ 1 / 2 ^ 51 :=
  jt_small 7 436 1104 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 436 1103 24830 3364 41 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 213 436 ≤ 1 / 2 ^ 51 :=
  jt_small 6 213 436 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 213 435 26857 3156 42 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 119 213 ≤ 1 / 2 ^ 51 :=
  jt_small 5 119 213 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 119 212 32500 3052 45 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 75 119 ≤ 1 / 2 ^ 51 :=
  jt_small 4 75 119 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 118 42946 3056 51 51 (by decide +kernel))
theorem s2_z75 : jt (1 / 2 ^ 126) 0 10 75 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1492 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 8 1492 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1492 7182 44451 3642 52 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1490 7182 44220 3645 52 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 543 1492 ≤ 1 / 2 ^ 140 :=
  jt_big 7 543 1492 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 543 1491 35657 3319 47 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 541 1491 35387 3323 47 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 274 543 ≤ 1 / 2 ^ 140 :=
  jt_big 6 274 543 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 274 542 38640 3129 49 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 272 542 38261 3131 49 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 134 274 ≤ 1 / 2 ^ 140 :=
  jt_big 4 134 274 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 273 78615 3381 71 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 273 77554 3378 70 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 115 134 ≤ 1 / 2 ^ 140 :=
  jt_big 4 115 134 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 115 133 65591 3172 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 113 133 64557 3166 63 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 112 115 ≤ 1 / 2 ^ 140 :=
  jt_big 4 112 115 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 112 114 63478 3123 62 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 110 114 62446 3117 62 100 (by decide +kernel))
theorem s3_z112 : jt (1 / 2 ^ 126) 0 12 112 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 112 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z115 : jt (1 / 2 ^ 126) 0 12 115 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 115 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6308 605421 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6308 605421 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6308 605420 492838 4087 298 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1891 6308 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1891 6308 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1891 6307 20689 3745 40 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1077 1891 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1077 1891 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1077 1890 11694 3490 40 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 156 1077 ≤ 1 / 2 ^ 36 :=
  jt_small 4 156 1077 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 1076 91344 3702 78 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 75 156 ≤ 1 / 2 ^ 36 :=
  jt_small 4 75 156 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 155 42568 3171 51 36 (by decide +kernel))
theorem s4_t75 : jt (1 / 2 ^ 126) 3 114 75 ≤ 1 / 2 ^ 80 :=
  jt_small 3 114 75 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 114 74 121801 3446 94 80 (by decide +kernel))
theorem s4_t156 : jt (1 / 2 ^ 126) 3 114 156 ≤ 1 / 2 ^ 80 :=
  jt_small 3 114 156 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 114 155 126019 3541 97 80 (by decide +kernel))
theorem s4_t1077 : jt (1 / 2 ^ 126) 3 114 1077 ≤ 1 / 2 ^ 36 :=
  jt_small 3 114 1077 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 114 1076 140677 3795 105 36 (by decide +kernel))
theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7476, 859226, 1461501637330902918203684832716283019655932542976), (8, 1455, 7476, 1461501637330902918203684832716283019655932542976), (9, 961, 1455, 1461501637330902918203684832716283019655932542976), (7, 403, 961, 1461501637330902918203684832716283019655932542976), (6, 201, 403, 1461501637330902918203684832716283019655932542976), (5, 112, 201, 1461501637330902918203684832716283019655932542976), (5, 92, 112, 1461501637330902918203684832716283019655932542976), (0, 11, 92, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z92.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7603, 892151, 22835963083295358096932575511191922182123945984), (8, 1471, 7603, 22835963083295358096932575511191922182123945984), (9, 972, 1471, 22835963083295358096932575511191922182123945984), (7, 409, 972, 22835963083295358096932575511191922182123945984), (6, 205, 409, 22835963083295358096932575511191922182123945984), (5, 116, 205, 22835963083295358096932575511191922182123945984), (4, 72, 116, 22835963083295358096932575511191922182123945984), (4, 63, 72, 22835963083295358096932575511191922182123945984), (0, 10, 63, 1), (0, 10, 72, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z63.trans (by norm_num), s1_z72.trans (by norm_num)⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 6485, 1293503, 713623846352979940529142984724747568191373312), (9, 1932, 6485, 713623846352979940529142984724747568191373312), (9, 1104, 1932, 713623846352979940529142984724747568191373312), (7, 436, 1104, 713623846352979940529142984724747568191373312), (6, 213, 436, 713623846352979940529142984724747568191373312), (5, 119, 213, 713623846352979940529142984724747568191373312), (4, 75, 119, 713623846352979940529142984724747568191373312), (0, 10, 75, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z75.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1492, 7183, 1152921504606846976), (7, 543, 1492, 1152921504606846976), (6, 274, 543, 1152921504606846976), (4, 134, 274, 1152921504606846976), (4, 115, 134, 1152921504606846976), (4, 112, 115, 1152921504606846976), (0, 12, 112, 1), (0, 12, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z112.trans (by norm_num), s3_z115.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (3, 114, 75, 1329227995784915872903807060280344576), (3, 114, 156, 1329227995784915872903807060280344576), (3, 114, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314240 (by decide +kernel)).trans ?_
  norm_num
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (3, 114, 75, 1329227995784915872903807060280344576), (3, 114, 156, 1329227995784915872903807060280344576), (3, 114, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (3, 114, 75, 1329227995784915872903807060280344576), (3, 114, 156, 1329227995784915872903807060280344576), (3, 114, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
  norm_num
/-- **Failure of the searches that stop the signer**: only the top tree (`TreesOk`), with the `2^-146` of `BudFTab.table_le`. -/
theorem fail_sum : errF (1/2^126) (tr 3) ≤ 1/2^132 ∧ (1/2^132 + 1/2^146 : ℝ) ≤ 1/2^128 := ⟨err3, by norm_num⟩
/-- Trees 0 to 2: failure of the lists (`room`). -/
theorem list_fail : ∀ l < 3, errF (1/2^126) (tr l) ≤ 1/2^ER l := by
  intro l hl
  interval_cases l
  · exact err0
  · exact err1
  · exact err2
/-- Few-time tops (`room0`, `Unsent0Num.err0`). -/
theorem top_fail : ∀ i < 3, errF (1/2^126) (tr (4+i)) ≤ 1/2^31 := by
  intro i hi
  interval_cases i
  · exact err4
  · exact err5
  · exact err6

/-! ### Signing moment (`BudNum`; hard caps only below an old leaf of layer 1) -/
/-- Calls of one group of owners, as `Sheet.tr`. -/
def tr9 (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2
/-- `Sheet.FS` with the new middle code. -/
def FS (u : Nat) : Nat := u - 2 + u*(tr9 [4,6,8,8] 16 + 1) + min (16*u) 512 * tr9 [6,7,7,4] 16 + 12*512*tr9 [8,8,6] 8 + 512*154
/-- Opening a leaf of the top tree runs the whole leaf: absorbing chains need the ends of all ordinary chains. The trees of layers 0 to 2 and keygen run
every leaf anyway, with the opened values saved on the way. -/
def opC : Nat := L 3 * (w 3 - 1) + 1 + 5
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + 5
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3]
theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : Nat) : ℚ := SrN l / 10^10
/-- Offers to the message hash of layers 0 to 3 (`x z / y` in `MoU_le`). -/
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) : ℚ := z (4+l)
/-- Most calls of a failed search below layer `l`: a few-time top (layer 0; its owners are in `z 1` to `z 3`), or a tree with its leaves. -/
def zC (l : Nat) : ℚ := z (8+l)
def f (l : Nat) : ℚ := sib l * zC l * pL l
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6
theorem affine : Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 0 ∧ Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*f 3 + f 2) + f 1) + f 0 ≤ k 1 ∧
  zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 2 ∧ zC 0*(zC 1*(Sr 2*zT 1*f 3 + f 2 + sib 1) + sib 0) ≤ k 3 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + k 4 * (k 0 + k 1 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (z 15 * (k 2 + k 3 * Uq (j+1))))) ≤ Uq j := by decide +kernel
/-- **Signing moment**: 1,748 calls to spare. -/
theorem moment : z 0 * ZR * Uq 0 ≤ 2^16 := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l ∧ 1 ≤ zC l ∧ 1 ≤ sib l ∧ 0 ≤ f l) ∧ (∀ j ≤ 26, 1 ≤ Uq j) ∧ (∀ i < 5, 0 ≤ k i) ∧
  (∀ s < 3, z (1 + s) ≤ z 15) ∧ 0 ≤ ZR := by decide +kernel


/-! ### Cycles and memory of the searches (`SrSum.msSum`, `IfaceSign`, `SrTabs`) -/
def srt (m : Nat) : Nat := Nat.clog 2 m * (16*m + 21) + 36*m
def tailC (m u : Nat) : Nat := srt m + 50*u + 60
def wS : Shp → Nat → Nat
  | .tip r, z => 130*r + (4*r + tailC r r + 20) + 3*z + 1
  | .join b n l r, z => 130*(2*n) + 110*(2*l.cap) + (140*l.cap + 110*n + tailC (2*n) n + 120) + 3*z + 15 + wS l 1 + wS r (2^b)
def twS : Shp → Nat | .tip r => srt r + 28 | .join _ n l r => srt n + 28 + twS l + twS r
/-- Buckets: `MS_TAB` to `MS_TAB_END`. -/
def TAB0 : Nat := 0x5b8000
def TAB1 : Nat := 0xdd3000
def msSum (i tips : Nat) : Nat := match tr i with
  | .tip _ => 0
  | .join b _ l r => 29 + 3*12288 + 10*((TAB1 - TAB0)/64) + 126 + wS l 1 + 76*l.cap + wS r (2^b) + 76*r.cap + twS l + twS r + 74*tips + 43*l.cap + 60
/-- Own cycles of a search. -/
def msCyc : Nat → Nat | 0 => 79000000 | 1 => 94000000 | 2 => 80000000 | 3 => 67000000 | _ => 53000000
theorem cycles : msSum 0 256 + 4000000 ≤ msCyc 0 ∧ msSum 1 496 + 4000000 ≤ msCyc 1 ∧ msSum 2 256 + 4000000 ≤ msCyc 2 ∧ msSum 3 206 + 3000000 ≤ msCyc 3 ∧
  ∀ i < 3, msSum (4+i) (2^(4+i)) + 4000000 ≤ msCyc 4 := by decide +kernel
/-- Hash blocks and own cycles as in `IfaceSign`, with the 214,173 cycles for 4 leaves of 2,766. -/
def trBl (i : Nat) : Nat := N i/4 * (4*(L i*(w i - 1) + 1) + 5) + hard2 (tr i)
def trCyc (i : Nat) : Nat := N i/4 * 214173 + 1000
/-- **Allowed** own cycles per offered pair; the program needs about 65 (`mprog`). -/
def PC : Nat := 80
def hsBl : Nat := (mT 0 + mT 1 + mT 2) + 3 + (trBl 0 + trBl 1 + trBl 2) + (sibC 0 + sibC 1 + sibC 2) + 5 + 926
def hsCyc : Nat := PC*(mT 0 + mT 1 + mT 2) + 4*300000 + trCyc 0 + trCyc 1 + trCyc 2 + 46 + msCyc 0 + msCyc 1 + msCyc 2
def bgBl : Nat := 988616 - 88584 - (Sheet.FS 64 - FS 64) + hard2 (tr 6) + mF + 1
/-- **Allowed** own cycles for the weighted middle words of one digest, on top of the old decoder: at most 12 look-ups in a table of 255 bytes. -/
def DEC : Nat := 1000
/-- **Signing cycles**: below 63.5e9 of 68.72e9. -/
theorem sg_sum : 2^26*260 + 26*(130*bgBl + PC*mF + DEC + 90000000 + msCyc 4 + 130*hsBl + hsCyc + 2000) + 130*trBl 3 + trCyc 3 + msCyc 3 + 127000 ≤ 63500000000 ∧ 63500000000 < 2^36 := by decide +kernel
/-- **Verify cycles** with the 250,200 own cycles of 2,762 and `DEC`. -/
theorem vf_sum : 130*verifyCalls + 250200 + DEC ≤ 200*SZ := by decide +kernel
/-- Bytes for entries and for buckets of search `i` with `m` levels. -/
def entB (t m : Nat) : Nat := ((List.range m).map fun d => 2^(d+1) * 24 * (if d + 1 = m then R t else max (R t) (2 * (ls.getD t []).getD d 0))).sum
def bktB (t m : Nat) : Nat := ((List.range m).map fun d => (if d = 0 then 1 else 2) * 2^(d+1) * 8 * 2^((mb.getD t []).getD d 0)).sum
/-- **Memory**: all searches fit; lists fit the work arrays (8,704 at depth 1, 4,096 for a doubled list at depth 2 and below). -/
theorem memory : (∀ t < 5, 0x190000 + entB t ([8, 9, 8, 8, 6].getD t 0) ≤ TAB0 ∧ TAB0 + bktB t ([8, 9, 8, 8, 6].getD t 0) ≤ TAB1) ∧ TAB1 ≤ 16690000 ∧
  ∀ t < 5, (ls.getD t []).getD 0 0 ≤ 8704 ∧ ∀ d < 8, 2 * (ls.getD t []).getD (d+1) 0 ≤ 4096 := by decide +kernel
/-! ### Tables of the weighted code (`CodeW.tableFacts`) -/
def Mt : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mt
def Mf : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mf
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Pu
/-- Firewall gap `CodeW.Fire.tabN` (`CodeWFireTab.lean`, branch `match`), over 2^300. -/
def Gt : List (List Nat) := [[0, 70276892469914307950732254996736423226, 2300600410274852657786403250047070999982, 43896878364947057989275227963391624630757, 636981008518930746497748064778271147814381, 8087183526567081359743327497383887764635035, 89145545637776856515835508988941379279600993, 890195841612960000809313155044855968430384437, 8271748751571621791289751025846903395426421218, 39327825897919278054070403114030937145357012291, 185916429124465919841381030708426407315381194146, 893478610724536567785872972170871852586440479769, 4488683316042162468740169340511622172528352579618, 24136506308419889035119629141949200406168659200352, 127672116881283185714775445130877132726146993335777, 561472651858696539229266256208042614366820664735177, 2127119355994593659150053048588963678883080852960992, 6900912986881490035773668483842417693824620262237082, 22174912757910707137342686627745234650360710076902839, 70588775256789759011627971779702947808574620955195715, 222622959564215195690893923040057595552285618523151505, 695603664103755214600466247124596109115195886257449320, 2153212600347628391327961307780929806229541017840180823, 6605230088397813226118756998909251604211084791839825200, 19928719802314374800389567854388106522581908259123088449, 54983949853748148678724005399129957474624605996518914720, 140760575537666202346592120724719388020170804751533778676, 338768044580218293852259953416625648165872946901073618600, 774016922688078723913075513870741527600847337421060591946, 1695836840057409784258187788256051296361370473477332845922, 3685609571280926645791260070681357800154120299853509090546, 7948950725687869783287216784376585300146731735821523332050, 17019498156798097197957439114752449651629594977723770679089, 36133898689500343421064173425454561749950657243354016816317, 75816157742901087781890773263947702213328178263352918583351, 158082519964773650448701463698961796378336646317647772578180, 327649050390945611033962772086972810736147909901635122693342, 657508956088098557209568176323026452497249909394716220939312, 1279926928214928005320350388481291441509388692365538862612141, 2438994549713638650965997535927752412274381573416911154620858, 11008036259852759410023239656117944997689569609522090898395700, 15860447030053165898413365163091015297389457694714846627732172, 27970724370611532700192865666804463155417021928153938006056233, 73953176995901856509994936733172526379119759091434734558335282, 353020146018755166099843529769384549973635627150019676454684129, 1321339685339365435787967052352744585933833637979504233504563897, 5505063023113177684227400878768591792730249258724257343653157620, 23042518433108635761504022822543760272404999081477925236958426970, 96222130340726559271618128715377435324417243961360328837588676659, 371454180719407675041768704149434311989436114950080702473563696402, 1391533987607648981014581028095038099304278165606133190405134678868, 5030457781495969826408888168419287308973539885141529320431049008715, 17539904491578967211905118493196386472905799429089121729015584975359, 59166206618107429821217169051080649900412309433076812540334554227258, 194027335297386947592706356537642896053739421077729542140300085683111, 620823215937935042345757840562510015556120277457989390671426106959697, 1941073907598122787977828451655664609404708511291066177179333049728491, 5936981170396368043669739982251492207442171399886771992720864100068303, 17784745927288474840389800629704897519161358104912763016190192669896851, 52226599457360298217738554524159224687819740503326314035182796597944268, 150469657963909165349990386270483489549321771415073060823876951655698928, 421833928882333317646253885122960095375418651544649765148250152476375293, 1152114500339721017719098715435917240580233559929427477224976588500882743, 3069319435337084875989002287564053989527453923554253060546735538496868504, 8037483373451087672717446510403156091654068493849858678039339101953263275, 20446022555596749442614767669327141004469139156697470473369660162212701962, 51191262966449165016075201631646478980474142480251621807101217732516855518, 126380942957775346314633303130789985468231363889981898983682141854799704639, 307768922601182501592904815148023046212532871591350746449784921702603429188, 739689348060649025845753245587190253586591760653404562509281954197010638044, 1755533009463690803929667081931168973823373744574379688681013926406195612815, 4116699241927074191460254228048407772373068162032149543047443616182989803679, 9540476046545394401538312173779216653603182993174577956518860216314641836946, 21696551042216706357562967731281923521721711122477390969210843113976226389155, 48603913257987877348489227140160627456742892850367272902777999242163290098762, 108247548578765330735468589998886172376671233989858444326825886129324477429184, 269204053275189964687542662467224027151257225981473911330555124611800969853047, 1739303999290544166830793919954411754624541154873188227438786439102022098561731, 38949379880251905993952403756496894603083106448052130415092834873135659733421826, 988077649508895076000716540930038553200855405006477087620083325151963287189762346, 21738954812208062065341479603530384683388461815208250226801430379852825405116912952, 405569564344516478342077489979328402603876927031128043299445052659663024682309730176, 6400363814639811067960749178270984285582215345179462193993939334986047132036197704438, 85302621743439294875867103746770243229645504619066493001366804838330193652859074173977, 957035949578318737312101011091314598134409973197924822686842788892153300825691868803588, 8969909044565271084346531483630632540437046906710417514925323330679166480697128886207504, 69742267020103858138267436151067292619579909856503501324144351587159702351917791669311178, 435331415149734263616525206094522441636816651180292742942580972216987289428165397601974592, 1932087208751102044517623681808918173441544903542947256871143976577610608840166333478018464, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 19490008291859748157637933103501400081, 605106950682408590555134280127808146450, 11120845198495769847319784981133854916133, 156682485307700950575989810330957059514606, 1941495687787710286476443313625708394805852, 20965848089152233701300125540586907547283728, 205695329654377421727910688158003682708018698, 1882200925400288174152915189902675949736551678, 8829297911544261996551837950520403609787753965, 41247615772774546268192841849372077402665941030, 196162906630084866098117114509388733682488517800, 976383916080082773962218293251591371131986049994, 5207123698803732509225298967287288432020256361051, 27342691359169413532347101511406468679077227878731, 119467847378179695451217257826775394571799435094353, 449996846630153103646887308175088273407212887009048, 1452463212779154697811486095360588830043675503561886, 4646217348193164014105525202657632249629222989239408, 14731471301889617818606060403099561558795751050437281, 46298400002420255862043543669175904767051676408838823, 144223968521279956298819526304779577799470015260079387, 445265938732097611428514491780350840235982918393686111, 1362825230806272326426390494399447253015210510853487144, 4103937438807698604600571457066820132424207669455773549, 11304828430712416119506345048744224201515854679957551751, 28902983571846389549552829510153108552551410238614138739, 69488812190528305123210130803706128735548444024873009255, 158643445668696773454990411662272210533457198792556355625, 347388462675059170689184794241352223229600219093049577410, 754733141255124641231679368394101696670972548857985856785, 1627545403623604167856059948504056541646786430380698237118, 3484894209051763367764340595321416956807975315563820985136, 7400344255640693515977684462684958742580234221070694620057, 15533270101465019091840777170460524699219048484583297131622, 32405533093935933659651387038145510211203197964987386323839, 67220069163005443614000973341945766113102480337182973591825, 135158702091538271562246124589330061120754202387511289215513, 265143455358649834331248125129235078185456554889815143232175, 522095946159684020823672007951323609447578389556770536431415, 2438024978280062123403084537932230723434249971173063130140294, 4396522192008060134627890748461461546261842492861130090492168, 12635423526082512119047363344934442416240628206858060869906091, 53431128167619851686237330445051586941361469199930637596341659, 268840624691810047298382864165330320600595379776749279316434923, 1209322212191007133602136101309618838112599043145387941307163877, 5356296959337585674176989188041721754119548664937993086067170031, 22844422029953639668620281014481913857036048067909863655061820810, 94158592690440010625430267038331740491603703881039002631853532301, 368745791830964738255978285108089882735631472185134861812758539518, 1388028898314176325358548228422200315985111662625229781415372434552, 5025978759977891938959373109217296348947782860145622381118664284382, 17534246211528821273322677482250667368604855027237932030766790367333, 59159113444042409679715061772838983523437075464771813308522996284057, 194018467225039194095956588954346480455411445734552311035864987923068, 620812036419932552665809384524402905608833576066149094521806905238590, 1940984222623810609410733438804472502350921073659973931804416502528594, 5936869028655231811831008616864718879517031726315959736272837862531304, 17784605696163947856005908638449184334050455928698961462580580239819186, 52226424086640516590842410837552236923411747663345697757130158671903866, 150469438627922842907147445221224309540026920873804901688832142585664858, 421833656142285080855793226939676039591880768783003431320187477174696300, 1152113739097429412147488155020487714956978703091706810902800862105724943, 3069182371692609388472054485646645671246787341703794847535753875783275600, 8009409780262627181254362373816857251283706208724788717511348023729789364, 20412193579892674272304990963430772713513063002299154793126129981515129433, 51150568033944048993970906520415897299900634162812261744109949428865184007, 126331975224354038802689090274196105047355793823664060799409675818433195990, 307709981020968957240557340107559987151138896119609357160080877094953285013, 739618373525554572894873055938974278809568933825452828757193349564159389666, 1755447505856937393274537929055247141733705310043312464151861279715195464886, 4116596180960988732872706374031069344318349126964440400752417333713678619323, 9540351784487995441322692351845192390044063293841806786088923047353270408418, 21696402314462682899716568906740971108402328660410167548872840096160471890362, 48603736025858816227506565830043069998951012375305293557762197326668593027606, 108247337793574871697146846853807079446211031983199323285000517073750154658103, 269203802287590451672736555277309338414252456927129704775863422774663715188778, 1739303700010600543031572249764426521784881749374876879047753366713407851941287, 38949379522809205091566918275295750293606159898426733081845691166671074514374813, 988077649081190790438535436929514816627115326342889528020210028964922546346644762, 21738954811695075687286377458114383176641613744197953834142352440735758308011376007, 405569564343899441821579710003771449732569152998581854683185172280376979339372256451, 6400363814639066284701349418020804006186565285355958137241724563979028831890296714539, 85302621743438392039379831422151233563193269005290924398272164450450314938511913827756, 957035949578317637088410303272508950349617920698447147186202265257916139406318058531074, 8969909044565269735755507107463227079449513277563832827954946438039878400894528260689638, 69742267020103856472714811274115713910996973183903335146269748459018022316862043978509981, 435331415149734261552949898613157565193256499935409743121508540827649193105700787094689701, 1932087208751102042150060613728981345039615986535576802275151804839556129150676589617126575, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 6269813816342591353771956535092604305, 189367916785925723493596879131083576356, 3432290363328830660333744066445813813203, 6340670842242282262407429405240102680386080711, 95065393363473570262230759171137346750418800564, 761591812528994370671124155611062821043796234924, 4348596015481831690695663520341747792938749807645, 19867191828640767459038616770883990733948911885185, 77235298527269971749810017823158283530137220505421, 265306745041306752122812780937133172029624085935280, 825712795567587785842377963142477936482788007947736, 2370040711617525498004950803786306310420201931452636, 6356469471681724193289670144857725466478648073416755, 16090151354526132535573098457817323439643030714268129, 38740993722858902440205819668393580516860504463750719, 89280611835803844567036089832901856817310558417733471, 197918325882353097442312508101494333057398872798036599, 423941194683489962287481658277847600140243617625299608, 880744635650343661243720233758102510348638416491454151, 1780725723548266196511147186157297641529596149744716485, 3515337219410128796594715582337625315627958427095462625, 6798987103379645348143900323557371321937072780413714436, 12934495104462144065300378203919951532907333889989103166, 24316298243512614139994085189176823333248208058830941164, 45182259946681820967182376252699311006891474572127625631, 83086839052866035113741558796004745042959083947684359807, 151357953989000329147393501870990982072664314956434920794, 273294791599666365239038225551273984324551067266536724915, 489539111928788740584196376085987319651483022342319970834, 876985818619293440175482059589570454304488505354504384504, 1576233162271427962726108729243546555274147461626362493981, 2850867763861858159270045236485869607131331433599007919242, 5198715652966427997250531706606535291515738141059839158230, 9556010198886726183226684461008368095865001420396066656624, 17764935261790372867178217636468119689981313224071533278688, 33419111898666350174920914606115744117909794552605490146551, 62534046842949374335444046820256652241904886600314487473624, 117571720041416422057872892212445673375638434239531424940670, 239396014626276212473022877971489506243420633579340208950310, 1130841937254958255871414147209750105227736962757984711203044, 2681311679376917255080996913709206932758257180654375706999119, 10704171862920432489586730460505238490617488578585888221298794, 53076777982863685580167052205133280466868253418427820240443203, 270382377254872015147251978289238176413601681447332359843595463, 1266545897255553762949075846483431716761963747029952076065293018, 5687859639037532548606616113301991381518380240021225773476026082, 24418035481651114640081254429784916598449634262248949939201023489, 100714606758424832677994622101519454316501377614460191832032158402, 396714773398474567029997283099023572200412669483504725818666968968, 1499784026052213711190960617998056772464444171228950131802732438606, 5452388732908591874423595913247657703931812067114236694933045530959, 19102225556485896303426733181603932837339005982440896846798791845814, 64753197739470552924633422262406459463542957781037798014698010269187, 213462722447232409043298341242410874765993228750685311708952083963013, 686771603399146598481876493778845189885304275576891695172429524384232, 2159636822972916892026624998876874023437181926414438664250650736454508, 6646105431104963069267097397728061683304264976779395802726138089807214, 20037414198708698787660823340094249183236152318630910018002854713331519, 59232975877942545024493602233762377647552978130958493484832925415221144, 171656060856705897781029097733808384819392688307138280414465787446351458, 484197988136660434005601705126613062151104620925592560028269712721850559, 1331105914873848112347182297963344417564509440217854676628849492332727386, 3571709016933227754026033307617656963113683170174869650704129005129243022, 9384721686010448936081104004893192976586168775552678522016650207517860323, 24147333824660250503989570943423206881893879436240141991087646451352196204, 61344167581199485522045856218358179660023003334478723600788604734811390481, 156780993338684234090761159441356822939619826646885877149608207077974085019, 437283845768080492373641404527040111297671421600537930642100924670949731290, 1719787082637044044616166924886992992788837445154976824518755325918867754413, 11987766766952998155100605052960225625799713251805169294301102731354215693944, 116361782832387099936909786938831106676085257941811499111849354442715500966643, 1193051269551286770136765889642106946592344385769413261123943303195194072811974, 11776636806244444478326537434017806863967376442939171259226389326516883271504993, 109667339216706622685428074879330970231146130434151842272730546660607698701588400, 958916223733443384833868763709904782896553547784714645243740926755578092242484330, 7863684463984260310719282541961489508659127635696621743321021024645086349908680291, 60452041987263325384970112719070121370799049192571901963352153708158068218109624639, 435473441591841587313502979308023910536478550739433962601233912314476651162159140381, 2939177688872202793368588309467420816410345635114000528946681582918306429027000811013, 18589353174164242914918130174740165215198977226926367104735489015540998547363579194700, 110088250437066193586782530141205973946994144425223641543262831006830746200311282632132, 609548210670888800909476899335669476544974470499864667062375180925232663970418250358700, 3145896753162651099573740783455395617049770736851355771884253098980589863599154127470079, 15038219991522400786219690311268825891172299659519767833194317764643189469476297435583943, 65727891989212585185465841823122157668593819888974704241813497787682565907667897169419127, 256661464133104379931055353951488538027239832534997831495039530029023253278022261188182607, 848306565845562419293632287943893186857168626725555839788273261588818375149321128615935634, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376]]
def gB (k q : Nat) : ℚ := if q < 104 then (at2 Gt k q : ℚ) / 2^300 else 1

/-! ### Load weights (`CenLoad`) -/
def Y : Nat → Nat | 0 => Z | 1 => Zm | _ => Zw
def ex1 (k y : Nat) : Nat := (ex.getD (3*k+y) (0,0)).1
def ex2 (k y : Nat) : Nat := (ex.getD (3*k+y) (0,0)).2
/-- `Sheet.ex_ok` -/
theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
/-- `Sheet.ends`, `CenLoad.ends'`, `CenLoad.Y_facts`, `CenValue.value_nums`; the peak of the load is outside of the weight range of the strong tier. -/
theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
  (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
/-- **`CenLoad.ends'` is true for all three tiers here** (false for the weak tier in 2,762, so `ends_weak` is kept but not needed). -/
theorem ends_all : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
/-- Replacement: no second integer is inside, and at the first one `peak_slack` loses at most `1/500`. -/
theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
  ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
def pe (y k j : Nat) : Nat := cdv ((LD*slot k)^j * ex2 k y) (Nat.factorial j * Y y^j * 2^40)
/-- `Sheet.pw`, and for the weak tier `CenSplit.wy` with the factor of `Match2769.peak_slack`. -/
def wy (y k j : Nat) : Nat := if y = 2 then cdv (501 * max (pe 0 k j) (pe 2 k j)) 500 else max (pe 0 k j) (pe y k j)
def sh (y k : Nat) : ℚ := (npos k * slot k : Nat) / (Y y : ℚ)
def far (p : Nat → Nat → Nat) (g : Nat → Nat) (k : Nat) : Nat := sm 16 (fun i => p k (65+i))*at2 Mf k 0*g 80 + sm 16 (fun i => p k (81+i))*at2 Mf k 1*g 96 + sm 32 (fun i => p k (97+i))*at2 Mf k 2*g 128
def last (y : Nat) : ℚ := (LD*36 : Nat)^129 / ((Nat.factorial 129 * Y y^129 : Nat) : ℚ)

/-! ### Value of a good key -/
def muLo : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Mt k (i+1) : Nat) / 2^320
def muHi : ℚ := s3 (fun k => sh 1 k * ((sm 36 fun i => wy 1 k (i+29) * at2 Mt k (i+29)) + far (wy 1) (fun _ => 1) k : Nat) / 2^320) + last 1
def off : ℚ := s3 fun k => sh 1 k * (slot k/Zm) * (sm 28 fun i => wy 1 k (i+1) * at2 Pu k (i+1) : Nat) / 2^440 / (own k * 2^44)
def D : ℚ := (DN/100 : ℚ)/2^127
def path : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * (at2 Hc k (i+1) * 2^33 + kap k * at2 Lc k (i+1)) : Nat) / 2^293
def shift : ℚ := acc*muLo - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
/-- `Sheet.price` -/
theorem price : ∀ k < 3, acc * (slot k/Zm) / (own k * 2^44) ≤ kap k/2^8 * (4*D) := by decide +kernel
/-- `Sheet.security_main`, `CenValue.value_nums` -/
theorem security_main : 0 ≤ shift ∧ 0 < D ∧ acc * muLo < c := by decide +kernel

/-! ### Half-known roots (`HalfBound`) -/
def hb : ℚ := (npos 2 * 128 : Nat) * ((LD*36 : Nat)/(Zm*1024 : ℚ))^8 + 1/2^19
def half : ℚ := c*(hb/2 + 1/2^40)
theorem half_nums : Half.indB (N 0 * (N 1 * (N 2 * N 3))) (npos 2) LD Zm ≤ 1/2^60 ∧ (npos 2 : ℚ) * ((64 : Nat) * Half.pr LD Zm 1024^16) ≤ 1/2^62 := by decide +kernel

/-! ### Firewall (`FireLoad`) and second moment (`CenSecond`, `CrossFact`) -/
def wE (y k j : Nat) : ℚ := (((LD*slot k)^j * ex2 k y : Nat) : ℚ) / ((Nat.factorial j * Y y^j * 2^160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := 501/500 * max (wE 0 k j) (wE 2 k j)
def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * gB k (i+1)) 0
/-- `FireLoad.fire_num` -/
theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
def xB (k q : Nat) : ℚ := gB k q * (2 * Cross.cT q) + Fire.f4b q * ((q : ℚ)/512)^2
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * xB k (i+1)) 0
def xM : ℚ := XN/2^176
/-- `CrossFact.x_num` -/
theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
def mt (y : Nat) : ℚ := s3 fun k => sh y k * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * 1) + far (wy y) (fun _ => 1) k : Nat) : ℚ)/2^320)
def dg (y : Nat) : ℚ := s3 fun k => sh y k * (slot k/Y y * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * fr (i+1)) + far (wy y) fr k : Nat) : ℚ)/2^365))
def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1/10^6) * (mt y + fire/acc)^2 + 2*last y + (dg y + x)
def m2C : ℚ := MN/100/2^168
/-- `CrossFact.m2C_nums` -/
theorem m2C_nums : m2X 1 xM ≤ m2C ∧ m2X 2 xM ≤ 5*m2C := by decide +kernel
/-- `CenSecond.second_nums`, last part: value in the weak tier. -/
theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel

/-! ### The closing sum (`Closing`) -/
def Btot : ℚ := Bs + fire + half
/-- Fewest hash calls of keygen (`RedPkKFloor.Q_MIN_KEYGEN = 380688`). -/
def qMin : Nat := 380688
def rateA : ℚ := Btot + 2/2^142 + (2^46*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + (1 + 2^31)/2^197 + (2^101*m2C + 1/2^367)/2^96
/-- The whole bill per query, in units of 2^-127. -/
def bill (r : ℚ) : ℚ := ((1 + 1/2^80) * ((1 + 5*(1/2^24))*r + 4*(1/2^160)/qMin) + 1/2^145/qMin) * 2^127
/-- `Closing.numbers`. **Security sum.** -/
theorem security : 0 ≤ Bs + fire ∧ 0 ≤ half ∧ 0 ≤ m2C ∧ 0 ≤ hb ∧ 9/2*c ≤ 5*Btot ∧ bill rateA ≤ SN/100000 ∧ bill rateB ≤ SN/100000 ∧ (SN/100000 : ℚ) < 1 := by decide +kernel

/-! ### The modulus of the chain starts is prime (`NumPrime`) -/
open ShrincsGolfCandidate.S2795.Red (prime_of_lucasOk)
private theorem prime_0 : Nat.Prime 33863831 :=
  prime_of_lucasOk (a := 14) (qs := [2, 5, 7, 11, 13, 17, 199])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 1683683761 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 11, 109, 5851])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 2706323 :=
  prime_of_lucasOk (a := 2) (qs := [2, 19, 229, 311])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 5169076931 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 191, 2706323])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 76108586129 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 2, 179, 307, 86561])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_5 : Nat.Prime 152217172259 :=
  prime_of_lucasOk (a := 2) (qs := [2, 76108586129])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_4, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 33863831, 1683683761, 5169076931, 152217172259])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_0, prime_1, prime_3, prime_5, by simp⟩) (by decide +kernel)
end Next60
