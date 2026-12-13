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
import ShrincsGolfCandidate.Match.SkelParams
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
open ShrincsGolfCandidate.S2769 (dblN LEAF_RADIX)
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (coef slot LD ZR expsum cdv sm s3 fr at2 own fire)

/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2757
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
def V : Nat → Nat | 0 => 441 | 1 => 397 | 2 => 441 | _ => 397
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries that make a leaf of layer `l` fail with at most `2^-B l`. No counter is sent. -/
def CT : Nat → Nat | 0 => 48784 | 1 => 56181 | 2 => 48784 | _ => 56181
def CR : Nat → Nat | 0 => 647241 | 1 => 908293 | 2 => 953829 | _ => 1342694
/-- **`mTop`**: top pairs that the search of tree 0, 1, 2 offers to the message hash of the leaf above: `CR` and 100 more, which pay for short lists (`room`). -/
def mT (l : Nat) : Nat := CR (l+1) + 100
/-- The same for a few-time top and layer 0 (`Unsent0Num.M0`). -/
def mF : Nat := CR 0 + 100
/-- The lists of trees 0, 1, 2 are too short with probability at most `2^-ER l`. -/
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
/-- Carry of the digest. -/
def T_MSG : Nat := 108098
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth: trees of layers 0 to 3, few-time top with 64 owners (16 and 32 owners use the first levels; tip-join bt4 = 7 on tree 4). -/
def mb : List (List Nat) := [[6, 8, 9, 7, 6, 5, 5], [6, 8, 9, 7, 6, 5, 4, 4], [6, 9, 9, 7, 6, 5, 5], [19, 8, 7, 6, 4, 4, 4], [6, 9, 9, 4, 4]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7668, 1473, 966, 404, 201, 112, 92], [7860, 1495, 979, 411, 206, 116, 72, 63], [9318, 2294, 1193, 450, 216, 120, 99], [7183, 1492, 543, 274, 134, 115, 112], [6477, 1915, 1083, 156, 75]]
/-- Nonce ranges. -/
def R : Nat → Nat | 0 => 10 | 1 => 9 | 2 => 10 | 3 => 12 | _ => 422
/-- **Search cost, computed outside of Lean**: a first search has `E[z^calls] ≤ z^(nodes + X i)`. Trees 0 to 2 and the few-time tops: lists only, for the success chance `1 - (1 - x) z` (`MoU_le`, `sv_le`), and 1 for the second hash of the accepted pair; the offers are in `Sr`. Then the top tree
and the few-time tops with 16, 32 and 64 owners. -/
def X : Nat → Nat | 0 => 31696 | 1 => 35113 | 2 => 34446 | 3 => 12306 | 4 => 17429 | 5 => 18219 | _ => 20798
/-- The same for the top tree at the keygen rate. -/
def XK : Nat := 12338
/-- Hard caps of the lists of trees 0 to 2, and of the few-time tops (`hard_values`). -/
def HB : Nat → Nat | 0 => 124152 | 1 => 153384 | 2 => 146200 | _ => 95356
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3678325644537860167151244618087285 | 1 => 3194032312224213006130468879363600 | 2 => 3678325644537860167151244618087285 | _ => 3194032312224213006130468879363600
def NS : Nat → Nat | 0 => 3651275060837418759234603033940030 | 1 => 3149627373765904546993620726510918 | 2 => 3651275060837418759234603033940030 | _ => 3149627373765904546993620726510918
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 73541 | 1 => 139025 | 2 => 73541 | _ => 139025
def K_MSG : Nat := 4002
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 9318
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 80
def THI : Nat := 524
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 91 | 1 => 79 | 2 => 91 | _ => 79
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- `z^n ≤ sn/10^12 * 2^ip`, grid `2^-14`: `rows`. -/
def ws : List (Nat × Nat × Nat × Nat) := [(394675, 1, 11243, 1609060154151), (804462, 3, 7160, 1353797275658), (858020, 3, 10909, 1586483503020), (868855, 3, 11667, 1638183726469), (603641, 2, 9486, 1493792222806), (955770, 4, 1367, 1059537800348), (606391, 2, 9679, 1506039153652), (154, 0, 11, 1000465478113), (742698, 3, 2836, 1127475202256), (1604491, 6, 14008, 1808734268257), (2027971, 8, 10883, 1584739386090), (2060940, 8, 13191, 1747284758228), (1128, 0, 79, 1003347792754), (939, 0, 66, 1002796120741), (1128, 0, 79, 1003347792754), (943413, 4, 502, 1021464912744)]
/-- Over 10^10: counter search; then `a0 b0 a2 b2 zF`. -/
def SrN : Nat → Nat | 0 => 11703310759 | 1 => 12029663300 | 2 => 11703310759 | _ => 12029663300
def ab : List Nat := [12100669598231, 505585, 1501926690392654, 10560947689907, 114035855836]
/-- Potential after `j` rejected positions, over 10^6. -/
def U : List Nat := [20314596380, 20401443938, 20489037180, 20577385751, 20666499467, 20756388311, 20847062444, 20938532202, 21030808106, 21123900862, 21217821367, 21312580712, 21408190188, 21504661290, 21602005719, 21700235390, 21799362437, 21899399216, 22000358310, 22102252537, 22205094951, 22308898853, 22413677776, 22519442091, 22625538090, 22607135399, 1000000]
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11779288427085613129952365, 85744844971272583548217794963629914601859190), (11779514717610127693201547, 85728796484457853971430035053517745557060731), (11946088842590482519274141, 74694159082460324008533967906807430700376013), (14135146112502735755942839, 12214895675368288588757502201831101958258721), (14135417661132153231841856, 12212152276535811030159769649034603522384412), (14335306611108579023128969, 10351042922864891422765080849709402962419106), (16962175335003282907131406, 1178441025337489981836167056221172419012439), (16962501193358583878210228, 1178123426772128591613787615167594038719283), (17202367933330294827754763, 966097748840157360488501145092126106085443)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 44
def kap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 29
def MN : Nat := 130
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
/-- `UnsentLeak3.dead`: a search fails with chance at least `4^-24`. -/
theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
/-- **Room for short lists**: 100 more offers take off at least 1/600 of `2^-B`, and the lists fail with at most `2^-10` of it. -/
theorem room : ∀ l < 3, B (l+1) + 10 ≤ ER l ∧ 2^144 ≤ KH * NS (l+1) * 57000 ∧ (56999^100 : Nat) * 600 ≤ 599 * 57000^100 := by decide +kernel
/-- `dead_room` and `room` for the few-time tops and layer 0 (`Unsent0Law`: `dead0`, `fail0`, `count0`). -/
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 31 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 44900 ≤ 2^144 := by decide +kernel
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
theorem carried : (A / 5) * 2^(120 - (mb.getD 3 []).getD 0 0) ≤ T_MSG * (THI * 2^TLO) ∧ ∀ l < 4, LEAF_RADIX l ≤ CT l * (CHI l * 2^CLO l) := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
/-- Raw bits: salt, 133 chain values, path nodes less the matched bits, few-time top with 16 owners, carried remainders. -/
def rawBits : Nat := 94 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) +
  (120*4 - ((mb.getD 4 []).take 3).sum - 7) + TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def small : Nat := H1 * A^132 * A^(8+9+8+7+4) * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
/-- **Size**: one byte less does not fit. -/
theorem wire : 2^rawBits * small * 101 ≤ 2^(8*SZ) * 100 ∧ ¬ 2^rawBits * small ≤ 2^(8*(SZ-1)) := by decide +kernel
/-- A shallow leaf of layer 1 or 3 has no last matched level; the few-time top then has one level more, with 4 matched bits too. So every route sends the same number of bits. -/
theorem routes : (mb.getD 4 []).drop 3 = [4, 4] ∧ (mb.getD 1 []).getLastD 0 = 4 ∧ (mb.getD 3 []).getLastD 0 = 4 ∧ (∀ i < 5, (mb.getD i []).length = (ls.getD i []).length ∧ R i < 2^9) ∧
  ∀ i < 4, (mb.getD i []).length + 2 = ht i := by decide +kernel

/-! ### Calls of verify and keygen -/
def verifyCalls : Nat := 2 + (40 + 37 + 12*34 + 44) + (9+10+9+9) + 4*1 + (V 0+V 1+V 2+V 3) + (dblN 0+dblN 1+dblN 2+dblN 3) + 6 + 2
/-- **Verify calls**: 2,260 of 2,261, including six shared-merge and two repeat calls. -/
theorem verify : verifyCalls = 2260 ∧ verifyCalls * 5024 ≤ 4121 * SZ ∧ (verifyCalls + 1) * 5024 ≤ 4121 * SZ ∧ ¬ (verifyCalls + 2) * 5024 ≤ 4121 * SZ := by decide +kernel
/-- Calls of a tree without the search. -/
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 1 + dblN l) + ShrincsGolfCandidate.S2769.prf (N l) + (N l - 2)
def keygen : Nat := tree 3 + 3
/-- **Keygen**, 553 calls to spare. -/
theorem keygen_ok : keygen + XK + 553 = BUDGET_KEYGEN := by decide +kernel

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
def groups : Nat := 2^28 * ((N 0 + 11) / 12) + 2^18 * ((N 1 + 11) / 12) + 2^9 * ((N 2 + 11) / 12) + (N 3 + 11) / 12
/-- A full group has 12 leaves, 13 calls and 25 coefficients. -/
theorem bias : PF < A * 2^121 ∧ 264 < PF ∧ PF^25 * 2^126 ≤ 2^(256*13) ∧ groups * 2^89 * 2 ≤ 2^126 := by decide +kernel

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
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then (if t = 4 then 7 else 0) else (mb.getD t []).getD d 0) (if d = 0 then (if t < 3 then mT t else if t = 3 then 1 else mF) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
/-- Layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def tr (i : Nat) : Shp := if i < 4 then shape i (deep i / 2) (ht i - 1) 0 0 else shape 4 (2^i) i 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2
/-- **Hard caps**; all below the keygen budget, as the cost proof needs. -/
theorem hard_values : (List.range 7).map (fun i => hard2 (tr i)) = [124152, 153384, 146200, 101364, 65308, 77052, 95356] ∧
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

theorem s0_0 : jt (1 / 2 ^ 126) 6 7668 908393 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7668 908393 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7668 908392 977693 4072 538 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1473 7668 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1473 7668 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1473 7667 36391 3782 78 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 9 966 1473 ≤ 1 / 2 ^ 40 :=
  jt_small 9 966 1473 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 966 1472 10611 3392 66 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 404 966 ≤ 1 / 2 ^ 40 :=
  jt_small 7 404 966 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 404 965 22099 3366 73 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 201 404 ≤ 1 / 2 ^ 40 :=
  jt_small 6 201 404 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 403 24521 3164 75 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 112 201 ≤ 1 / 2 ^ 40 :=
  jt_small 5 112 201 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 112 200 29900 3051 79 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 5 92 112 ≤ 1 / 2 ^ 40 :=
  jt_small 5 92 112 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 92 111 24322 2777 75 40 (by decide +kernel))
theorem s0_z92 : jt (1 / 2 ^ 126) 0 10 92 ≤ 30223145490365729367654401 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 10 92 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7860 953929 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7860 953929 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7860 953928 1016760 4072 557 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1495 7860 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1495 7860 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1495 7859 37553 3775 79 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 9 979 1495 ≤ 1 / 2 ^ 46 :=
  jt_small 9 979 1495 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 979 1494 10935 3364 66 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 411 979 ≤ 1 / 2 ^ 46 :=
  jt_small 7 411 979 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 411 978 22933 3347 72 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 206 411 ≤ 1 / 2 ^ 46 :=
  jt_small 6 206 411 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 206 410 25555 3150 73 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 5 116 206 ≤ 1 / 2 ^ 46 :=
  jt_small 5 116 206 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 116 205 31467 3042 80 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 72 116 ≤ 1 / 2 ^ 46 :=
  jt_small 4 72 116 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 72 115 41015 3047 87 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 63 72 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 72 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 71 35399 2838 83 46 (by decide +kernel))
theorem s1_z63 : jt (1 / 2 ^ 126) 0 9 63 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 63 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_z72 : jt (1 / 2 ^ 126) 0 9 72 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 72 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 6 9318 1342794 ≤ 1 / 2 ^ 51 :=
  jt_small 6 9318 1342794 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 9318 1342793 1220174 4076 656 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 2294 9318 ≤ 1 / 2 ^ 51 :=
  jt_small 9 2294 9318 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2294 9317 26191 3767 73 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 9 1193 2294 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1193 2294 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1193 2293 13534 3469 67 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 450 1193 ≤ 1 / 2 ^ 51 :=
  jt_small 7 450 1193 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 450 1192 25578 3391 76 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 216 450 ≤ 1 / 2 ^ 51 :=
  jt_small 6 216 450 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 216 449 27292 3167 77 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 120 216 ≤ 1 / 2 ^ 51 :=
  jt_small 5 120 216 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 120 215 32834 3057 81 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 5 99 120 ≤ 1 / 2 ^ 51 :=
  jt_small 5 99 120 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 99 119 26770 2786 77 51 (by decide +kernel))
theorem s2_z99 : jt (1 / 2 ^ 126) 0 10 99 ≤ 30223145490365729367654401 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 10 99 (by norm_num) (by norm_num)).trans (by norm_num)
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
theorem s4_0 : jt (1 / 2 ^ 126) 6 6477 647341 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6477 647341 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6477 647340 809864 4069 456 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1915 6477 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1915 6477 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1915 6476 20964 3748 71 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1083 1915 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1083 1915 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1083 1914 11778 3490 63 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 156 1083 ≤ 1 / 2 ^ 36 :=
  jt_small 4 156 1083 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 1082 91170 3703 118 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 75 156 ≤ 1 / 2 ^ 36 :=
  jt_small 4 75 156 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 155 42567 3171 89 36 (by decide +kernel))
theorem s4_t75 : jt (1 / 2 ^ 126) 7 422 75 ≤ 1 / 2 ^ 80 :=
  jt_small 7 422 75 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 74 28698 2048 78 80 (by decide +kernel))
theorem s4_t156 : jt (1 / 2 ^ 126) 7 422 156 ≤ 1 / 2 ^ 80 :=
  jt_small 7 422 156 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 155 28984 2205 78 80 (by decide +kernel))
theorem s4_t1083 : jt (1 / 2 ^ 126) 7 422 1083 ≤ 1 / 2 ^ 36 :=
  jt_small 7 422 1083 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 1082 22718 3422 73 36 (by decide +kernel))
theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7668, 908393, 1461501637330902918203684832716283019655932542976), (8, 1473, 7668, 1461501637330902918203684832716283019655932542976), (9, 966, 1473, 1461501637330902918203684832716283019655932542976), (7, 404, 966, 1461501637330902918203684832716283019655932542976), (6, 201, 404, 1461501637330902918203684832716283019655932542976), (5, 112, 201, 1461501637330902918203684832716283019655932542976), (5, 92, 112, 1461501637330902918203684832716283019655932542976), (0, 10, 92, 30223145490365729367654401)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z92.trans (by norm_num)⟩) _ 185610707941024670611871842317590710309662492721280 (by decide +kernel)).trans ?_
  norm_num
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7860, 953929, 22835963083295358096932575511191922182123945984), (8, 1495, 7860, 22835963083295358096932575511191922182123945984), (9, 979, 1495, 22835963083295358096932575511191922182123945984), (7, 411, 979, 22835963083295358096932575511191922182123945984), (6, 206, 411, 22835963083295358096932575511191922182123945984), (5, 116, 206, 22835963083295358096932575511191922182123945984), (4, 72, 116, 22835963083295358096932575511191922182123945984), (4, 63, 72, 22835963083295358096932575511191922182123945984), (0, 9, 63, 24480747847196240787800065), (0, 9, 72, 24480747847196240787800065)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z63.trans (by norm_num), s1_z72.trans (by norm_num)⟩) _ 5640482881573953449948417376730509446699989074168 (by decide +kernel)).trans ?_
  norm_num
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 9318, 1342794, 713623846352979940529142984724747568191373312), (9, 2294, 9318, 713623846352979940529142984724747568191373312), (9, 1193, 2294, 713623846352979940529142984724747568191373312), (7, 450, 1193, 713623846352979940529142984724747568191373312), (6, 216, 450, 713623846352979940529142984724747568191373312), (5, 120, 216, 713623846352979940529142984724747568191373312), (5, 99, 120, 713623846352979940529142984724747568191373312), (0, 10, 99, 30223145490365729367654401)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z99.trans (by norm_num)⟩) _ 90630228486828452451069721682809754519364173952 (by decide +kernel)).trans ?_
  norm_num
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1492, 7183, 1152921504606846976), (7, 543, 1492, 1152921504606846976), (6, 274, 543, 1152921504606846976), (4, 134, 274, 1152921504606846976), (4, 115, 134, 1152921504606846976), (4, 112, 115, 1152921504606846976), (0, 12, 112, 1), (0, 12, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z112.trans (by norm_num), s3_z115.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6477, 647341, 23384026197294446691258957323460528314494920687616), (9, 1915, 6477, 23384026197294446691258957323460528314494920687616), (9, 1083, 1915, 23384026197294446691258957323460528314494920687616), (4, 156, 1083, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (7, 422, 75, 1329227995784915872903807060280344576), (7, 422, 156, 1329227995784915872903807060280344576), (7, 422, 1083, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1083.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314240 (by decide +kernel)).trans ?_
  norm_num
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6477, 647341, 23384026197294446691258957323460528314494920687616), (9, 1915, 6477, 23384026197294446691258957323460528314494920687616), (9, 1083, 1915, 23384026197294446691258957323460528314494920687616), (4, 156, 1083, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (7, 422, 75, 1329227995784915872903807060280344576), (7, 422, 156, 1329227995784915872903807060280344576), (7, 422, 1083, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1083.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6477, 647341, 23384026197294446691258957323460528314494920687616), (9, 1915, 6477, 23384026197294446691258957323460528314494920687616), (9, 1083, 1915, 23384026197294446691258957323460528314494920687616), (4, 156, 1083, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (7, 422, 75, 1329227995784915872903807060280344576), (7, 422, 156, 1329227995784915872903807060280344576), (7, 422, 1083, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1083.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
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
/-- `Sheet.FS` with the weighted middle code and shared merges. -/
def FS (u : Nat) : Nat := u - 2 + u*(tr9 [5,6,8,8] 16 + 1) + min (16*u) 512 * tr9 [6,7,7,4] 16 + 12*512*tr9 [8,8,6] 8 + 512*146 - 16326
/-- The signer resumes each top chain within seven steps of the requested height. -/
def opC : Nat := L 3 * 7
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + dblN l + 13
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
/-- Exact signing bound with shared merges, the sparse opening and the seven-bit tip. -/
theorem r5_moment_value : z 0 * ZR * Uq 0 =
    3268750438283105684769800372193813 / 50000000000000000000000000000 := by decide +kernel
theorem moment_lt : z 0 * ZR * Uq 0 < 2^16 := by decide +kernel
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
  | .join b _ l r => 29 + 3*16384 + 10*((TAB1 - TAB0)/64) + 126 + wS l 1 + 76*l.cap + wS r (2^b) + 76*r.cap + twS l + twS r + 74*tips + 43*l.cap + 60
/-- Own cycles of a search. -/
def msCyc : Nat → Nat | 0 => 79000000 | 1 => 95000000 | 2 => 95000000 | 3 => 67000000 | _ => 68000000
theorem cycles : msSum 0 256 + 4000000 ≤ msCyc 0 ∧ msSum 1 496 + 4000000 ≤ msCyc 1 ∧ msSum 2 256 + 4000000 ≤ msCyc 2 ∧ msSum 3 206 + 3000000 ≤ msCyc 3 ∧
  ∀ i < 3, msSum (4+i) (2^(4+i)) + 4000000 ≤ msCyc 4 := by decide +kernel
/-- Hash blocks and own cycles as in `IfaceSign`, with 1,098,550 cycles per group. -/
def trBl (i : Nat) : Nat := ((N i+11)/12) * (12*(L i*(w i - 1) + 2 + dblN i) + 13) + hard2 (tr i)
def trCyc (i : Nat) : Nat := ((N i+11)/12) * 1098550 + 1000
/-- **Allowed** own cycles per offered pair; the program needs about 65 (`mprog`). -/
def PC : Nat := 80
def hsBl : Nat := (mT 0 + mT 1 + mT 2) + 3 + (trBl 0 + trBl 1 + trBl 2) + (sibC 0 + sibC 1 + sibC 2) + 5 + 926
def hsCyc : Nat := PC*(mT 0 + mT 1 + mT 2) + 4*300000 + trCyc 0 + trCyc 1 + trCyc 2 + 46 + msCyc 0 + msCyc 1 + msCyc 2
def bgBl : Nat := 988616 - 88584 - (Sheet.FS 64 - FS 64) + hard2 (tr 6) + mF + 1
/-- **Allowed** own cycles for the weighted middle words of one digest, on top of the old decoder: at most 12 look-ups in a table of 255 bytes. -/
def DEC : Nat := 1000
/-- **Signing cycles**: below 68.7e9 of 68.72e9. -/
theorem sg_sum : 2^26*260 + 26*(130*bgBl + PC*mF + DEC + 90000000 + msCyc 4 + 130*hsBl + hsCyc + 2000) + 130*trBl 3 + trCyc 3 + msCyc 3 + 127000 ≤ 68700000000 ∧ 68700000000 < 2^36 := by decide +kernel
/-- **Verify cycles** with the 250,200 own cycles of 2,762 and `DEC`. -/
theorem vf_sum : 130*verifyCalls + 250200 + DEC ≤ 200*SZ := by decide +kernel
/-- Bytes for entries and for buckets of search `i` with `m` levels. -/
def entB (t m : Nat) : Nat := ((List.range m).map fun d => 2^(d+1) * 24 * (if d + 1 = m then R t else max (R t) (2 * (ls.getD t []).getD d 0))).sum
def bktB (t m : Nat) : Nat := ((List.range m).map fun d => (if d = 0 then 1 else 2) * 2^(d+1) * 8 * 2^(if t = 4 ∧ d+1 = m then 7 else (mb.getD t []).getD d 0)).sum
/-- **Memory**: all searches fit; lists fit the work arrays (11,264 at depth 1, 6,144 for a doubled list at depth 2 and below; entries end below `MS_SB` = 0x58c000). -/
theorem memory : (∀ t < 5, 0x190000 + entB t ([8, 9, 8, 8, 6].getD t 0) ≤ 0x58c000 ∧ TAB0 + bktB t ([8, 9, 8, 8, 6].getD t 0) ≤ TAB1) ∧ TAB1 ≤ 16690000 ∧
  ∀ t < 5, (ls.getD t []).getD 0 0 ≤ 11264 ∧ ∀ d < 8, 2 * (ls.getD t []).getD (d+1) 0 ≤ 6144 := by decide +kernel
/-! ### Tables of the weighted code (`CodeW.tableFacts`) -/
def Mt : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mt
def Mf : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mf
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.SheetSplit.Pu
/-- Firewall gap `CodeW.Fire.tabN` (`CodeWFireTab.lean`, branch `match`), over 2^300. -/
def Gt : List (List Nat) := [[0, 77739812080257908086560249619955280927, 2509056341587291522020864964317995634920, 47495967105153337019335157716051126319958, 685464297746236607158845953000232340770068, 8666759706445314310876719008656309679593017, 95214019490601590530268627532365997479325500, 948098757000483796492642000779986875532706656, 8788019448327343090480063862422529661270021871, 41690534909388092410914626085581626398053525019, 196693843510651940689254883471443025302230809149, 943552444145612761895999254565536394048582152024, 4732277444964803750816994004179372502466213658669, 25406562881464568446184751946303885339569754913539, 134193521249011401226440348410825105818606654467767, 589340349043738736539439791849324857568662890200382, 2229796104575374357600252295943533963728801560669238, 7225129102065776210431458406362201789909061782572886, 23189630252719171742295733645788244513733914112801267, 73736919809966060208175120294262722716146465497986236, 232305362034436711326924436096191265532090706166366535, 725123156692178459410118399767907670636060282876040727, 2242418097540974579345185690753625155287303613987514109, 6872506466000766483899188597237710384622110029901066674, 20716705703573235154457247164182967822298159628947817118, 57109295969504435052424973295049414783409971478900938128, 146081765111258957073775163833351517016432523242381173202, 351297593785200319937864993101915088128238158539418008543, 802035950485492038411095083624788514595712392054574829554, 1755942343901821957502193977350883138108512455485721724703, 3813553408402461918385720482582365449732257069584652160061, 8219313494454707197508621058468095365560648004912329657913, 17586851198426223124346047288220413663454089696205223142118, 37314842650378395823480153455740000360967706809318968524712, 78246225562148528550742113877566907856823828433894006699675, 163053157019425534890413342646144941977752974134918384427260, 337758341402243334320864227738191061370788984482212381240715, 677416027797977762213440619245842619648264767312367749193512, 1317908109820948482243557462727045120460985138839452390211552, 2509474995191758111646524337266858125069902273856715384890706, 11302371146369913440693075813662004248188476353797541124982450, 16254172651336930794135190994943409885813555268469426098238211, 28497411427156861414990823636934498007022126234212777779821304, 74657977742812821962957665126376326254366193380818191638206561, 355732429114119356262369149777360506667429512106663363244062995, 1324948913498566825723161490889474838606240510019080065526335711, 5509856298737147732264681300599993071299501843291078600133535480, 23048899035384834816021687636251875620366568486359489717154282887, 96281341605548434016696827761952055597669044126510145336517225402, 371531895381745892459289436308892852777289167494208140894736920978, 1391634562835995945057055539288234092358298279935896795630608970870, 5030586302790075101193036869343250098870452755781585174537818585819, 17540066850583388025120359301754377352132509219070691435841194421136, 59166410150040878540453000342145654568770289961338710719132161569162, 194027589758116606805678987296186452595635681969465015583911184746161, 620823536421276301612902714775551005320460425021520135749480024416476, 1941076232214265489816237390169200450338103698512263689052702527287673, 5936984077087301672814710884430195510748260871969684766631225109447861, 17784749562050465705682018826587513237515863746613737743479672196757105, 52226604002933365180024550242564030666800792506709153025724647140632675, 150469663649035289072865267367022060614963514829822016163007452965881311, 421833935942392647888841612880814321864745921080649997047217498444640206, 1152114516152558191124876316263587566949991675084399099630627730317570950, 3069321735464052903430055061076644738173901003094671373133846681066849115, 8037953730247094665277527667262363333785640086725146622535070003295499229, 20446589340493771730860824441065941364085655228973014128892304665149185388, 51191944786476203630268287337777477138874773123756099482014371335396795199, 126381763383790824733771909133651676559287076641860974943020021950442855760, 307769910133224970153870837797813101515185569278654515402782747608234371470, 739690537197882047901522781139269130972978969917132280228281232048432997325, 1755534442027105454647220374091909638529706805871124356459366388849778177714, 4116700968653876703765736576525700262778879740472172028482265389692279198512, 9540478128484203981370840311357207125907453892186221995266344455148776340024, 21696553534064094405645941165126036717382416651268207349224088470879253715928, 48603916227409561814314099223620344069785334212652289525600372856866678815428, 108247552110349127810283499691470101057371051250051156303803124839271058633995, 269204057480341843605316407801633384372497001581765893534871774204901974327965, 1739304004304806304457896281131352853116436894069487495759462874602055314763427, 38949379886240651446801630215618020115842405401010813752739958171430995593307531, 988077649516061013614936109696799915173254318520321338604321419286569422004447009, 21738954812216656855027197828356386072133157186702135708377381620972892929920156104, 405569564344526816431642737909620110138806757058346723899712915943962633344013184543, 6400363814639823546372944554486672537635338263034248988810519000789747849258714230600, 85302621743439310002369600982176872636345279723038710793790647413408874475966023321995, 957035949578318755745711791810072566149481353583342217571805602235608076417357489867866, 8969909044565271106941393106477532734972766291356764187895698649827155262091391163024807, 69742267020103858166172805832785611715059042812357031593140676930673181810081321796483131, 435331415149734263651099215321992702264027168690972354357283959857038649547383574760391462, 1932087208751102044557290829921055941390826503142854217041013319340160416713127950444081282, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 22420253867935447551237874294742646581, 679616222777902715751283987396602428337, 12316498778938926532521283744918763005835, 171857625140510393689474875326720140946093, 2114132192263384947683222766277178768039560, 22699462853808479964801363920305718061289499, 221658296241677868688675982441515816549820711, 2020247110270362713702842862510650683579725266, 9444632234318646769208028621442892121823379164, 43991087947586528555267526871928623074280211350, 208659294779839123205348242621997663971841707486, 1036135177015893475918978005909075547880582500968, 5514011038486773017975652318902335818557851613901, 28898005020266383662690534325033670282150394124115, 126038989755763665144801121063235853846819094117772, 473970252962713423160779363904427779159674777135397, 1527520171525535016679529360437443311660799213839794, 4879411531519937170499009239666611617916476446224900, 15450433755309782197348193006216671890866115627344823, 48497925304858346130835135126697674682656939704444860, 150900069032343554892295017987937547478533117370091265, 465366640968441804495291702671491883758701492690513201, 1422872218836263475772734863868538595632445030332647431, 4280556316759726821086527906106057960619064011258458102, 11780369532360187954125210159759977219243221452885689179, 30092131697708506811975388339008129850007903058089506265, 72286764864489481408187369673550026105678978946821311052, 164898431428110006829115863473006889977744113966439419889, 360807768955691242062633208867158573497260772030030610387, 783311487473487051309614981924531401575190008676116932664, 1687983717667421207394521085498659864432412089782080911472, 3611863917131068635856415252638672147382801657592022588197, 7664998968038243895070606644556312384718277824551339430297, 16078757117889876597784352258970866216930963529427249406488, 33523416298486067242485394381923619125596577829573840590677, 69498403558210773542874434823525561466611808987610749650499, 139655492283475389776634135875427903638095459071558307867586, 273744296932660551993689822473411235584773238826976413271521, 538098582218925415869167927555845054463288113080419353543358, 2505658357117076968732425213437608251136206630596376620934381, 4486993948235209806855348519824392774625798693810319797782608, 12756447661800379023706976720464547717482521280713960948379180, 53593081079786292484648097155403515504022840750290322085964655, 269472419070959298592368643394884587982771580371441151151384808, 1210162939351072501179304430650205979428827641461937178553879489, 5357413496421189754708774938996497664068243195782744244670244371, 22845908438039965388195478250338526165495344334752307534538150964, 94172806270888087863869532879212879024645400422070414369959116416, 368764447125839157688888742538417684359107801083627397251883462636, 1388053041255616501976064433075005585257619455421946695430363773578, 5026009611332926352152449023716900276121834629041780482914947806060, 17534285185578400310225885516188499198741915628860126263502835001682, 59159162301595429547307761359810026793373850035904673750327028866514, 194018528307994492247060974243614098019475621218945245406189515644968, 620812113373065425363635562803565753919362452576878923259991424182517, 1940984798385096121652252593551923129164279169988947289525686383945682, 5936869748584891505223351742584798294831013815344124147411706076065307, 17784606596422359537660922226348937770841734699562094813873161662218279, 52226425212488758660344624657407168315071565052220259643983171436386985, 150469440036017260767652096065757449524424181576727449086524894649668417, 421833657891712477279935341027967331570412177038528757014381591825753577, 1152113743346907615387037446618049348710490899367245100212864180032694522, 3069183047817942509466002383931244046363844247175301285972925974650525858, 8009548141853183423410557639816511650766116194190033206597140718551201522, 20412360307067706083412473598988664846009387668331901313914874458683052230, 51150768600203992562898325760468031794003704148295550303837803656108915876, 126332216563374541924410651554354453941569956904519460048294270189240678259, 307710271516408336781840873073975794654671698424627252594598080175287873886, 739618723325792067782478916719126778239365424478298601910222738804823875786, 1755447927264163368187468962623042262794540828047783494154584147941923598196, 4116596688900214613952620309205823615248069371678093995533384130303067734798, 9540352396917469363397251134780259595077053144751404241155680249838555680087, 21696403047472115229944254610293571917191304500118646227294159367496422347037, 48603736899352961061292256671797911082079673155018285575313099909713442036491, 108247338832436339191836186268553632842744925468822421485663513544212241789702, 269203803524590761728814928457748659938945028415907026000855863938201276303677, 1739303701485611196045958784397657124384517840302013369283757425329596149998729, 38949379524570872730531707719824210607362132771288430447679653775778969296668209, 988077649083298744516263874253594340842144406592472598668744367959965211619359097, 21738954811697603956850052858158792023669479995461135493146224902820764314932982030, 405569564343902482905556179918851970431302360135318102310815665046529974200735736292, 6400363814639069955389162639274337644398449811838183969105532252510054326240517370152, 85302621743438396489037969325074886497199659283190789307295407345131749221191448233626, 957035949578317642510897506533888073386521162451391341943841680713252027699380878514070, 8969909044565269742402080557820719992824685374469769166725660009919047026952250555303001, 69742267020103856480923539981769134389447278195944892526344322623501662069628740821398337, 435331415149734261563120294681056329589007638508938238241777343686634905946117746767596285, 1932087208751102042161729223074521292158002880476949449629781806743020947773656711753865165, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 7758697629824264686924552465007499630, 227267905785150609593961019518695405722, 4041706174755507760100783317543899347656, 7365846646762575852552005515117968474473573983, 109292823961094263348644335784204370212733564272, 868295241132719706514319190359291828791198132370, 4923720433041702658845971385097466316333721630940, 22363310996112633290859292705484988624884297118466, 86500202217915367460943509901214571788150712682232, 295816247251280438309011761834222519698294662038067, 917047553738017719891438324710578296119265870015077, 2622916949915987863956367814517469113078460675814437, 7012246950630515510779273224706212704285998044905267, 17698529051266439094439839050842021473544966831786005, 42499964874063753060913568849372650037562603917911174, 97702583389624071165935233807452878691834160793782698, 216094837979586342060261883458415014662342005704143813, 461893835052854975902556867745855879964177888572092363, 957690749366536364226899184995791534754201630895703750, 1932701816935007800954804481733498638144058518505612947, 3808688176157299778066929750340794302440766830854616273, 7354216758846386246963439439379088521340518281244722330, 13968972389122599258436539187281258732291215874906956914, 26222287450451235577799678872978839094839303110596295687, 48655440392601221968919857823945472207223879114054154379, 89354307715988895629558416051712761663853282268717327918, 162568101683932903630848452473139431113428808347005172321, 293179199871015464946272114107837910336466886517978861933, 524546361821265537753647687379733331235361690929660895765, 938652876987467355916902830733236001719195035248078695855, 1685266641531339208911149781777412512500088429552746173187, 3044944278149954479373073836751774095789562973976848916907, 5547146278307564422314437213986040846010635534316288460868, 10186792072855728897153582407231505884593358930603647758160, 18920209053602101320663601240523851041257358188152839888259, 35560082103950709965530095037991919974288179429747981104727, 66469992737148181804287346025425943891105290390488272703201, 124717906837419476236028814364295219171442284382749775210541, 252413572999158013681775807654267427707845353143532294069695, 1184194036940735816617498531884401530689866818087234246745969, 2750743945737270159677114530393444735888265497509472355280974, 10794935558888704814041579489960149676298879843681339934702891, 53199250794023379845920406310833537349188050966582513280141372, 270850377614403968163179742933096944671939925711058879381591955, 1267160513709949208281641951893678837349867548700728992243904456, 5688669389903625401490162878766904074855478013606363809073662130, 24419248092283279887582260387583015641175237019105291036845572315, 100725208014545366492997130517693375386078623257700115361140071758, 396728615973286420846945696592035930345349647964492174918448051171, 1499801877073678337510319208412319623817211520507822348750032342870, 5452411491299722875199578362155214438613105388912408049527998521071, 19102254270784988817844541693151399627534645619425960916534107923380, 64753233730391557117056962436891241996814858908730992511475292902432, 213462767783621562053839251100686870654975300561711183444919384436931, 686771671521749695395090413080385296654919604352590859155836425234038, 2159637266725330813400435669821493939320808475940299373646223067947465, 6646105986930150196660616119577685789328020458144564705240485623179509, 20037414896561530313022547763685654407498726984196854826525906488080338, 59232976788207539263114733201084345999631933308178101150986654808368233, 171656062844192639606506667377168979289153254946554554386507725416339560, 484198009428289940443101439884362272364852637992231859954456817786111684, 1331106331072887638105194199835414891672431792757083955594790900619205403, 3571717042648512676784031825485990801462155496715205777115802949494593004, 9384860222160548274830909790597932789293465336152795089730682188216484568, 24147501495719087076526036917037360413956926645816149909996177183979823194, 61344370264432908415117086352789009831274965270207890006887842293654201763, 156781238496135945424386862387474457629109929651991123064734974602726196090, 437284142504513557557473498717695448473881447583698213232678345212247834226, 1719787442079840513738001328039299509951691943609084063487375174866203084134, 11987767202722729117150290054931763706130667723578041253310093066997240528605, 116361783361123045455509297719933834376206515714865656149000037264501106124909, 1193051270192758066473668789685423606103795000889532773176134738024120619755156, 11776636807017555837525690063207806893685369507939781764452032367666055713377583, 109667339217635032811553954685214343815718070649452127971595903161227560837699503, 958916223734557118937001344538969076391567696532419965093927619986654985490157855, 7863684463985598774945031779635971297940223558089543459092554855007571168787421965, 60452041987264937297638190818724225371523193629172704080727490035532278457622388747, 435473441591843533166104604714201099594954998441364556502562196773427180277888394937, 2939177688872205148805659593031914653223770276438167635518409055222301833326932690053, 18589353174164245775820894057944537691483848530338594945893118702588865446669054731287, 110088250437066197075628637727078425378580641372422699589790994277572210365027335627399, 609548210670888805183898026263622783569128175562536568952419809385970834525614400586065, 3145896753162651104835387223585714477124990931520071625372718542013483722914841451296970, 15038219991522400792711074719241597041496778179023705711790713422072527351941101364451152, 65727891989212585193398831290070645823093118002128638440340652588907132577902243604383640, 256661464133104379940280211509612651906063713709826322824728178856790429791040601819145109, 848306565845562419302307691507051938974902195857987982315900021296694017297775376948195434, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376]]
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
def heavyM : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Hc k (i+1) : Nat) / 2^260
def shift : ℚ := acc*(muLo - heavyM) - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
/-- `Sheet.price` -/
theorem price : ∀ k < 3, acc * (slot k/Zm) / (own k * 2^44) ≤ kap k/2^8 * (4*D) := by decide +kernel
/-- `Sheet.security_main`, `CenValue.value_nums` -/
theorem security_main : 0 ≤ shift ∧ 0 < D ∧ acc * muLo < c := by decide +kernel
/-- The heavy mean is charged once (`CodeWCovValue.ev_max_le_joint`): its side conditions. -/
theorem joint_main : heavyM ≤ muLo ∧ 2*shift + acc*heavyM ≤ 4*D := by decide +kernel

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
/- [w58] The single-tape security sum of this sheet copy (`security`, bill at the old tape) is removed: it is referenced by no
   other declaration (task 76: stale dead copy). The forgery bound is carried by `KeyW.Security.bill_wide_win` (window bill). -/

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
