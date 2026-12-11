import ShrincsGolf
import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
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
def SZ : Nat := 2760
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 138
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 150
/-- Chain starts are taken mod `A * 2^121 - PSUB`. -/
def PSUB : Nat := 5
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 443 | 1 => 399 | 2 => 443 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries that make a leaf of layer `l` fail with at most `2^-B l`. No counter is sent. -/
def CT : Nat → Nat | 0 => 47689 | 1 => 55335 | 2 => 47689 | _ => 55335
def CR : Nat → Nat | 0 => 628303 | 1 => 884153 | 2 => 925920 | _ => 1307009
/-- **`mTop`**: top pairs that the search of tree 0, 1, 2 offers to the message hash of the leaf above: `CR` and 100 more, which pay for short lists (`room`). -/
def mT (l : Nat) : Nat := CR (l+1) + 100
/-- The same for a few-time top and layer 0 (`Unsent0Num.M0`). -/
def mF : Nat := CR 0 + 100
/-- The lists of trees 0, 1, 2 are too short with probability at most `2^-ER l`. -/
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
/-- Carry of the digest. -/
def T_MSG : Nat := 116350
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth: trees of layers 0 to 3, few-time top with 64 owners (16 and 32 owners use the first levels). -/
def mb : List (List Nat) := [[6, 8, 8, 7, 6, 5, 4], [6, 8, 8, 7, 6, 4, 4, 4], [5, 8, 8, 6, 6, 4, 4], [19, 8, 7, 6, 4, 4, 4], [6, 8, 9, 4, 4]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[8054, 1644, 799, 429, 247, 151, 98], [8265, 1679, 818, 442, 257, 122, 96, 89], [7171, 1585, 807, 332, 235, 122, 99], [7183, 1756, 730, 403, 208, 176, 169], [6761, 1505, 1048, 194, 103]]
/-- Nonce ranges. -/
def R : Nat → Nat | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 15 | _ => 34
/-- **Search cost, computed outside of Lean**: a first search has `E[z^calls] ≤ z^(nodes + X i)`. Trees 0 to 2 and the few-time tops: lists only, for the success chance `1 - (1 - x) z` (`MoU_le`, `sv_le`), and 1 for the second hash of the accepted pair; the offers are in `Sr`. Then the top tree
and the few-time tops with 16, 32 and 64 owners. -/
def X : Nat → Nat | 0 => 27580 | 1 => 30530 | 2 => 21324 | 3 => 12484 | 4 => 10995 | 5 => 12500 | _ => 13925
/-- The same for the top tree at the keygen rate. -/
def XK : Nat := 12517
/-- Hard caps of the lists of trees 0 to 2, and of the few-time tops (`hard_values`). -/
def HB : Nat → Nat | 0 => 134920 | 1 => 178540 | 2 => 123716 | _ => 70828
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3846432559293715549930032874142565 | 1 => 3314937321959258818499682779276580 | 2 => 3846432559293715549930032874142565 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3844894164958147778697168459355404 | 1 => 3307506442500997944281898101581310 | 2 => 3844894164958147778697168459355404 | _ => 3307506442500997944281898101581310
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 4000 | 1 => 22417 | 2 => 4000 | _ => 22417
def K_MSG : Nat := 14923
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 8265
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 156
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 190 | 1 => 164 | 2 => 190 | _ => 164
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- `z^n ≤ sn/10^12 * 2^ip`, grid `2^-14`: `rows`. -/
def ws : List (Nat × Nat × Nat × Nat) := [(394921, 1, 11260, 1610217819161), (818418, 3, 8137, 1410926726350), (872659, 3, 11933, 1656723128457), (882276, 3, 12606, 1704571575165), (599610, 2, 9204, 1476076586799), (951352, 4, 1058, 1045776963155), (593354, 2, 8766, 1448976482653), (931, 0, 66, 1002796120741), (699232, 2, 16178, 1982645518185), (1591204, 6, 13078, 1738951593451), (2025383, 8, 10702, 1572650668957), (2002856, 8, 9125, 1471151476547), (1120, 0, 79, 1003347792754), (931, 0, 66, 1002796120741), (1120, 0, 79, 1003347792754), (939179, 4, 206, 1008753194486)]
/-- Over 10^10: counter search; then `a0 b0 a2 b2 zF`. -/
def SrN : Nat → Nat | 0 => 11645273365 | 1 => 11965120288 | 2 => 11645273365 | _ => 11965120288
def ab : List Nat := [11147960553298, 465644, 1196003124950962, 8930442355634, 118923390713]
/-- Potential after `j` rejected positions, over 10^6. -/
def U : List Nat := [20244895049, 20334099232, 20424092956, 20514886749, 20606491331, 20698917613, 20792176703, 20886279908, 20981238744, 21077064935, 21173770422, 21271367365, 21369868150, 21469285392, 21569631944, 21670920899, 21773165599, 21876379637, 21980576866, 22085771404, 22191977642, 22299210246, 22407484160, 22516812180, 22626676949, 22625483338, 1000000]
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11779288427085613129952365, 85744844971272583548217794963629914601859190), (11779514717610127693201547, 85728796484457853971430035053517745557060731), (11946088842590482519274141, 74694159082460324008533967906807430700376013), (14135146112502735755942839, 12214895675368288588757502201831101958258721), (14135417661132153231841856, 12212152276535811030159769649034603522384412), (14335306611108579023128969, 10351042922864891422765080849709402962419106), (16962175335003282907131406, 1178441025337489981836167056221172419012439), (16962501193358583878210228, 1178123426772128591613787615167594038719283), (17202367933330294827754763, 966097748840157360488501145092126106085443)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 43
def kap : Nat → Nat | 0 => 6838456287 | 1 => 4103073772 | _ => 2461844263
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 20
def MN : Nat := 132
def SN : Nat := 99993

/-! ### Trees and codes -/
theorem tree_full : ∀ l < 4, deep l % 2 = 0 ∧ deep l / 2 + (N l - deep l) = 2 ^ (ht l - 1) ∧ N l % 4 = 0 := by decide +kernel
/-- `Sheet.counts`; words without the rule have 7 absorbing digits below `fM l`. -/
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l := by decide +kernel
/-- Number of folded pairs (`foldM`). -/
def fM (l : Nat) : Nat := (L l - 7 + 1) / 2
/-- Words of 7 digits below `m` and `n` digits below `w` with digit sum `v`. -/
def coef2 (m w n v : Nat) : Nat := ((2^(160*m) - 1) / (2^160 - 1)) ^ 7 * ((2^(160*w) - 1) / (2^160 - 1)) ^ n / 2^(160*v) % 2^160
theorem rule_counts : ∀ l < 4, fM l < w l - 1 ∧ ((List.range 3).map fun j => (L l - 7).choose j * coef2 (fM l) (w l - 1) (L l - 7 - j) (V l - j*(w l - 1))).sum + NS l =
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
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 31 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 47000 ≤ 2^144 := by decide +kernel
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
def base : Nat := O1 * O3 * 173*167*143
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
/-- `Sheet.digest`, `Params.hmsg_constants`, `DigestProof.rads` -/
theorem digest : Z1 = 2^T1*O1 ∧ Z3 = 2^T3*O3 ∧ RAW = 18+T1+T3+52 ∧ RAW + W1 + W2 + W3 = 256 ∧ K_MSG = Q1 * Q3 / T_MSG ∧
  0 < Q1 ∧ 0 < Q2 ∧ 0 < Q3 ∧ 0 < K_MSG ∧ W1 < 64 ∧ W2 < 64 ∧ W3 < 64 ∧ Q1 * base < 2^W1 ∧ Q2 * 255^6 < 2^W2 ∧ Q3 * 255^6 < 2^W3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
/-- `BudVDigest.acc_nat`, `Security.sheet_acc` -/
theorem acc_nat : 2^RAW * base * 255^12 * (Q2 * K_MSG) = Z * (2^52 * 173 * 167 * 255^12 * 143) * (Q2 * K_MSG) ∧ 0 < acc ∧ acc ≤ 1 := by decide +kernel

/-! ### Size -/
theorem carried : A * 2^(120 - (mb.getD 3 []).getD 0 0) ≤ T_MSG * (THI * 2^TLO) ∧ ∀ l < 4, A * 2^120 ≤ CT l * (CHI l * 2^CLO l) := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
/-- Raw bits: salt, 133 chain values, path nodes less the matched bits, few-time top with 16 owners, carried remainders. -/
def rawBits : Nat := 97 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) +
  (120*4 - ((mb.getD 4 []).take 3).sum) + TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def small : Nat := H1 * A^132 * A^(8+9+8+7+4) * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
/-- **Size**: 0.03 bit to spare, and one byte less does not fit. -/
theorem wire : 2^rawBits * small * 101 ≤ 2^(8*SZ) * 100 ∧ ¬ 2^rawBits * small ≤ 2^(8*(SZ-1)) := by decide +kernel
/-- A shallow leaf of layer 1 or 3 has no last matched level; the few-time top then has one level more, with 4 matched bits too. So every route sends the same number of bits. -/
theorem routes : (mb.getD 4 []).drop 3 = [4, 4] ∧ (mb.getD 1 []).getLastD 0 = 4 ∧ (mb.getD 3 []).getLastD 0 = 4 ∧ (∀ i < 5, (mb.getD i []).length = (ls.getD i []).length ∧ R i < 2^7) ∧
  ∀ i < 4, (mb.getD i []).length + 2 = ht i := by decide +kernel

/-! ### Calls of verify and keygen -/
def verifyCalls : Nat := 2 + (40 + 37 + 12*34 + 47) + (9+10+9+9) + 4*2 + (V 0+V 1+V 2+V 3)
/-- **Verify calls**: 2,263 of 2,263. -/
theorem verify : verifyCalls = 2263 ∧ verifyCalls * 5024 ≤ 4121 * SZ ∧ ¬ (verifyCalls + 1) * 5024 ≤ 4121 * SZ := by decide +kernel
/-- Calls of a tree without the search. -/
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 2) + prf (N l) + (N l - 2)
def keygen : Nat := tree 3 + 1
/-- **Keygen**, 308 calls to spare. -/
theorem keygen_ok : keygen + XK + 308 = BUDGET_KEYGEN := by decide +kernel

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
theorem fuel : (340:ℚ) ≤ 2^26 * (13/16) * acc ∧ 340 * 2^256 ≤ 2^26 * (Zw * (2^52 * 173 * 167 * 255^12 * 143 * (Q2 * K_MSG))) := by decide +kernel

/-! ### Shapes, hard caps and failure of the searches (`SkelSearch.shape`, `SignerCaps`) -/
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one)
open ShrincsGolfCandidate.Match.Caps
def shape (t nd : Nat) : Nat → Nat → Nat → Shp
  | 0, _, _ => .tip (R t)
  | m + 1, d, i => if m = 0 ∧ nd ≤ 2 * i then .tip (R t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then 0 else (mb.getD t []).getD d 0) (if d = 0 then (if t < 3 then mT t else if t = 3 then 1 else mF) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
/-- Layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def tr (i : Nat) : Shp := if i < 4 then shape i (deep i / 2) (ht i - 1) 0 0 else shape 4 (2^i) i 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2
/-- **Hard caps**; all below the keygen budget, as the cost proof needs. -/
theorem hard_values : (List.range 7).map (fun i => hard2 (tr i)) = [134920, 178540, 123716, 132650, 56396, 63148, 70828] ∧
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

theorem s0_0 : jt (1 / 2 ^ 126) 6 8054 884253 ≤ 1 / 2 ^ 40 :=
  jt_small 6 8054 884253 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8054 884252 518292 4092 338 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1644 8054 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1644 8054 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1644 8053 26624 3998 63 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 799 1644 ≤ 1 / 2 ^ 40 :=
  jt_small 8 799 1644 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 799 1643 13007 3804 53 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 429 799 ≤ 1 / 2 ^ 40 :=
  jt_small 7 429 799 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 429 798 14055 3688 54 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 247 429 ≤ 1 / 2 ^ 40 :=
  jt_small 6 247 429 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 247 428 16305 3573 55 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 151 247 ≤ 1 / 2 ^ 40 :=
  jt_small 5 151 247 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 151 246 20105 3464 58 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 4 98 151 ≤ 1 / 2 ^ 40 :=
  jt_small 4 98 151 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 98 150 26339 3374 63 40 (by decide +kernel))
theorem s0_z98 : jt (1 / 2 ^ 126) 0 11 98 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 8265 926020 ≤ 1 / 2 ^ 46 :=
  jt_small 6 8265 926020 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8265 926019 531833 4092 345 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1679 8265 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1679 8265 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1679 8264 27188 3994 63 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 818 1679 ≤ 1 / 2 ^ 46 :=
  jt_small 8 818 1679 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 818 1678 13314 3791 53 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 442 818 ≤ 1 / 2 ^ 46 :=
  jt_small 7 442 818 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 442 817 14476 3671 54 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 257 442 ≤ 1 / 2 ^ 46 :=
  jt_small 6 257 442 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 257 441 16955 3553 56 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 4 122 257 ≤ 1 / 2 ^ 46 :=
  jt_small 4 122 257 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 122 256 32628 3543 67 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 96 122 ≤ 1 / 2 ^ 46 :=
  jt_small 4 96 122 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 96 121 25815 3250 62 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 89 96 ≤ 1 / 2 ^ 46 :=
  jt_small 4 89 96 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 89 95 23977 3140 61 46 (by decide +kernel))
theorem s1_z89 : jt (1 / 2 ^ 126) 0 11 89 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z96 : jt (1 / 2 ^ 126) 0 11 96 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 96 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 7171 1307109 ≤ 1 / 2 ^ 51 :=
  jt_small 5 7171 1307109 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 7171 1307108 923240 4092 550 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 8 1585 7171 ≤ 1 / 2 ^ 51 :=
  jt_small 8 1585 7171 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1585 7170 25675 3978 62 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 807 1585 ≤ 1 / 2 ^ 51 :=
  jt_small 8 807 1585 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 807 1584 13136 3764 53 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 6 332 807 ≤ 1 / 2 ^ 51 :=
  jt_small 6 332 807 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 332 806 21824 3711 59 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 235 332 ≤ 1 / 2 ^ 51 :=
  jt_small 6 235 332 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 235 331 15524 3428 55 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 4 122 235 ≤ 1 / 2 ^ 51 :=
  jt_small 4 122 235 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 122 234 32628 3494 67 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 99 122 ≤ 1 / 2 ^ 51 :=
  jt_small 4 99 122 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 99 121 26602 3230 63 51 (by decide +kernel))
theorem s2_z99 : jt (1 / 2 ^ 126) 0 11 99 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1756 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 8 1756 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1756 7182 28427 3910 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1754 7182 28427 3910 64 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 730 1756 ≤ 1 / 2 ^ 140 :=
  jt_big 7 730 1756 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 730 1755 23787 3688 61 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 728 1755 23787 3688 61 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 403 730 ≤ 1 / 2 ^ 140 :=
  jt_big 6 403 730 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 403 729 26426 3494 63 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 401 729 26426 3494 63 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 208 403 ≤ 1 / 2 ^ 140 :=
  jt_big 4 208 403 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 208 402 55071 3505 81 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 206 402 55071 3505 81 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 176 208 ≤ 1 / 2 ^ 140 :=
  jt_big 4 176 208 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 176 207 46733 3277 76 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 174 207 46733 3277 76 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 169 176 ≤ 1 / 2 ^ 140 :=
  jt_big 4 169 176 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 169 175 44907 3214 75 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 167 175 44907 3214 75 100 (by decide +kernel))
theorem s3_z169 : jt (1 / 2 ^ 126) 0 15 169 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 15 169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z176 : jt (1 / 2 ^ 126) 0 15 176 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 15 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6761 628403 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6761 628403 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6761 628402 435303 4092 293 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 8 1505 6761 ≤ 1 / 2 ^ 36 :=
  jt_small 8 1505 6761 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1505 6760 24386 3991 61 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1048 1505 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1048 1505 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1048 1504 8512 3756 49 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 194 1048 ≤ 1 / 2 ^ 36 :=
  jt_small 4 194 1048 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 194 1047 51425 3894 79 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 103 194 ≤ 1 / 2 ^ 36 :=
  jt_small 4 103 194 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 103 193 27651 3495 63 36 (by decide +kernel))
theorem s4_z103 : jt (1 / 2 ^ 126) 0 34 103 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z194 : jt (1 / 2 ^ 126) 0 34 194 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 194 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z1048 : jt (1 / 2 ^ 126) 0 34 1048 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 1048 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8054, 884253, 1461501637330902918203684832716283019655932542976), (8, 1644, 8054, 1461501637330902918203684832716283019655932542976), (8, 799, 1644, 1461501637330902918203684832716283019655932542976), (7, 429, 799, 1461501637330902918203684832716283019655932542976), (6, 247, 429, 1461501637330902918203684832716283019655932542976), (5, 151, 247, 1461501637330902918203684832716283019655932542976), (4, 98, 151, 1461501637330902918203684832716283019655932542976), (0, 11, 98, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z98.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8265, 926020, 22835963083295358096932575511191922182123945984), (8, 1679, 8265, 22835963083295358096932575511191922182123945984), (8, 818, 1679, 22835963083295358096932575511191922182123945984), (7, 442, 818, 22835963083295358096932575511191922182123945984), (6, 257, 442, 22835963083295358096932575511191922182123945984), (4, 122, 257, 22835963083295358096932575511191922182123945984), (4, 96, 122, 22835963083295358096932575511191922182123945984), (4, 89, 96, 22835963083295358096932575511191922182123945984), (0, 11, 89, 1), (0, 11, 96, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z89.trans (by norm_num), s1_z96.trans (by norm_num)⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 7171, 1307109, 713623846352979940529142984724747568191373312), (8, 1585, 7171, 713623846352979940529142984724747568191373312), (8, 807, 1585, 713623846352979940529142984724747568191373312), (6, 332, 807, 713623846352979940529142984724747568191373312), (6, 235, 332, 713623846352979940529142984724747568191373312), (4, 122, 235, 713623846352979940529142984724747568191373312), (4, 99, 122, 713623846352979940529142984724747568191373312), (0, 11, 99, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z99.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1756, 7183, 1152921504606846976), (7, 730, 1756, 1152921504606846976), (6, 403, 730, 1152921504606846976), (4, 208, 403, 1152921504606846976), (4, 176, 208, 1152921504606846976), (4, 169, 176, 1152921504606846976), (0, 15, 169, 1), (0, 15, 176, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z169.trans (by norm_num), s3_z176.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6761, 628403, 23384026197294446691258957323460528314494920687616), (8, 1505, 6761, 23384026197294446691258957323460528314494920687616), (9, 1048, 1505, 23384026197294446691258957323460528314494920687616), (4, 194, 1048, 23384026197294446691258957323460528314494920687616), (4, 103, 194, 23384026197294446691258957323460528314494920687616), (0, 34, 103, 1), (0, 34, 194, 1), (0, 34, 1048, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z103.trans (by norm_num), s4_z194.trans (by norm_num), s4_z1048.trans (by norm_num)⟩) _ 163688183381061126838812701264223698201464444813320 (by decide +kernel)).trans ?_
  norm_num
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6761, 628403, 23384026197294446691258957323460528314494920687616), (8, 1505, 6761, 23384026197294446691258957323460528314494920687616), (9, 1048, 1505, 23384026197294446691258957323460528314494920687616), (4, 194, 1048, 23384026197294446691258957323460528314494920687616), (4, 103, 194, 23384026197294446691258957323460528314494920687616), (0, 34, 103, 1), (0, 34, 194, 1), (0, 34, 1048, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z103.trans (by norm_num), s4_z194.trans (by norm_num), s4_z1048.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314256 (by decide +kernel)).trans ?_
  norm_num
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6761, 628403, 23384026197294446691258957323460528314494920687616), (8, 1505, 6761, 23384026197294446691258957323460528314494920687616), (9, 1048, 1505, 23384026197294446691258957323460528314494920687616), (4, 194, 1048, 23384026197294446691258957323460528314494920687616), (4, 103, 194, 23384026197294446691258957323460528314494920687616), (0, 34, 103, 1), (0, 34, 194, 1), (0, 34, 1048, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z103.trans (by norm_num), s4_z194.trans (by norm_num), s4_z1048.trans (by norm_num)⟩) _ 724904812116127847429027677027276377749342541316128 (by decide +kernel)).trans ?_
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
def opC : Nat := L 3 * (w 3 - 1) + 2 + 5
def sibC (l : Nat) : Nat := L l * (w l - 1) + 2 + 5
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
def msCyc : Nat → Nat | 0 => 86000000 | 1 => 110000000 | 2 => 79000000 | 3 => 85000000 | _ => 50000000
theorem cycles : msSum 0 256 + 4000000 ≤ msCyc 0 ∧ msSum 1 496 + 4000000 ≤ msCyc 1 ∧ msSum 2 256 + 4000000 ≤ msCyc 2 ∧ msSum 3 206 + 3000000 ≤ msCyc 3 ∧
  ∀ i < 3, msSum (4+i) (2^(4+i)) + 4000000 ≤ msCyc 4 := by decide +kernel
/-- Hash blocks and own cycles as in `IfaceSign`, with the 214,173 cycles for 4 leaves of 2,766. -/
def trBl (i : Nat) : Nat := N i/4 * (4*(L i*(w i - 1) + 2) + 5) + hard2 (tr i)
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
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Pu
/-- Firewall gap `CodeW.Fire.tabN` (`CodeWFireTab.lean`, branch `match`), over 2^300. -/
def Gt : List (List Nat) := [[0, 68674359769520097641322794993296885924, 2318195164794882889067659556846581516230, 45114781027916833229562888594180629200569, 664260685854789559477447360153865948960503, 8417571779278936541920509072101550838338712, 93052075275336895366126283649338733767462721, 936866122167366662548751913785658261695536697, 8767331070165800260568525356297017673780989122, 41256911480716726562845111002471079682878590833, 190762906574000983885814051100005507410699302793, 882368362544029823108758936298846072793556825208, 4193696398650465165859644081714287633076857111442, 21110491575018348271848042904782823554101611331228, 106040533463240793963848222683540250262678656417205, 456049469938477405551325091324657951316289749662728, 1713898749616577319606632213550026146614976976958569, 5471900122511711209705502003312945573471837482505580, 17345531744426195996045658755716165081445373715876394, 54599467623931159328011357084162590269478862289189353, 170652189878973632447602763259080863263533886377795549, 529466017755405631643634824696308486992633290298805139, 1630039444877977763064343042189240506299053203943406479, 4980410650344949429255100816410713972681911666600030367, 14985369848358238241350904710861369795810999016523880472, 41261322130868045830436657058967034820789588335558716873, 105541375800152327029789933109624359635981410000220743007, 253950136301550277472242689956686727769495310152053642828, 580294677564925162447309544896487015463811187478777361650, 1271755075913334159480655409013813381348034644978686776075, 2764657367040093675775291955341603791096662673187978586428, 5964164557395189087467842990813848651880616456231698236928, 12772899188820753779109606553035815505179353228870869407321, 27120631023755634503428590797226788035054000677104216208577, 56911828432073515509394262029665318448962434116580463969615, 118682547120032537742170529798755082224023237583940162497271, 246026465044829804527130789927122557598567525943839093623979, 493843634216413419390022598044566546502579170727357843219592, 961984009171010293609358657201629820311094202201770520625069, 1837548218616396615287096491937915074261772137728998446562692, 8316480436205170432426546852428510952519590522880897793174376, 12181651138065999374513286572709959451294483454825395810132583, 22511792507853190201709793408646842180538236961502866035456703, 63250794516246556003475537024721204978043953787982019007081719, 301108199427105298311586487304151568317132894060509658185061445, 1145010386219125714242622695280746274051972780731621046969596175, 4727931125306481010461947927174536641380036833509995611910679904, 19415507888335399285757543965927790942793082778503484626790352998, 79070897171779278391252304993024552079758722435641934238523450546, 298668577807794024530896306383301104195077267830238643362560082567, 1094641287249573889315282401988226776620470146347209702761245328924, 3876117688573386549022284100926057359530303047743128403262389016351, 13260190287253824004958905755351520140443955565583022127596735831669, 43955548211103292961985828947052794177774122386311535835884721200011, 141836550559785141367595462044109156633909959604194862921228344723408, 447113944490697645048640122903687423566084668413040101248436637350787, 1379147480479610925740865496221915164512898810391303991351922660850388, 4167408508979398269302406883128636224795549272912568383998412288367350, 12350738852460543276627104507890943485905526917603108950916010493204013, 35931234900068444233349212610666062032236397015785996547105275890624590, 102687513602542294422216066027249593703985280989073290587300882511734135, 285979967986453551690339350777178727003087926482403026247604459050666041, 776839018686022765216011428145599677946621894083868323035602112693745490, 2060337294833418774273524567902779141670810988969469098776169145865160587, 5377718591917225624726152308629050071656479298035559588601118287947176120, 13634250826195142380270720332590587231248349797970612732316491032846233034, 34042084555115480303580077187409111195032714197494699147970045296969759123, 83846821259659461266083656929474274750679413666456450156196835370458885066, 203782934692145239195213441429908455573992196586343683272696226727623174153, 488944024216934982787845773011040702047018450388323184941583707026073329659, 1158763438840249208024834743538346371692977919332124268920907672653585081276, 2713964982194285568177844755430523521542769973018650549585634650982281149539, 6283116686145889554325583521666916675364897911695454744287086249872824996295, 14276766032501743029454533138138350964296839761867226057545212372767412612467, 31959949083371551880481702880444795619738237690264280660688068531983917197864, 71135526089277956492271619071754871061876418977657904737049464802942170378439, 176760926553811568220421004826231077047429884704181911095928720727494838231004, 1140013525882576243989444885729168717023660051007562617220345628412092059080560, 25512697488952026653932418270676724707971357317522575286504934419974005990748975, 647187764504753784223105679071993974223542623048636983290648287379842176752647341, 14239312587933655508078350250826857024354005588546708474112086441086443823776233091, 265669222324975725548162586593590306288177687325576718915476133354512533111544800171, 4193083153436616549532432236725639963245751038697540063625500645869259132897325121607, 55898922940316525420410540431958338955331613417644306813293371819354590319336104471816, 627501617248669319747298683729133308866868363773109810598544028918240369504987175738606, 5888903123081691958119641048505561701612282356738917928698641369631498726944650643281866, 45931149052577688973992761340308797164367528174435773517183178863935343996400891095670339, 289159659509097792626662568934430604691397011309383674600221864816969496437133629462510410, 1322197721731198300709258954334515527519624306886777494066840553668419811327473053800171568, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 18341388697496947417991662833012158555, 591819401243076532500829767626662048834, 11144857802902333325166697056790261289209, 159834273895708901545634523299472260001490, 1981581537458966367425019978608418592056020, 21501417107618527497263947298060780784080480, 213034805206314249608920175659873808573908868, 1965987060772481653896535995745922151275170295, 9139193264882965995232727474005647196088855316, 41806773015231225483410841530197009076889864234, 191557263173044052846222486836896533718544014716, 902868323239732687591938699734076524087743841557, 4511579173471359286356688159306269493301072515855, 22515427435379522175205789522675023444425521212149, 96279181701786162649255069569289550480991475653956, 360011808574622386860749773618409642511825940074816, 1144325878893940685928138099483504272431669846916353, 3613447918266657748788490640616307265302290170187936, 11336134808532646644545710501776857986900023946302725, 35328937034356503124872764703300688405573800273542961, 109340449247341472684040295234118170845908789374638303, 335916329045575451638753060533589395654960410953743796, 1024567354788458478299588541918844418132629945936979654, 3078397610246198928043557446109142784159486235284048575, 8466628040791933402336721494419478540319770065174910738, 21638053172972170000144083497046401969930574850939899304, 52033224128468122873176363210493409007555351955293297186, 118855179122884950979550044052322955451905800884152574522, 260437190076107527376070172615978007507483733515391408613, 566182764374208997246914704183419994760478257805781604167, 1221687730443992051493584063363478143996987671736413381203, 2617393289258134247575253441820691592873777716248365932304, 5560534059064651322934322454866845302027362014652759053642, 11676701105968788280504299265035683770315410948156060914108, 24370878316185137759382423776940177725803819987189695906932, 50578324030219399758957329605127962195023168439074863494719, 101784758503218383274837122721854054492283520633479773856348, 200220950051783246223602606851542255269036562149144165226091, 398400244915012865975731722728813656341008318887241432662314, 1878456217119717302011812120009647251428478842527303106609511, 3570452427006803191433859069138582301832556690301036384887762, 10993600962966782935340335531415641248647885200740574599955843, 47838118486115179999572418812363336478428475653924618099102316, 237874793004564617193076480616682774215288619162723141371453351, 1060871059431209113204282552400319409981695639963216690074739680, 4616195077262079465644584711886785848547750110474688828778935253, 19266728170194704675587742236869819108668415185960799510560531944, 77521801670339285578803546529285010523962295455402975256267519981, 296635484836304805190251685375506719946876617707192397225076514612, 1092010231772922807098754248377176391008918732118181795728183354113, 3872755654802336564813123411246970321175607307125653695978488522356, 13255943173164355846368148325095112406476630249675993595978746273124, 43950224159203289109693444824075881225906150768708140079398859443287, 141829894397724594471778999659977828104148899611991709810762460780295, 447105553649874108205817205184122211770165798811457388863002022287579, 1379080252853619294069777523800577957413188923171665972154647255432122, 4167324448985591422105108506131212821577239792631398483156211927416835, 12350633738404202072475165830680158480295402234124246921382333574284018, 35931103447785037405670660384391079758681903763372120121404553110686889, 102687349197220087094120804358861170649978790493365823533778296863929199, 285979763567933754432133253591492628179345795257415563894413980534243558, 776838454039253161063581127978682103637803937155600010022863375826636477, 2060236456446389562486921058792916369092143422688040115604464720442637998, 5357064909983621836804744600003514833124137281161445465456389450451328902, 13609363018686231084529636165562713936952794336374447545122760776274367730, 34012145600790331129228835054073466546470647339629329900469942773144725868, 83810796190860768929521692805749587442487933139170309634015382164233522198, 203739572107640605675474735703258879763948304619714506143918387201527252812, 488891809304852538487116582246473168729764930718869964344810915700395073523, 1158700535301374676832638345987157824022502445723207850672393939229311281071, 2713889162250514641631011453762716626091574144427388173568010492976152344269, 6283025269277070390432520629517981981246130056990360569489183640103784356544, 14276656617062866771710933077153285176288889906932139063747651554652909711435, 31959818698189877102914567844171809027392235538118481000851510782918911103406, 71135371020166738089002608677850894834248522205323810829140144357131559270229, 176760741909092896996384825361343637312372882348892078929263955302427665829533, 1140013305710794993738170928962638200523295894343945536436815727021954266260568, 25512697225991950579708614753035725579271876140810197764883536792285497712356516, 647187764190104897480259682232579843373461967538963987724900085133355310267506542, 14239312587556267903849976004071372292281005958376602660907431185906269350624156685, 265669222324521792446848947090828838205561546249405196408432859701723152699127825226, 4193083153436068638489872205030800865494819951474403528168345587285503013191729930828, 55898922940315861236455067766844739029781721329611632495234017714905586820292279329018, 627501617248668510354482404814571818640496524447893310964478024186096742747880040667142, 5888903123081690966015150240368806610503490018974858534690923688726895965993200054561052, 45931149052577687748716180092275532279935374538774985109487394372935781715165978609639716, 289159659509097791108585976198771384069370143088524082756554071423368873505509960850968335, 1322197721731198298967610754964536950402782354148120411805278238855539871399541134062574832, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376],
  [0, 5482070701272555521228768697089913376, 173726060683088975798677585563728468109, 3247594772064030455717848648974573388755, 6137186308713523030553861719825982938627328569, 93670720202594102171782304512059824648232982909, 761474455056390732276220937644647967467567548557, 4401909004250794165745815039799249417033885425477, 20325639764215105211973487099223145551443109317885, 79755616703486655934577479674354321164110630563793, 276228326092993843107424091275464259685327497934229, 866049678850198264137297578900618218026886960878392, 2502321832164250989085925072166942441016277112208862, 6751472370707869545079179125982334988458341180886673, 17182513380731615999521901107940532151945034540363670, 41573815638204100846169836756642231829926380661445091, 96234350230636938124960588086276498328551160292796669, 214192043654375113805174848533171341906245463597037033, 460434340178185008079393707649223771071502166286221527, 959473213786498785716612176467163857844025574545153218, 1944573154767992795858764360653862265623883845368382929, 3844723407324281060684364249565333112406281542475468161, 7438234391215951935681722100297742185109567121126675740, 14127775537239857046964813971635783991145997831012008882, 26441686056370054109361063149094835568933700745740402374, 48799302235000605962741453533878543240254092795183038355, 88939130540153211802400855209405559731762520298226093542, 160265955047135435316142167365891936536251196133806146972, 285788645336297942540204270874810135432762132429934423195, 504858089544442882862174903331912899872873173313148260851, 889096553616731071078545690241011878298036014459276259270, 1565719430112740861145525490251362503144454834692090298249, 2765916064143776206697381794001321356076934082006712693509, 4913782187684615905348735123584248687917845622193929994251, 8788078542241818466370538465724032751748474757983883883498, 15883628407717714914551760624386259615385821074334412494713, 29063834201549199138823498690729391243809423898613428400782, 53130561618879547783297755932982691273917625608716585953762, 98243152819234578605568950282528455590726554545972779525184, 199632516624474450775246625086937552670948556149173074447159, 944958733195455761893970154413915557974334919855918874095744, 2344887098061441818412555277946945582136389671507045879257858, 9674305389687091363481749269769433307059763569058193960348644, 48041649081525687707184858497620789194887585608331130880160364, 241136375551341269192154863398356409521119704623813280453031830, 1112324069150990489865842898034621153670515084141001067290431107, 4897781512912675481655152493023722253478738654771939588377512746, 20562947345816195474217319928331469183550571677320929271268620481, 82805621430408814159555870327821187564418287529736622056796694415, 318618694387163487470035123119277614684343372393277617339180062624, 1177993998731676480805127915722080020967135407414012020695741218228, 4194620690932781057643932069821437573706284781383719436510619573878, 14419027127259035784546103510506298149375025247372746082508626494011, 48033425457960031382410097942798151064295603888465380267473754638593, 155813320328122863637332218061396758384155596878218712098727564537934, 493905966007417939019514743552242549428236000413540638602260284954585, 1532363397680142042786245385357260587480418846820690091010067910845128, 4659271672069064572232722945225650094443648986454207764785304473536177, 13898857160339235526802917515081419355799739467530342959798525979039407, 40708238177851603603661540180402839332385231035615100296572790865177072, 117039119540221783771686724480780836252158785828767685740245555483012181, 328000908211487005790172632961531183155347424522747285599055699329890689, 896916514175063228686924210009560092451103997666014433121122406368392722, 2396144947679378475736765594870287596071425101130067407701879919690449219, 6273251561122392552465284111213404265973571177151971465785184020584605357, 16093032432861762075000553999590625427924085527664132683903215225988822579, 40797981000919320470503954923082740943716289672844927655307707191374618222, 104363033622162464259948109034172881913549780605077924352612542075084859628, 294956251620065257732506103845264675490817562756053676793687008239435119283, 1208865388411724606238756683991615738666446249924811537979581296792061681763, 8797216164058725299019303920326320760434670669470435609924843060635348628868, 86839959324177002123777887186088195456093814553993898450837869467654057244698, 894107016820414816418840755189598628804394872812316012702345347202831498801651, 8834206786038919013358371426126552374574588358862687709029789638419298579743899, 82284840200330441274952072441468228281650208729964882922882828554017721193250008, 719525823445682028321343559406603306620068240123976103087079530139845516909059652, 5900620525059346549428586653163382979139764647009919771882023710739054041597203845, 45361170582919555780714046836882730910417973425739482872278585254536583508173391928, 326765275892937682393907736100340168808086871440700373709300380156536084706605241173, 2205476447371611729305358670922289544217890866058953988450881688317710358535628301212, 13949213937837328749347986331729088549074685522540595884522200049119543844731006788730, 82614846315374266152402328979508956681768589860030187710869055662869998787222370950304, 457538633992153524447194285358472587985694008742359641090976574881475573371422317079379, 2363010847031163453530779265649655149226004272533162822586348075013747092427037790787388, 11316925763946346652409818648868910246438445425939836428902445117768525120422947534048817, 49694733873667407385504145958186373247516101052652045316518612236921103063192967810442100, 196251816676981084687951063815513541075366779429375299916025754075038991961390217193779465, 667122040259378924499136300254735866033446603394699432774613468345934063734877464245474928, 1747036769545307417954432623311867983074958383870744108222297302371898876108638770935388322, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376]]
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
/-- Fewest hash calls of keygen; the search only adds calls. -/
def qMin : Nat := keygen / 6
def rateA : ℚ := Btot + 2/2^140 + (2^44*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + (1 + 2^31)/2^197 + (2^101*m2C + 1/2^367)/2^96
/-- The whole bill per query, in units of 2^-127. -/
def bill (r : ℚ) : ℚ := ((1 + 1/2^80) * ((1 + 5*(1/2^24))*r + 4*(1/2^160)/qMin) + 1/2^145/qMin) * 2^127
/-- `Closing.numbers`. **Security sum.** -/
theorem security : 0 ≤ Bs + fire ∧ 0 ≤ half ∧ 0 ≤ m2C ∧ 0 ≤ hb ∧ 9/2*c ≤ 5*Btot ∧ bill rateA ≤ SN/100000 ∧ bill rateB ≤ SN/100000 ∧ (SN/100000 : ℚ) < 1 := by decide +kernel

/-! ### The modulus of the chain starts is prime (`NumPrime`) -/
open ShrincsGolfCandidate.S2795.Red (prime_of_lucasOk)
private theorem prime_0 : Nat.Prime 130855709 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 43, 47, 16187])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 261711419 :=
  prime_of_lucasOk (a := 2) (qs := [2, 130855709])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_0, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 4710805543 :=
  prime_of_lucasOk (a := 6) (qs := [2, 3, 3, 261711419])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 809313807937 :=
  prime_of_lucasOk (a := 7) (qs := [2, 2, 2, 2, 2, 2, 3, 107, 39394169])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 448969976996370183820577743 :=
  prime_of_lucasOk (a := 5) (qs := [2, 3, 19, 1033, 4710805543, 809313807937])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2, prime_3, by simp⟩) (by decide +kernel)
private theorem prime_5 : Nat.Prime 2137995030456714815353591212167 :=
  prime_of_lucasOk (a := 5) (qs := [2, 2381, 448969976996370183820577743])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_4, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 10) (qs := [2, 3, 3, 3, 5, 635533, 2137995030456714815353591212167])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_5, by simp⟩) (by decide +kernel)
end Next60
