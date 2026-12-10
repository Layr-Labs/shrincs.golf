import ShrincsGolf
import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWFireTab
/-! # Number sheet of S = 2,759 (`Next60Num.lean`)

Champion `CHAMPION_137B` (S = 2,759 B):
* **Weighted rounds 0 & 1 (`r01_512_r1m2`, 512 ranks each) + weighted middle words (255 ranks)** (`CodeW.roundN`, `CodeW.tableFacts`).
* **Staggered 3-chain 1-block folded leaf (`cyclic_1blk`, offsets 0, 3, 6 mod `foldM`)**: saves 4 verify calls (`2262 <= 2263`).
* **Tree-4 bottom-level tip matching (`bt4 = 3`, `R 4 = 117`)**: saves 3 bits on every FTS top route.
* **No counter is sent**, `A = 137`, `H1 = 148`, `PSUB = 83`, `N1 = 992`, `N3 = 412`, `T_MSG = 112600`, `Q_MIN = 380688`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Next60
open ShrincsGolf
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (coef prf slot LD ZR expsum cdv sm s3 fr at2 own fire)

/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2759
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 137
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 148
/-- Chain starts are taken mod `A * 2^121 - PSUB`. -/
def PSUB : Nat := 83
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 444 | 1 => 400 | 2 => 443 | _ => 400
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries that make a leaf of layer `l` fail with at most `2^-B l`. No counter is sent. -/
def CT : Nat → Nat | 0 => 46311 | 1 => 53947 | 2 => 47343 | _ => 53947
def CR : Nat → Nat | 0 => 614287 | 1 => 871852 | 2 => 925508 | _ => 1288824
/-- **`mTop`**: top pairs that the search of tree 0, 1, 2 offers to the message hash of the leaf above: `CR` and 100 more, which pay for short lists (`room`). -/
def mT (l : Nat) : Nat := CR (l+1) + 100
/-- The same for a few-time top and layer 0 (`Unsent0Num.M0`). -/
def mF : Nat := CR 0 + 100
/-- The lists of trees 0, 1, 2 are too short with probability at most `2^-ER l`. -/
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
/-- Carry of the digest. -/
def T_MSG : Nat := 112600
/-- Digest: raw bits and three words. -/
def RAW : Nat := 99
def W1 : Nat := 34
def W2 : Nat := 60
def W3 : Nat := 63
/-- Matched bits by depth: trees of layers 0 to 3, few-time top with 64 owners (16 and 32 owners use the first levels; `bt4 = 3` at the tips). -/
def mb : List (List Nat) := [[6, 8, 8, 7, 6, 5, 4], [6, 8, 8, 7, 6, 4, 4, 4], [5, 9, 8, 7, 6, 5, 5], [19, 8, 7, 6, 4, 4, 4], [6, 9, 9, 4, 4]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7552, 1464, 683, 348, 189, 110, 69], [7785, 1488, 693, 354, 194, 86, 67, 63], [6482, 1932, 785, 377, 201, 118, 99], [7026, 1488, 540, 272, 134, 114, 110], [6348, 1898, 1079, 158, 76]]
/-- Nonce ranges. -/
def R : Nat → Nat | 0 => 10 | 1 => 10 | 2 => 11 | 3 => 12 | _ => 117
/-- **Search cost** (proved in `Unsent60Tab1/2` & `Unsent60Cost`): a first search has `E[z^calls] ≤ z^(nodes + X i)`. -/
def X : Nat → Nat | 0 => 27493 | 1 => 30504 | 2 => 30230 | 3 => 12478 | 4 => 13676 | 5 => 15168 | _ => 16743
/-- The same for the top tree at the keygen rate. -/
def XK : Nat := 12511
/-- Hard caps of the lists of trees 0 to 2, and of the few-time tops (`hard_values`). -/
def HB : Nat → Nat | 0 => 110384 | 1 => 141236 | 2 => 122136 | _ => 75248
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the staggered 3-chain rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3375594372784055822939621682083396 | 2 => 3846432559293715549930032874142565 | _ => 3375594372784055822939621682083396
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3329878497838854655930207939266466 | 2 => 3818745528306463654112467580160822 | _ => 3329878497838854655930207939266466
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 71219 | 1 => 135431 | 2 => 71982 | _ => 135431
def K_MSG : Nat := 6797
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 7785
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 160
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 194 | 1 => 167 | 2 => 190 | _ => 167
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- `z^n ≤ sn/10^12 * 2^ip`, grid `2^-14`: `rows`. -/
def ws : List (Nat × Nat × Nat × Nat) := [(394503, 1, 11231, 1608243479995), (821099, 3, 8324, 1422133242855), (875327, 3, 12120, 1669881923125), (885094, 3, 12804, 1718910156747), (599011, 2, 9162, 1473456124480), (950334, 4, 986, 1042596313652), (601748, 2, 9354, 1485473482513), (930, 0, 66, 1002796120741), (689636, 2, 15506, 1927072878451), (1553855, 6, 10464, 1556895243282), (1986675, 8, 7993, 1402357329415), (1982579, 8, 7706, 1385432971928), (1119, 0, 79, 1003347792754), (930, 0, 66, 1002796120741), (1119, 0, 79, 1003347792754), (943599, 4, 515, 1022026855090)]
/-- Over 10^10: counter search; then `a0 b0 a2 b2 zF`. -/
def SrN : Nat → Nat | 0 => 11602690611 | 1 => 11932495896 | 2 => 11644420291 | _ => 11932495896
def ab : List Nat := [11269640930599, 427939, 1060767902672487, 7779471890986, 119868642753]
/-- Potential after `j` rejected positions, over 10^6. -/
def U : List Nat := [20285037264, 20372580706, 20460882990, 20549954028, 20639803904, 20730442880, 20821881397, 20914130084, 21007199758, 21101101428, 21195846304, 21291445795, 21387911519, 21485255304, 21583489196, 21682625461, 21782676593, 21883655315, 21985574590, 22088447623, 22192287865, 22297109024, 22402925062, 22509748572, 22617185979, 22627542909, 1000000]
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11779288427085613129952365, 85744844971272583548217794963629914601859190), (11779514717610127693201547, 85728796484457853971430035053517745557060731), (11946088842590482519274141, 74694159082460324008533967906807430700376013), (14135146112502735755942839, 12214895675368288588757502201831101958258721), (14135417661132153231841856, 12212152276535811030159769649034603522384412), (14335306611108579023128969, 10351042922864891422765080849709402962419106), (16962175335003282907131406, 1178441025337489981836167056221172419012439), (16962501193358583878210228, 1178123426772128591613787615167594038719283), (17202367933330294827754763, 966097748840157360488501145092126106085443)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 45
def kap : Nat → Nat | 0 => 6750976729 | 1 => 4050586038 | _ => 2430351623
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 26
def MN : Nat := 127
def SN : Nat := 99990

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
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 31 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 46000 ≤ 2^144 := by decide +kernel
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
/-- The powers of two in `Z1`, `Z3`, and rounds 0 & 1 (`512 * 512 = 2^18`) go to the raw bits. -/
def base : Nat := O1 * O3 * 143
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
/-- `Sheet.digest`, `Params.hmsg_constants`, `DigestProof.rads` -/
theorem digest : Z1 = 2^T1*O1 ∧ Z3 = 2^T3*O3 ∧ RAW = 18+T1+T3+70 ∧ RAW + W1 + W2 + W3 = 256 ∧ K_MSG = Q1 * Q3 / T_MSG ∧
  0 < Q1 ∧ 0 < Q2 ∧ 0 < Q3 ∧ 0 < K_MSG ∧ W1 < 64 ∧ W2 < 64 ∧ W3 < 64 ∧ Q1 * base < 2^W1 ∧ Q2 * 255^6 < 2^W2 ∧ Q3 * 255^6 < 2^W3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
/-- `BudVDigest.acc_nat`, `Security.sheet_acc` -/
theorem acc_nat : 2^RAW * base * 255^12 * (Q2 * K_MSG) = Z * (2^70 * 255^12 * 143) * (Q2 * K_MSG) ∧ 0 < acc ∧ acc ≤ 1 := by decide +kernel

/-! ### Size -/
theorem carried : A * 2^(120 - (mb.getD 3 []).getD 0 0) ≤ T_MSG * (THI * 2^TLO) ∧ ∀ l < 4, A * 2^120 ≤ CT l * (CHI l * 2^CLO l) := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
/-- Raw bits: salt, 133 chain values, path nodes less the matched bits, few-time top with 16 owners (including `bt4 = 3`), carried remainders. -/
def rawBits : Nat := 97 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) +
  (120*4 - (((mb.getD 4 []).take 3).sum + 3)) + TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def small : Nat := H1 * A^132 * A^(8+9+8+7+4) * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
/-- **Size**: 0.50 bit to spare at 2,759 bytes, and one byte less does not fit. -/
theorem wire : 2^rawBits * small * 101 ≤ 2^(8*SZ) * 100 ∧ ¬ 2^rawBits * small ≤ 2^(8*(SZ-1)) := by decide +kernel
/-- A shallow leaf of layer 1 or 3 has no last matched level; the few-time top then has one level more, with 4 matched bits too. So every route sends the same number of bits. -/
theorem routes : (mb.getD 4 []).drop 3 = [4, 4] ∧ (mb.getD 1 []).getLastD 0 = 4 ∧ (mb.getD 3 []).getLastD 0 = 4 ∧ (∀ i < 5, (mb.getD i []).length = (ls.getD i []).length ∧ R i < 2^7) ∧
  ∀ i < 4, (mb.getD i []).length + 2 = ht i := by decide +kernel

/-! ### Calls of verify and keygen -/
def verifyCalls : Nat := 2 + (40 + 37 + 12*34 + 47) + (9+10+9+9) + 4*1 + (V 0+V 1+V 2+V 3)
/-- **Verify calls**: 2,262 of 2,263 (1 to spare). -/
theorem verify : verifyCalls = 2262 ∧ verifyCalls * 5024 ≤ 4121 * SZ := by decide +kernel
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
/-- `Sheet.fuel`, `BudFTab.fuel_num` **with 340 in place of 400**. `fuel_aux` needs only `e^-340 ≤ 2^-483`: `fuel_exp`. -/
theorem fuel_exp : 2^483 * 10^340 ≤ 27^340 := by decide +kernel
theorem fuel : (340:ℚ) ≤ 2^26 * (13/16) * acc ∧ 340 * 2^256 ≤ 2^26 * (Zw * (2^70 * 255^12 * 143 * (Q2 * K_MSG))) := by decide +kernel

/-! ### Shapes, hard caps and failure of the searches (`SkelSearch.shape`, `SignerCaps`) -/
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one)
open ShrincsGolfCandidate.Match.Caps
def shape (t nd : Nat) : Nat → Nat → Nat → Shp
  | 0, _, _ => .tip (R t)
  | m + 1, d, i => if m = 0 ∧ nd ≤ 2 * i then .tip (R t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then (if t = 4 then 3 else 0) else (mb.getD t []).getD d 0)
      (if d = 0 then (if t < 3 then mT t else if t = 3 then 1 else mF) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
/-- Layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def tr (i : Nat) : Shp := if i < 4 then shape i (deep i / 2) (ht i - 1) 0 0 else shape 4 (2^i) i 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
/-- `Tr.hard`: both phases. -/
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2
/-- **Hard caps**; all below the keygen budget, as the cost proof needs. -/
theorem hard_values : (List.range 7).map (fun i => hard2 (tr i)) = [110384, 141236, 122136, 100152, 59712, 66640, 75248] ∧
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

theorem s0_0 : jt (1 / 2 ^ 126) 6 7552 871952 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7552 871952 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7552 871951 608282 4088 342 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1464 7552 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1464 7552 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1464 7551 33573 3834 61 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 683 1464 ≤ 1 / 2 ^ 40 :=
  jt_small 8 683 1464 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 683 1463 16680 3429 53 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 348 683 ≤ 1 / 2 ^ 40 :=
  jt_small 7 348 683 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 348 682 18599 3271 54 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 189 348 ≤ 1 / 2 ^ 40 :=
  jt_small 6 189 348 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 189 347 22670 3118 56 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 110 189 ≤ 1 / 2 ^ 40 :=
  jt_small 5 110 189 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 110 188 26389 3074 57 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 4 69 110 ≤ 1 / 2 ^ 40 :=
  jt_small 4 69 110 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 69 109 33106 3061 61 40 (by decide +kernel))
theorem s0_z69 : jt (1 / 2 ^ 126) 0 10 69 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 69 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7785 925608 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7785 925608 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7785 925607 631372 4088 353 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1488 7785 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1488 7785 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1488 7784 36491 3789 62 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 693 1488 ≤ 1 / 2 ^ 46 :=
  jt_small 8 693 1488 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 693 1487 17243 3408 53 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 354 693 ≤ 1 / 2 ^ 46 :=
  jt_small 7 354 693 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 354 692 19532 3238 54 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 194 354 ≤ 1 / 2 ^ 46 :=
  jt_small 6 194 354 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 194 353 23270 3112 56 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 4 86 194 ≤ 1 / 2 ^ 46 :=
  jt_small 4 86 194 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 86 193 41262 3278 65 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 67 86 ≤ 1 / 2 ^ 46 :=
  jt_small 4 67 86 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 67 85 32146 2937 60 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 63 67 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 67 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 66 30227 2816 59 46 (by decide +kernel))
theorem s1_z63 : jt (1 / 2 ^ 126) 0 10 63 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z67 : jt (1 / 2 ^ 126) 0 10 67 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 6482 1288924 ≤ 1 / 2 ^ 51 :=
  jt_small 5 6482 1288924 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 6482 1288923 1231540 4088 646 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 1932 6482 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1932 6482 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1932 6481 22746 3677 56 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 785 1932 ≤ 1 / 2 ^ 51 :=
  jt_small 8 785 1932 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 785 1931 18473 3568 54 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 377 785 ≤ 1 / 2 ^ 51 :=
  jt_small 7 377 785 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 377 784 21387 3248 55 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 201 377 ≤ 1 / 2 ^ 51 :=
  jt_small 6 201 377 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 376 24109 3129 56 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 118 201 ≤ 1 / 2 ^ 51 :=
  jt_small 5 118 201 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 118 200 28308 3076 58 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 5 99 118 ≤ 1 / 2 ^ 51 :=
  jt_small 5 99 118 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 99 117 23750 2821 56 51 (by decide +kernel))
theorem s2_z99 : jt (1 / 2 ^ 126) 0 11 99 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7026 1 ≤ 1 / 2 ^ 134 :=
  jt_big 19 7026 1 134 (by norm_num) (by norm_num) (ckRoot_sound 19 7026 18201187472012280732 134 (by decide +kernel))
    (ckRoot_sound 19 7024 18201256904231008453 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1488 7026 ≤ 1 / 2 ^ 142 :=
  jt_big 8 1488 7026 142 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1488 7025 45253 3623 23 142 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1486 7025 45253 3623 23 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 540 1488 ≤ 1 / 2 ^ 135 :=
  jt_big 7 540 1488 135 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 540 1487 35293 3323 18 135 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 538 1487 35293 3323 18 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 272 540 ≤ 1 / 2 ^ 138 :=
  jt_big 6 272 540 138 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 272 539 38282 3128 19 138 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 270 539 38282 3128 19 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 134 272 ≤ 1 / 2 ^ 141 :=
  jt_big 4 134 272 141 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 271 78585 3379 39 141 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 271 78585 3379 39 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 114 134 ≤ 1 / 2 ^ 138 :=
  jt_big 4 114 134 138 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 114 133 65069 3169 32 138 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 112 133 65069 3169 32 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 110 114 ≤ 1 / 2 ^ 136 :=
  jt_big 4 110 114 136 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 110 113 62415 3115 31 136 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 108 113 62415 3115 31 100 (by decide +kernel))
theorem s3_z110 : jt (1 / 2 ^ 126) 0 12 110 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z114 : jt (1 / 2 ^ 126) 0 12 114 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 114 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6348 614387 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6348 614387 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6348 614386 505643 4086 291 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1898 6348 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1898 6348 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1898 6347 22050 3691 55 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1079 1898 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1079 1898 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1079 1897 11717 3491 50 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 158 1079 ≤ 1 / 2 ^ 36 :=
  jt_small 4 158 1079 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 158 1078 75807 3758 82 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 76 158 ≤ 1 / 2 ^ 36 :=
  jt_small 4 76 158 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 76 157 36464 3219 62 36 (by decide +kernel))
theorem s4_t76 : jt (1 / 2 ^ 126) 3 117 76 ≤ 1 / 2 ^ 80 :=
  jt_small 3 117 76 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 75 124820 3458 61 80 (by decide +kernel))
theorem s4_t158 : jt (1 / 2 ^ 126) 3 117 158 ≤ 1 / 2 ^ 80 :=
  jt_small 3 117 158 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 157 129048 3550 64 80 (by decide +kernel))
theorem s4_t1079 : jt (1 / 2 ^ 126) 3 117 1079 ≤ 1 / 2 ^ 42 :=
  jt_small 3 117 1079 42 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 1078 145278 3794 71 42 (by decide +kernel))

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7552, 871952, 1461501637330902918203684832716283019655932542976), (8, 1464, 7552, 1461501637330902918203684832716283019655932542976), (8, 683, 1464, 1461501637330902918203684832716283019655932542976), (7, 348, 683, 1461501637330902918203684832716283019655932542976), (6, 189, 348, 1461501637330902918203684832716283019655932542976), (5, 110, 189, 1461501637330902918203684832716283019655932542976), (4, 69, 110, 1461501637330902918203684832716283019655932542976), (0, 10, 69, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z69.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7785, 925608, 22835963083295358096932575511191922182123945984), (8, 1488, 7785, 22835963083295358096932575511191922182123945984), (8, 693, 1488, 22835963083295358096932575511191922182123945984), (7, 354, 693, 22835963083295358096932575511191922182123945984), (6, 194, 354, 22835963083295358096932575511191922182123945984), (4, 86, 194, 22835963083295358096932575511191922182123945984), (4, 67, 86, 22835963083295358096932575511191922182123945984), (4, 63, 67, 22835963083295358096932575511191922182123945984), (0, 10, 63, 1), (0, 10, 67, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z63.trans (by norm_num), s1_z67.trans (by norm_num)⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 6482, 1288924, 713623846352979940529142984724747568191373312), (9, 1932, 6482, 713623846352979940529142984724747568191373312), (8, 785, 1932, 713623846352979940529142984724747568191373312), (7, 377, 785, 713623846352979940529142984724747568191373312), (6, 201, 377, 713623846352979940529142984724747568191373312), (5, 118, 201, 713623846352979940529142984724747568191373312), (5, 99, 118, 713623846352979940529142984724747568191373312), (0, 11, 99, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z99.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 130 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7026, 1, 73786976294838206464), (8, 1488, 7026, 288230376151711744), (7, 540, 1488, 36893488147419103232), (6, 272, 540, 4611686018427387904), (4, 134, 272, 576460752303423488), (4, 114, 134, 4611686018427387904), (4, 110, 114, 18446744073709551616), (0, 12, 110, 1), (0, 12, 114, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z110.trans (by norm_num), s3_z114.trans (by norm_num)⟩) _ 1135051221285440847975 (by decide +kernel)).trans ?_
  norm_num
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 166611186655722932675220070929656264240776309899264 (by decide +kernel)).trans ?_
  norm_num
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
  norm_num
/-- **Failure of the searches that stop the signer**: only the top tree (`TreesOk`), with the `2^-146` of `BudFTab.table_le`. -/
theorem fail_sum : errF (1/2^126) (tr 3) ≤ 1/2^130 ∧ (1/2^130 + 1/2^146 : ℝ) ≤ 1/2^128 := ⟨err3, by norm_num⟩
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
/-- **Signing moment**: 1,493 calls to spare. -/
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
/-- Own cycles of a search (`msCyc 4 = 55M` for `R 4 = 117` with `bt4 = 3`). -/
def msCyc : Nat → Nat | 0 => 86000000 | 1 => 110000000 | 2 => 79000000 | 3 => 85000000 | _ => 55000000
theorem cycles : msSum 0 256 + 4000000 ≤ msCyc 0 ∧ msSum 1 496 + 4000000 ≤ msCyc 1 ∧ msSum 2 256 + 4000000 ≤ msCyc 2 ∧ msSum 3 206 + 3000000 ≤ msCyc 3 ∧
  ∀ i < 3, msSum (4+i) (2^(4+i)) + 4000000 ≤ msCyc 4 := by decide +kernel
/-- Hash blocks and own cycles as in `IfaceSign`, with the 214,173 cycles for 4 leaves of 2,766. -/
def trBl (i : Nat) : Nat := N i/4 * (4*(L i*(w i - 1) + 1) + 5) + hard2 (tr i)
def trCyc (i : Nat) : Nat := N i/4 * 214173 + 1000
/-- **Allowed** own cycles per offered pair; the program needs about 65 (`mprog`). -/
def PC : Nat := 80
def hsBl : Nat := (mT 0 + mT 1 + mT 2) + 3 + (trBl 0 + trBl 1 + trBl 2) + (sibC 0 + sibC 1 + sibC 2) + 5 + 925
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
def bktB (t m : Nat) : Nat := ((List.range m).map fun d => (if d = 0 then 1 else 2) * 2^(d+1) * 8 * 2^(if d + 1 = m ∧ t = 4 then 3 else (mb.getD t []).getD d 0)).sum
/-- **Memory**: all searches fit; lists fit the work arrays (8,704 at depth 1, 4,096 for a doubled list at depth 2 and below). -/
theorem memory : (∀ t < 5, 0x190000 + entB t ([8, 9, 8, 8, 6].getD t 0) ≤ TAB0 ∧ TAB0 + bktB t ([8, 9, 8, 8, 6].getD t 0) ≤ TAB1) ∧ TAB1 ≤ 16690000 ∧
  ∀ t < 5, (ls.getD t []).getD 0 0 ≤ 8704 ∧ ∀ d < 8, 2 * (ls.getD t []).getD (d+1) 0 ≤ 4096 := by decide +kernel
/-! ### Tables of the weighted code (`CodeW.tableFacts`) -/
def Mt : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mt
def Mf : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Mf
def Hc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Hc
def Lc : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Lc
def Pu : List (List Nat) := ShrincsGolfCandidate.CodeW.Sheet.Pu
/-- Firewall gap `CodeW.Fire.tabN` (`CodeWFireTab.lean`), over 2^300. -/
def Gt : List (List Nat) := ShrincsGolfCandidate.CodeW.Fire.tabN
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
def rateA : ℚ := Btot + 2/2^140 + (2^44*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + (1 + 2^31)/2^197 + (2^101*m2C + 1/2^367)/2^96
/-- The whole bill per query, in units of 2^-127. -/
def bill (r : ℚ) : ℚ := ((1 + 1/2^80) * ((1 + 5*(1/2^24))*r + 4*(1/2^160)/qMin) + 1/2^145/qMin) * 2^127
/-- `Closing.numbers`. **Security sum.** -/
theorem security : 0 ≤ Bs + fire ∧ 0 ≤ half ∧ 0 ≤ m2C ∧ 0 ≤ hb ∧ 9/2*c ≤ 5*Btot ∧ bill rateA ≤ SN/100000 ∧ bill rateB ≤ SN/100000 ∧ (SN/100000 : ℚ) < 1 := by decide +kernel

/-! ### The modulus of the chain starts is prime (`NumPrime`) -/
open ShrincsGolfCandidate.S2795.Red (prime_of_lucasOk)
private theorem prime_0 : Nat.Prime 59352217 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 3, 7, 11, 32117])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 16640051 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 5, 7, 47543])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 195961201 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 5, 73, 2237])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 138780568291 :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 5, 7, 13, 37, 149, 9221])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 2715217708538337405365952247 :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 16640051, 195961201, 138780568291])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_1, prime_2, prime_3, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 5, 113, 59352217, 2715217708538337405365952247])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_0, prime_4, by simp⟩) (by decide +kernel)
end Next60
