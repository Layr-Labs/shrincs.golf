import ShrincsGolf
import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.S2795.FireNum
import ShrincsGolfCandidate.S2795.CrossCount
import ShrincsGolfCandidate.S2795.HalfBound
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.PairEval
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSheetP
import ShrincsGolfCandidate.Match.CodeWSheetSplit
/-! # Number sheet of S = 2,757 (`Next60Num.lean`)

S = 2,757 B: 3-way disjoint `CodeWSplitAll` (T_MSG = 103,600), uniform H0-LN (leaf nonces on all 4 HT layers), and top-down signing (T2 -> T1 -> T0 -> FTS). -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace Next60
open ShrincsGolf
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Sheet (coef prf slot ZR expsum cdv sm s3 fr at2 own fire)
def LD : Nat := 2^40 + 2^32 + 3 * 2^19

/-! ### Parameters -/
def SZ : Nat := 2757
def A : Nat := 135
def H1 : Nat := 143
def PSUB : Nat := 7
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 444 | 1 => 399 | 2 => 444 | _ => 399
def B : Nat → Nat | 0 => 30 | 1 => 26 | 2 => 28 | _ => 34
def CT : Nat → Nat | 0 => 45635 | 1 => 54132 | 2 => 45635 | _ => 54132
def CR : Nat → Nat | 0 => 955769 | 1 => 989073 | 2 => 892051 | _ => 1293403
def mT (l : Nat) : Nat := CR (l+1) + 100
def mF : Nat := CR 0 + 100
def ER : Nat → Nat | 0 => 36 | 1 => 38 | _ => 44
def ER4 : Nat := 42
def T_MSG : Nat := 104540
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
def mb : List (List Nat) := [[6, 9, 8, 7, 6, 5, 4, 3], [6, 9, 8, 7, 6, 5, 4, 3, 2], [5, 9, 8, 7, 6, 5, 4, 3], [19, 8, 7, 6, 4, 3, 4, 0], [6, 9, 9, 3, 3]]
def ls : List (List Nat) := [[8181, 2164, 819, 378, 198, 113, 71, 49], [7806, 2116, 810, 378, 199, 115, 72, 49, 36], [6644, 1968, 789, 378, 202, 118, 75, 49], [7183, 1492, 543, 274, 134, 98, 109, 15], [8076, 2151, 1155, 122, 60]]
def R : Nat → Nat | 0 => 7 | 1 => 6 | 2 => 7 | 3 => 5 | _ => 122
def Rs : Nat → Nat | 1 => 7 | 3 => 12 | i => R i
def X : Nat → Nat | 0 => 34254 | 1 => 37418 | 2 => 31960 | 3 => 12979 | 4 => 13622 | 5 => 14405 | _ => 15263
def XK : Nat := 13012
def HB : Nat → Nat | 0 => 149220 | 1 => 184728 | 2 => 142944 | _ => 83544
def fs : Nat → Nat | 0 => 52480 | 1 => 20 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 52480 | 1 => 58 | 2 => 13 | _ => 6
/-! ### Witnesses -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3314937321959258818499682779276580 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3269656894528854493300944412468903 | 2 => 3904133796984096631450854097079323 | _ => 3269656894528854493300944412468903
def q : Nat → Nat | 0 => 71219 | 1 => 136596 | 2 => 71219 | _ => 136596
def K_MSG : Nat := 4138
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
def LMAX : Nat := 8181
def TLO : Nat := 84
def THI : Nat := 170
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 194 | 1 => 164 | 2 => 194 | _ => 164
def wt : Nat → Nat | 0 => 2633 | 1 => 42121 | 2 => 10531 | _ => 165
def ws : List (Nat × Nat × Nat × Nat) := [(395004, 1, 11266, 1610626605639), (821045, 3, 8320, 1421892602170), (874564, 3, 12067, 1666141847789), (883614, 3, 12700, 1711363806265), (605772, 2, 9636, 1503301898565), (957248, 4, 1470, 1064164867220), (603478, 2, 9475, 1493097218731), (930, 0, 66, 1002796120741), (1039414, 4, 7222, 1357352938288), (1709912, 7, 5004, 1235778279881), (1996710, 8, 8695, 1444630648843), (2007966, 8, 9483, 1493602644163), (1119, 0, 79, 1003347792754), (930, 0, 66, 1002796120741), (1119, 0, 79, 1003347792754), (1907765, 8, 2469, 1110104738003)]
def SrN : Nat → Nat | 0 => 11575610707 | 1 => 11940694146 | 2 => 11575610707 | _ => 11940694146
def ab : List Nat := [11715013518138, 6082572, 63360348692665754, 63406010992856383, 119760596536]
def U : List Nat := [20341598393, 21846551501, 23633744589, 25866728759, 28977933852, 34058278090, 43453776292, 61301661353, 93433729016, 146049221401, 223078760152, 323086431910, 437286724584, 550130267786, 642804248623, 698494359410, 707290765157, 668776315809, 591466885782, 489673830294, 379277685617, 273996810701, 183162483357, 111210156846, 58472181668, 22598530169, 1000000]
def ex : List (Nat × Nat) := [(11802255586962532570171397, 84131241460678876840477431569911345178986853), (11802393001811011391032018, 84121679066865959326693820190222179127538140), (11969287388877957327912830, 73274488768635507951601968171163480830416285), (14162706704355039084205677, 11939575764526495182681307869973105307945956), (14162871602173213669238421, 11937947314133139020579083211369270020423658), (14363144866653548793495396, 10115410113253508329275084975118286607927325), (16995248045226046901046812, 1146639276089451708710119399271630715090533), (16995445922607856403086105, 1146451609148996332341482700994345950822387), (17235773839984258552194475, 939767308094805745216377205011142868599728)]
def DN : Nat := 41
def kap : Nat → Nat | 0 => 7981704851 | 1 => 4789022911 | _ => 2873413747
def XN : Nat := 29
def MN : Nat := 124
def SN : Nat := 99995

/-! ### Trees and codes -/
theorem tree_full : ∀ l < 4, deep l % 2 = 0 ∧ deep l / 2 + (N l - deep l) = 2 ^ (ht l - 1) ∧ N l % 4 = 0 := by decide +kernel
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l := by decide +kernel
def fM (l : Nat) : Nat := (L l - 3 + 1) / 2
def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))
def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum
def coef2 (m w n v : Nat) : Nat :=
  (((List.range (3 * m)).map fun a => badCnt m a * 2^(160*a)).sum * ((2^(160*w) - 1) / (2^160 - 1)) ^ n) / 2^(160*v) % 2^160
theorem rule_counts : ∀ l < 4, fM l < w l - 1 ∧ ((List.range 3).map fun j => (L l - 3).choose j * coef2 (fM l) (w l - 1) (L l - 3 - j) (V l - j*(w l - 1))).sum + NS l =
  ((List.range 3).map fun j => (L l).choose j * coef (w l - 1) (L l - j) (V l - j*(w l - 1))).sum := by decide +kernel
def KH : Nat := 2^24 / A
theorem carries : ∀ l < 4, 0 < CT l * NX l ∧ CT l * NX l ≤ A * 2^120 ∧ A * 2^120 < (CT l + 1) * NX l ∧ KH * CT l * NX l < 2^144 - 1 := by decide +kernel
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 ∧ CR l < 2^24 := by decide +kernel
theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
theorem room : ∀ l < 3, B (l+1) + 10 ≤ ER l ∧ 2^144 ≤ KH * NS (l+1) * 57000 ∧ (56999^100 : Nat) * 600 ≤ 599 * 57000^100 := by decide +kernel
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ ER4 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 45000 ≤ 2^144 := by decide +kernel
theorem skips : ∀ l < 4, (NX l - NS l) * 10^7 ≤ q l * NX l ∧ NS l ≤ NX l := by decide +kernel

/-! ### Digest -/
def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def npos : Nat → Nat
  | 0 => 2^18 * (deep 1 * deep 3)
  | 1 => 2^18 * (deep 1 * (N 3 - deep 3) + (N 1 - deep 1) * deep 3)
  | _ => 2^18 * ((N 1 - deep 1) * (N 3 - deep 3))
def base : Nat := O1 * O3 * 255*255*255
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256
theorem digest : Z1 = 2^T1*O1 ∧ Z3 = 2^T3*O3 ∧ RAW = 18+T1+T3+52 ∧ RAW + W1 + W2 + W3 = 256 ∧ K_MSG = Q1 * Q3 / T_MSG ∧
  0 < Q1 ∧ 0 < Q2 ∧ 0 < Q3 ∧ 0 < K_MSG ∧ W1 < 64 ∧ W2 < 64 ∧ W3 < 64 ∧ Q1 * base < 2^W1 ∧ Q2 * 255^6 < 2^W2 ∧ Q3 * 255^6 < 2^W3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
theorem acc_nat : 2^RAW * base * 255^12 * (Q2 * K_MSG) = Z * (2^52 * 255^15) * (Q2 * K_MSG) ∧ 0 < acc ∧ acc ≤ 1 := by decide +kernel

/-! ### Size -/
theorem carried : A * 2^(120 - (mb.getD 3 []).getD 0 0) ≤ T_MSG * (THI * 2^TLO) ∧ ∀ l < 4, A * 2^120 ≤ CT l * (CHI l * 2^CLO l) := by decide +kernel
def out (i : Nat) : Nat := (mb.getD i []).sum
def rawBits : Nat := 96 + 121*133 + (120*8 - out 0) + (120*9 - out 1) + (120*8 - out 2) + (120*7 - (out 3 - (mb.getD 3 []).getD 0 0)) +
  (120*4 - ((mb.getD 4 []).take 3).sum - 3) + TLO + (CLO 0 + CLO 1 + CLO 2 + CLO 3)
def small : Nat := H1 * A^132 * A^(8+9+8+7+4) * (R 0 * R 1 * R 2 * R 3 * R 4) * (THI * CHI 0 * CHI 1 * CHI 2 * CHI 3)
theorem wire : 2^rawBits * small * 101 ≤ 2^(8*SZ) * 100 ∧ ¬ 2^rawBits * small ≤ 2^(8*(SZ-1)) := by decide +kernel
theorem routes : (mb.getD 4 []).drop 3 = [3, 3] ∧ (mb.getD 1 []).getLastD 0 = 2 ∧ (mb.getD 3 []).getLastD 0 = 0 ∧
  (∀ i < 5, (mb.getD i []).length = (ls.getD i []).length ∧ R i < 2^7 ∧ Rs i < 2^7) ∧
  ∀ i < 4, (mb.getD i []).length + 1 = ht i := by decide +kernel

/-! ### Calls of verify and keygen -/
def verifyCalls : Nat := 2 + (40 + 37 + 12*34 + 47) + (9+10+9+9) + 4*1 + (V 0+V 1+V 2+V 3)
theorem verify : verifyCalls = 2261 ∧ verifyCalls * 5024 ≤ 4121 * SZ ∧ ¬ (verifyCalls + 1) * 5024 ≤ 4121 * SZ := by decide +kernel
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 1) + prf (N l) + (N l - 2)
def keygen : Nat := tree 3 + 1
theorem keygen_ok : keygen + XK + 225 = BUDGET_KEYGEN := by decide +kernel

/-! ### Charges per hash call -/
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
def PF : Nat := A * 2^121 - PSUB
theorem guard : (1:ℚ)/(H1*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ ¬ (1:ℚ)/((H1 - 1 : Nat)*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ A < H1 ∧ H1 < 256 := by decide +kernel
theorem charges : (2:ℚ)*(1/(A*2^121) + 1/2^185) ≤ c ∧ (1:ℚ)/PF + 1/(A*2^121) + 1/2^185 ≤ c ∧
  (1:ℚ)/(A*2^120) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧ (KH:ℚ)/2^144 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧
  (1:ℚ)/(A*2^121) + 1/2^185 + (1/(A*2^120) + 1/2^184) ≤ c + c/2 ∧ 0 ≤ c ∧ c * 2^127 ≤ 1 := by decide +kernel
theorem matched_charge : (∀ i < 5, ∀ d < 9, (ls.getD i []).getD d 0 ≤ LMAX) ∧
  (1:ℚ)/(A*2^120) * (1 + LMAX^2/(A*2^120)) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c := by decide +kernel
def groups : Nat := 2^28 * (N 0 / 4) + 2^18 * (N 1 / 4) + 2^9 * (N 2 / 4) + N 3 / 4
theorem bias : PF < A * 2^121 ∧ 88 < PF ∧ PF^9 * 2^126 ≤ 2^(256*5) ∧ groups * 2^89 * 2 ≤ 2^126 := by decide +kernel

/-! ### Failed leaves (`TailNum`, `Tail`) -/
def nLeaf : Nat → Nat | 0 => N 3 * N 2 * N 1 * N 0 | 1 => N 3 * N 2 * N 1 | 2 => N 3 * N 2 | _ => N 3
def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
theorem tail0 : 3*nLeaf 0*10000 ≤ 9978*fs 0*2^B 0 ∧ 9978^320*2 ≤ 10000^320 ∧ 164 ≤ fs 0/320 ∧ fw 0 = fs 0 := by decide +kernel
theorem tail1 : nLeaf 1^fs 1*2^28 ≤ Nat.factorial (fs 1) * 2^(B 1*fs 1) ∧ nLeaf 1^fw 1*2^164 ≤ Nat.factorial (fw 1) * 2^(B 1*fw 1) := by decide +kernel
theorem tail2 : nLeaf 2^fs 2*2^33 ≤ Nat.factorial (fs 2) * 2^(B 2*fs 2) ∧ nLeaf 2^fw 2*2^164 ≤ Nat.factorial (fw 2) * 2^(B 2*fw 2) := by decide +kernel
theorem tail3 : fs 3 = 1 ∧ fw 3 = 6 ∧ (N 3 : ℚ) * pL 3 ≤ 27/32/2^25 ∧ (Nat.choose (N 3) 6 : ℚ) * pL 3^6 ≤ 1/2^161 := by decide +kernel
theorem skip_small : ∀ l < 3, (fw l : ℚ) * (2^B l * (q l / 10^7)^14) ≤ 1/2 ∧ fs l ≤ fw l := by decide +kernel
def bw : Nat → Nat | 0 => 36 | 1 => 512*36 | 2 => 512*Z1*6 | _ => 2^18*Z1*6
def Zm : Nat := Z - (bw 0*(fs 0-1) + bw 1*(fs 1-1) + bw 2*(fs 2-1) + bw 3*(fs 3-1))
def Zw : Nat := Z - (bw 0*(fw 0-1) + bw 1*(fw 1-1) + bw 2*(fw 2-1) + bw 3*(fw 3-1))
theorem tails : 2/2^164 + 2/2^28 + 2/2^33 + 27/32/2^25 ≤ (1/2^24 : ℚ) ∧ 3*(2/2^164) + 1/2^161 ≤ (1/2^160 : ℚ) ∧ 36 < Zw ∧ Zw ≤ Zm ∧ Zm ≤ Z ∧
  Zm + (bw 0*(fs 0-1) + bw 1*(fs 1-1) + bw 2*(fs 2-1) + bw 3*(fs 3-1)) ≤ Z ∧ Zw + (bw 0*(fw 0-1) + bw 1*(fw 1-1) + bw 2*(fw 2-1) + bw 3*(fw 3-1)) ≤ Z := by decide +kernel
theorem fresh : ∀ l < 4, (NS l^14 + (NX l - NS l)^14 * 2^B l) * Z ≤ wt l * (2^B l * NS l^14) ∧ (Z : ℚ) * pL l ≤ wt l := by decide +kernel
def Nc : Nat → Nat → Nat | 0, _ => 1 | n+1, j => (25*36 + wt 0 + wt 2 + wt 3 + 512*36*j) * Nc n j + wt 1 * Nc n (j+1)
theorem goodpos : (2/32*(6*N 3/Z3) + 2/32*(6*N 3/Z3)*(6*N 1/Z1) : ℚ) ≤ 3/16 ∧ 299 ≤ (33-7)*(N 3/32) := by decide +kernel
theorem rejcap : Nc 26 0 * 2^483 ≤ (Z - 3*Z/16)^26 ∧ Z - 3*Z/16 ≤ Zw := by decide +kernel
theorem fuel_exp : 2^483 * 10^340 ≤ 27^340 := by decide +kernel
theorem fuel : (340:ℚ) ≤ 2^26 * (13/16) * acc ∧ 340 * 2^256 ≤ 2^26 * (Zw * (2^52 * 255^15 * (Q2 * K_MSG))) := by decide +kernel

/-! ### Shapes, hard caps and failure of the searches (H0-LN on all 4 HT layers) -/
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one)
open ShrincsGolfCandidate.Match.Caps
def shape (t nd : Nat) : Nat → Nat → Nat → Shp
  | 0, _, _ => .tip (R t)
  | m + 1, d, i => if m = 0 ∧ nd ≤ 2 * i then .tip (Rs t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then (if t = 4 then 3 else 0) else (mb.getD t []).getD d 0) (if d = 0 then (if t < 3 then mT t else if t = 3 then 1 else mF) else (ls.getD t []).getD (d - 1) 1)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))
def tr (i : Nat) : Shp := if i < 4 then shape i (deep i) (ht i) 0 0 else shape 4 (2^i) i 0 0
def hardAt : Shp → Nat | .tip r => r | .join _ n l r => 2 * n + hardAt l + hardAt r
def hard2 : Shp → Nat | .tip _ => 0 | .join _ _ l r => hardAt l + hardAt r
def sqs : Shp → Nat | .tip _ => 0 | .join _ _ l r => sqs l + sqs r + (2 * l.cap)^2
theorem hard_values : (List.range 7).map (fun i => hard2 (tr i)) = [149220, 184728, 142944, 114588, 69944, 75800, 83544] ∧
  (∀ i < 7, hard2 (tr i) ≤ BUDGET_KEYGEN ∧ sqs (tr i) ≤ 2^40) ∧ (∀ i < 3, hard2 (tr i) ≤ HB i) ∧ ∀ i < 3, hard2 (tr (4+i)) ≤ HB 3 := by decide +kernel
theorem times : (∀ l < 3, mT l + hard2 (tr l) ≤ 2^21) ∧ ∀ i < 3, mF + hard2 (tr (4+i)) ≤ 2^21 := by decide +kernel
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
  unfold jt; linarith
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
  unfold jt; linarith

theorem pt_2_36_49 : pT (Fin (2 ^ 2)) 36 36 49 ≤ 1 / (2 ^ 48 : ℝ) :=
  ShrincsGolfCandidate.Match.Pair.checkOne_sound (N := 37) (K := 49) (B := 0x1000000000000000000000000000000000001) (s := 14133) (Y := 2 ^ 14133) (u := 0xa7c27cab8212d40dbb227a0fc8a42778b7d8b59c3d12d299e726f49a195a5b7e4da0b267e8238e5e9db3d6c77987d0a5f84505bd3e6a0e3df8dabea18f14a718c641ad94c5e731560a9cbd529d19bcb7fa90862858c94701b32ba71b4a8d2b33bcec0f2e4089b9784d1726cba6c75e4a01cece483303be4395607bbd78056dd1925406e088df8462384bc6a7e7051e6602782fae82b7053f8fc99f72eaf74e0a8fa65b39da8491b430ea5f9a3ad0dc4183cd4b565900f274261e8b09db541a0d1ee5d68f4d7cad1da9b23cbd3c3bfdc5afb03be39be391272b5f37d28edc967bcdc5908e654b941a2b5e98b0ef69b0b892fd4a807ceb05fa3a8c3ff1ecabecc4301273caed996e70498ea1b3c7dd725818c0f37cecea6b33be0d758d9a42393213392ce535338f90fcef3bf1c4a91361d36f26a26182023be40700146ad68bff31feb24939c7aaf45c90d63ad5c5b05c292a817c0ee7d6bc280f44b388e84861948f15fcf9c31072258c0682f360f817068aadd644b942fe805b8072a1f68c50fa30726bfe617dba3b14d20aa6cf1cf49a3e42af6e42e15204a664d55c1adce26c20f5d9d7a37d965d3210e9186a279c08deede1769dabd1281fe518b4a9b09188a7690345787bf09e10abaef07c0d31868b6b5e596b266d4fa6c34797cc235b4d5e57098b7ebe7e4a55570b4040c5dcaa209d2bd24d294750546102d2a5aa144c9026d763aaee21761bdb2d10fe1ee06f49fb70439653dd2a841df5d3fc40ee1a99c8a33f55f17605e19e33f0abecbfc4ab46cd75a50b5178d5f9a40311020b5bac43b85b0ffa56fb9fd756cf20910fa12d3fc6901e34475777680b235abaaf8aed15a17389053eb77e934eb9d6fa1b7193cc47f1f6fd32571ff43fbd94cdb55220dd30cb6cc972e355771ae57667e1012073cb4c828649933b759c2779ca0cd7659dcef00a748533066ac9c34622958457d8f352e9c6b90742b8ae8468d794c1e4ad7df34eb38aed1ca77abe613839166d29f1d81b544bb41e353d03cebd8f725222e9cf45c68481e79ae1ad3dbbd2883ec6dff119966ca3e1a5367cac114b06a129ef67173169db255ff8173778736e0f88aace6b80b8924efb8434ebd1058f598fdc5d4a5e00a38279681bbaff28d003399a84a0b3140474efafbd004bff3d202edf096a634bf60e875ef073b7f6679cc008ff1ac6b50def0e058b4c00744eef9eb54a17da911590ca62563fb5988eaf) (by decide +kernel)
theorem pt_3_49_75 : pT (Fin (2 ^ 3)) 49 49 75 ≤ 1 / (2 ^ 55 : ℝ) :=
  ShrincsGolfCandidate.Match.Pair.checkOne_sound (N := 50) (K := 75) (B := 0x40000000000000000000000000000000000000000000000000000000000000000000000003) (s := 44123) (Y := 2 ^ 44123) (u := 0xe9e0f236ce60087d0a73a2578ff75691ee14742386123ea74ffc8917306530b19f935b2433b0b5ce2fe46176ff302a033569cc22eb55f79aff0de5e5a9ce76c3386596d02ae893ffd033bbb1a99fddd370d86250e60d22562cd5fc6816d4c33b2f88b64782720b8fde2b1a0d6971b0a334a03308ecfa2453e52a942bb0d0beac09ecc1ee4dc1fdcaef62df56ca926074c7569119ffb1ff0d3a8a7c51aee5ca6650461c2640659e2fe98591ab89cd1397343a855ed56a225bf77d01eaabdb7c1e87671733662816b7f93aeb91862e833ab5d5567c491dae834f6e2e9183e9b20dcf964b11359d5b60f4427828460165e7c5cbbaa449a7f8a78aa70e28971e56c2d9f66c883cb7dce87f841b13d9ef2e7e875d6ff90534cff44da0b7d4143796aa0feb80f80335d62f2f3d38420f203ab03b8afc3b5847e71da664bb1502b00f795766f4a1fd9711375ed0770c02b4d6df2b24237d23f775b8ca52fbdda55772c34421bf4e024abe5bdd4540b089c0e7c2c6ed2a3a29e0106c555df88f1a66c7a91b6aa72f41953ef8f94c98823a069782daa7df512085a003049528fc617c2c332f29d9ba24eab8723c81be10affb01a6f832602a3d98ee816a09ab9d4ac461e2c56b4e6de068c296c7fba2690f3575fc5f67811612bde0bff27594eae7c788725a6160cb0e538968ca44ca509847e256f93f6ea8a9e923e06f4bac2a59e5e03734e0789ffee6a1c073e19842471ef64a7bb314987e7af03be97ed8d48c5950ed5bd7a70509b979544cadaaea9019e107b2df72ad8f5f04642eb29385a08278edd91b5f5f9b5bae1a0c6bdfd6139fd330fe7e03bc6945820fac7b05c17fd0b88831797ebc12b372136bcdd2f277ba66f0ccedb38fc64db1d0e431497a327e14ae7fea18890ac0cb0f62a09bb187dac841a042f036a398ced6ca8842a43519e79562d6bb8258c474f8e0983fd55b54b9060ec9b1d4f1fadc124b8c60704bdad1f0ae996883b927c39742e882a9431cc876f5886331ddffc462a04082e3c541737e813e0158dc79eb21218624197c91cf7c7a8c9a5a08f02a8e22e5aa5bbf843fce3ea04018f3e3b3994d30956b0c0fc086d59e37a5ea121fc60311a2725ffa78db78b78996cb610aa60cef71a43dad212495836111dc92ffff6ff77c984cd26199d6f4d97c7bbd2e2278c189706365a2762255ca3cd86121316ad6191ee7fcbda5ae66d3233017ec9f7cd43ef0d9b6377fdc5813dbdc046667ff538148774c1f497245ee24f04c34a490b09437b92c31c553d22615ef100277303980c8765f749ed298b09346226fc51cfb4c9f5592c9a7848689eee27fc3be4372508674c22421341ab81f50da5abfb6fa2bebc1ef3ae89a112e48be9f1e52eda7092a7e41bb8cab240e1539ae0e7341a4087136cd5e653c0b28637729b508acb98a8f097691cd32c4b35fa08f6f577b069828714f60b88f5be0eaed410d35e2aad09614d27d7381306bc9b753b237e205aa842497c590ccd636afb4f65e573340cc88be181b2b92cdf64f796c31baa72368098eb8093e52f523bd69e8f055d440382c19e9a672e3bcdd0b296d4609f6a65b11c0d243f82d56ef244bd5616d91f662560ccda52d0c55da6f7cc531519c65ebd74a6c9d497bd6b65ecd1c413f26cdaad0a3f85bef11e023812b38db6cba3147c06e9cef4ae9300672471c97e0b69fca1a4a54e99cde4db935e4f93f1af4e52ff3b5b4ddb4461a49bb25490089d186fb682f7c7aa993f5ab9e7103c7ed80ee61698e729236437fd65dc9357368c32fe29076ce428f6538b347d98deb062c88c2021cb932838623ae4b89f24ccbec33be159bd036e059dde237e4d20b22f765a191c6b025d4e99e6397a6fee8eeef1e31fd8507c2a6560c7d30054ff36b329c61ea4458010122dd45ca7be48cddac42fda2118595578d51326f2183d6779ad9c46c3a31b08c6c07dfcd82d966e04ae6c31ba48e129c01cae3ef7b6be0d35810a3d565e0dcd3e99ceea5b2f873d89bda4dadd58ccf61b29fc47bee62491311a644ee77bcaad2f163db9aa676c14b67174c31845620850b8d6a0486dfaf6478bba19a3ad4025c0df91ae1ad45cdf8683cd278745213bbd60e6dd8cfe5e118f8bfd51bb90a7bb7dfa02ff9ef2d329cda01ff177af9eaaf5a28bf432bbea0ed80d681f437fd4b1f24fc99a27c24e3d2289d6d910229afcf80d59002bfb8a7a9f8623de55c7905d7e7f4f35fe07c5d093900c30f164f135732174eb4a560e46fed15e21e2feaaef78966638dcca0b44187d93821df9bba6cc3904e5bfcbb28b1e6e5d7b67693a3100631f4454000760114d19f7ce6cb40f862ad217e527451ec38772cd054bcf1e1b6b0a9046279f82befc22194a8243b2f0313d09cbbb68cf3c9bcd5c398a51f28241ef9e1737135bc12ce9472719c6005c6453515ccf6942802f203e7a32b1546b399a6f676dee786900b9e2460ed6617dfa8514a9c066a77c560cd8f1190ef65dc1541c5188e9c38c735c87fafd82a08a49da4729fda19a6b7fe5c569bb67d5434992da5fc9713e03c104809c542ab10f9cf714993047c3adf3745945a63c32541e53d41291c7a81e726e5f8b7da12995f229689dcb7bc7258e4275418cf72cecf0207a462d3101c4dd1c0ff1d634bd890b4e738f20e00405127bf2857fe8abba51f24e26c7a72c46379a730d58866eef1b0825cbdd312a5d824b061a87403a94c72f9230a3f3296841867a1f637ad7d89f83fbee103eaa9f3fbd4905bcecca3b451a48f8f42f79ca4d38668ec664e37893e35c9c28ee17b6b79dc6ba4e7ca6015857f25111b723d6de5be9882cc2aa2c9c4c0c2cac8e61da3a0f5d266db4586b927e9e669e0bcb5f5af103a5ad1c204bb818fb6767bc58c8e18ecdec5dc014f71cae2f145f57e2e9696a03e125ca0f0afa33c0f27f1f26221b136d6b4906be0118bae58496c47c50598ea235b0994369ccacf7d2eb82abb7e19c7114313d0d3c448b1c5e2a876f199c5f2ae44a0db5504676d0463a8d543f04b705c3dd3972bc1c8e3776e8c8bfd6f44ffc09a96b1fd1f0f167fb5898469888ee339222550375133bbc50df467a5217a0feed1bb232ec9b4d6c29a3b14c2c233decabe71cdc0117bd877f9768eb26c867b49a04112fe3b78acfd6044d2c1fbab31742b43b15b086aea001dab02fa8f333447e5ccf8d6f904087b8564bc74d8bed69f14f1d0208fca520be34dc30df74c6ab41dee5308de1efd5900bab15572ab2e6f0ba46ca87875925ce3fe032e1908237f027b0875881d2dbe37cce8cf21239d2c268d83c504f1df23a9be1dc2a4b2c0ef92a1ef46dc69d142b15101bb5f1b6739faa3a022b8439c166c0ef7f594407b26046c2be547bf827448824614007f26e8ec996f935ef6059a88fdef8cd6fedac57e22058a42cf6ac6bcb34f158d38a2caa1601ac28c4c0cc0bad24352eabfbe60207f7434644898d541fb0b7f39b1e8c88e2f4ef4595be7e1e94318d397736754900244e7568fca1aa7c992d6e0b980dc0b891c07d44541ac51cf16a4428e7ddf30736185a2e2b941743b22cfda90490b049fb97641240e19ac11c69e5da70e7d59043ee907dff69a7b99b15462cb611aba6555d5cc0d2586b096a8f9ae6d2f8013c1d23b9475c15deb4c27c8e30a129514d58fde7a57afc41c91967b662aaebd60185d2657b6b87e9373e37a5fadafe78be44203e7cfe56c4bcc43dec318721a2539366be24204782d1bfb9e9fb2f9f9ae8319704646b833a391b03b85932b676722dafb14e5a5fdf73bb18c8acb2847619466d85f49b75499572ae765917ad149f8ca5b0f3e12f542da5ce3734f47145ddbc70e627288ccc0ffd66e1173c4e996e9a45228525cb3) (by decide +kernel)

theorem s0_0 : jt (1 / 2 ^ 126) 6 8181 989173 ≤ 1 / 2 ^ 40 :=
  jt_small 6 8181 989173 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8181 989172 568908 4093 451 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 9 2164 8181 ≤ 1 / 2 ^ 41 :=
  jt_small 9 2164 8181 41 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2164 8180 21163 3896 50 41 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 819 2164 ≤ 1 / 2 ^ 42 :=
  jt_small 8 819 2164 42 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 819 2163 18428 3633 48 42 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 378 819 ≤ 1 / 2 ^ 43 :=
  jt_small 7 378 819 43 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 378 818 20833 3300 50 43 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 198 378 ≤ 1 / 2 ^ 44 :=
  jt_small 6 198 378 44 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 198 377 24455 3122 52 44 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 113 198 ≤ 1 / 2 ^ 44 :=
  jt_small 5 113 198 44 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 113 197 30396 3035 57 44 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 4 71 113 ≤ 1 / 2 ^ 44 :=
  jt_small 4 71 113 44 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 71 112 40354 3036 64 44 (by decide +kernel))
theorem s0_7 : jt (1 / 2 ^ 126) 3 49 71 ≤ 1 / 2 ^ 54 :=
  jt_le_exact _ (by positivity) le_rfl 3 49 71 54 (by norm_num) (by norm_num) ((ShrincsGolfCandidate.Match.pr_mono fun _ h => lt_of_lt_of_le h (by omega)).trans (pt_3_49_75.trans (by norm_num)))
theorem s0_z49 : jt (1 / 2 ^ 126) 0 7 49 ≤ 1 / 2 ^ 108 :=
  jt_zero_lo _ (by positivity) le_rfl 7 49 (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7806 892151 ≤ 1 / 2 ^ 42 :=
  jt_small 6 7806 892151 42 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7806 892150 551739 4093 439 42 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 9 2116 7806 ≤ 1 / 2 ^ 43 :=
  jt_small 9 2116 7806 43 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2116 7805 20427 3895 49 43 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 810 2116 ≤ 1 / 2 ^ 44 :=
  jt_small 8 810 2116 44 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 810 2115 20063 3516 49 44 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 378 810 ≤ 1 / 2 ^ 45 :=
  jt_small 7 378 810 45 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 378 809 20960 3288 50 45 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 199 378 ≤ 1 / 2 ^ 46 :=
  jt_small 6 199 378 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 199 377 24714 3115 53 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 5 115 199 ≤ 1 / 2 ^ 47 :=
  jt_small 5 115 199 47 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 115 198 31194 3029 57 47 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 72 115 ≤ 1 / 2 ^ 47 :=
  jt_small 4 72 115 47 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 72 114 40999 3043 65 47 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 3 49 72 ≤ 1 / 2 ^ 54 :=
  jt_le_exact _ (by positivity) le_rfl 3 49 72 54 (by norm_num) (by norm_num) ((ShrincsGolfCandidate.Match.pr_mono fun _ h => lt_of_lt_of_le h (by omega)).trans (pt_3_49_75.trans (by norm_num)))
theorem s1_8 : jt (1 / 2 ^ 126) 2 36 49 ≤ 1 / 2 ^ 47 :=
  jt_le_exact _ (by positivity) le_rfl 2 36 49 47 (by norm_num) (by norm_num) (pt_2_36_49)
theorem s1_z36 : jt (1 / 2 ^ 126) 0 6 36 ≤ 1 / 2 ^ 108 :=
  jt_zero_lo _ (by positivity) le_rfl 6 36 (by norm_num) (by norm_num)
theorem s1_z49 : jt (1 / 2 ^ 126) 0 7 49 ≤ 1 / 2 ^ 108 :=
  jt_zero_lo _ (by positivity) le_rfl 7 49 (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 6644 1293503 ≤ 1 / 2 ^ 48 :=
  jt_small 5 6644 1293503 48 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 6644 1293502 951981 4094 732 48 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 1968 6644 ≤ 1 / 2 ^ 49 :=
  jt_small 9 1968 6644 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1968 6643 19363 3869 49 49 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 789 1968 ≤ 1 / 2 ^ 50 :=
  jt_small 8 789 1968 50 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 789 1967 19940 3471 49 50 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 378 789 ≤ 1 / 2 ^ 51 :=
  jt_small 7 378 789 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 378 788 21469 3248 50 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 202 378 ≤ 1 / 2 ^ 52 :=
  jt_small 6 202 378 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 202 377 25480 3095 53 52 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 118 202 ≤ 1 / 2 ^ 52 :=
  jt_small 5 118 202 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 118 201 32328 3025 58 52 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 75 118 ≤ 1 / 2 ^ 52 :=
  jt_small 4 75 118 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 117 42926 3052 66 52 (by decide +kernel))
theorem s2_7 : jt (1 / 2 ^ 126) 3 49 75 ≤ 1 / 2 ^ 54 :=
  jt_le_exact _ (by positivity) le_rfl 3 49 75 54 (by norm_num) (by norm_num) (pt_3_49_75)
theorem s2_z49 : jt (1 / 2 ^ 126) 0 7 49 ≤ 1 / 2 ^ 108 :=
  jt_zero_lo _ (by positivity) le_rfl 7 49 (by norm_num) (by norm_num)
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
theorem s3_5 : jt (1 / 2 ^ 126) 3 98 134 ≤ 1 / 2 ^ 140 :=
  jt_big 3 98 134 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 98 133 109283 3475 115 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 3 96 133 107318 3468 113 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 109 98 ≤ 1 / 2 ^ 140 :=
  jt_big 4 109 98 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 109 97 61372 3071 79 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 107 97 60348 3065 79 100 (by decide +kernel))
theorem s3_z15 : jt (1 / 2 ^ 126) 0 5 15 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 5 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z109d : jt (1 / 2 ^ 126) 0 15 109 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 15 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z109s : jt (1 / 2 ^ 126) 0 12 109 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 12 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 8076 955869 ≤ 1 / 2 ^ 45 :=
  jt_small 6 8076 955869 45 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8076 955868 560921 4093 445 45 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 2151 8076 ≤ 1 / 2 ^ 46 :=
  jt_small 9 2151 8076 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2151 8075 21242 3885 50 46 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1155 2151 ≤ 1 / 2 ^ 47 :=
  jt_small 9 1155 2151 47 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1155 2150 12537 3522 44 47 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 3 122 1155 ≤ 1 / 2 ^ 46 :=
  jt_small 3 122 1155 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 122 1154 152061 3803 146 46 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 3 60 122 ≤ 1 / 2 ^ 50 :=
  jt_small 3 60 122 50 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 60 121 70099 3331 86 50 (by decide +kernel))
theorem s4_t122 : jt (1 / 2 ^ 126) 3 122 122 ≤ 1 / 2 ^ 80 :=
  jt_small 3 122 122 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 122 121 132218 3531 131 80 (by decide +kernel))
theorem s4_t60 : jt (1 / 2 ^ 126) 3 122 60 ≤ 1 / 2 ^ 80 :=
  jt_small 3 122 60 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 122 59 128767 3444 129 80 (by decide +kernel))

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ 1 / 2 ^ 36 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8181, 989173, 1461501637330902918203684832716283019655932542976), (9, 2164, 8181, 730750818665451459101842416358141509827966271488), (8, 819, 2164, 365375409332725729550921208179070754913983135744), (7, 378, 819, 182687704666362864775460604089535377456991567872), (6, 198, 378, 91343852333181432387730302044767688728495783936), (5, 113, 198, 91343852333181432387730302044767688728495783936), (4, 71, 113, 91343852333181432387730302044767688728495783936), (3, 49, 71, 89202980794122492566142873090593446023921664), (0, 7, 49, 4951760157141521099596496896)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_7.trans (by norm_num), s0_z49.trans (by norm_num)⟩) _ 16087935992181579780556650047862938578803023151104 (by decide +kernel)).trans ?_
  norm_num
theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7806, 892151, 365375409332725729550921208179070754913983135744), (9, 2116, 7806, 182687704666362864775460604089535377456991567872), (8, 810, 2116, 91343852333181432387730302044767688728495783936), (7, 378, 810, 45671926166590716193865151022383844364247891968), (6, 199, 378, 22835963083295358096932575511191922182123945984), (5, 115, 199, 11417981541647679048466287755595961091061972992), (4, 72, 115, 11417981541647679048466287755595961091061972992), (3, 49, 72, 89202980794122492566142873090593446023921664), (2, 36, 49, 11417981541647679048466287755595961091061972992), (0, 6, 36, 4951760157141521099596496896), (0, 7, 49, 4951760157141521099596496896)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_8.trans (by norm_num), s1_z36.trans (by norm_num), s1_z49.trans (by norm_num)⟩) _ 5674736826198896489543818052473387127657663037440 (by decide +kernel)).trans ?_
  norm_num
theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 6644, 1293503, 5708990770823839524233143877797980545530986496), (9, 1968, 6644, 2854495385411919762116571938898990272765493248), (8, 789, 1968, 1427247692705959881058285969449495136382746624), (7, 378, 789, 713623846352979940529142984724747568191373312), (6, 202, 378, 356811923176489970264571492362373784095686656), (5, 118, 202, 356811923176489970264571492362373784095686656), (4, 75, 118, 356811923176489970264571492362373784095686656), (3, 49, 75, 89202980794122492566142873090593446023921664), (0, 7, 49, 4951760157141521099596496896)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_7.trans (by norm_num), s2_z49.trans (by norm_num)⟩) _ 74216880020709915082681470639603148588606029824 (by decide +kernel)).trans ?_
  norm_num
theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1492, 7183, 1152921504606846976), (7, 543, 1492, 1152921504606846976), (6, 274, 543, 1152921504606846976), (4, 134, 274, 1152921504606846976), (3, 98, 134, 1152921504606846976), (4, 109, 98, 1152921504606846976), (0, 5, 15, 1), (0, 15, 109, 1), (0, 12, 109, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z15.trans (by norm_num), s3_z109d.trans (by norm_num), s3_z109s.trans (by norm_num)⟩) _ 146421031085069566236 (by decide +kernel)).trans ?_
  norm_num
theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ 1 / 2 ^ 42 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8076, 955869, 45671926166590716193865151022383844364247891968), (9, 2151, 8076, 22835963083295358096932575511191922182123945984), (9, 1155, 2151, 11417981541647679048466287755595961091061972992), (3, 122, 1155, 22835963083295358096932575511191922182123945984), (3, 60, 122, 1427247692705959881058285969449495136382746624), (3, 122, 122, 1329227995784915872903807060280344576), (3, 122, 60, 1329227995784915872903807060280344576)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t122.trans (by norm_num), s4_t60.trans (by norm_num)⟩) _ 319703483166135013357056057156686910549735243776 (by decide +kernel)).trans ?_
  norm_num
theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ 1 / 2 ^ 42 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8076, 955869, 45671926166590716193865151022383844364247891968), (9, 2151, 8076, 22835963083295358096932575511191922182123945984), (9, 1155, 2151, 11417981541647679048466287755595961091061972992), (3, 122, 1155, 22835963083295358096932575511191922182123945984), (3, 60, 122, 1427247692705959881058285969449495136382746624), (3, 122, 122, 1329227995784915872903807060280344576), (3, 122, 60, 1329227995784915872903807060280344576)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t122.trans (by norm_num), s4_t60.trans (by norm_num)⟩) _ 319703483187402661289614711123147823514220756992 (by decide +kernel)).trans ?_
  norm_num
theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ 1 / 2 ^ 42 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8076, 955869, 45671926166590716193865151022383844364247891968), (9, 2151, 8076, 22835963083295358096932575511191922182123945984), (9, 1155, 2151, 11417981541647679048466287755595961091061972992), (3, 122, 1155, 22835963083295358096932575511191922182123945984), (3, 60, 122, 1427247692705959881058285969449495136382746624), (3, 122, 122, 1329227995784915872903807060280344576), (3, 122, 60, 1329227995784915872903807060280344576)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t122.trans (by norm_num), s4_t60.trans (by norm_num)⟩) _ 342539446291965667319105940600800658660830216192 (by decide +kernel)).trans ?_
  norm_num
theorem fail_sum : errF (1/2^126) (tr 3) ≤ 1/2^132 ∧ (1/2^132 + 1/2^146 : ℝ) ≤ 1/2^128 := ⟨err3, by norm_num⟩
theorem list_fail : ∀ l < 3, errF (1/2^126) (tr l) ≤ 1/2^ER l := by
  intro l hl; interval_cases l
  · exact err0
  · exact err1
  · exact err2
theorem top_fail : ∀ i < 3, errF (1/2^126) (tr (4+i)) ≤ 1/2^42 := by
  intro i hi; interval_cases i
  · exact err4
  · exact err5
  · exact err6

/-! ### Signing moment (Top-Down: T2 -> T1 -> T0 -> FTS) -/
def tr9 (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2
def FS (u : Nat) : Nat := u - 2 + u*(tr9 [4,6,8,8] 16 + 1) + min (16*u) 512 * tr9 [6,7,7,4] 16 + 12*512*tr9 [8,8,6] 8 + 512*154
def opC : Nat := L 3 * (w 3 - 1) + 1 + 5
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + 5
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3 + mF + 1]
theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : Nat) : ℚ := SrN l / 10^10
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) : ℚ := z (4+l)
def zC (l : Nat) : ℚ := z (8+l)
def f (l : Nat) : ℚ := zC l * pL l
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6
theorem affine : Sr 3*zT 2*Sr 2*zT 1*Sr 1*zT 0*Sr 0*zT 3 ≤ k 0 ∧
  f 3 + Sr 3*zT 2*f 2 + Sr 3*zT 2*Sr 2*zT 1*f 1 + Sr 3*zT 2*Sr 2*zT 1*Sr 1*zT 0*(z 15 * pL 0) ≤ k 1 ∧
  Sr 3*zT 2*Sr 2*zT 1*zC 1*z 15*zT 3 ≤ k 2 ∧
  f 3 + Sr 3*zT 2*f 2 + Sr 3*zT 2*Sr 2*zT 1*(zC 1 + zC 1*z 15) ≤ k 3 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + (k 4 * k 0 + k 1 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (k 2 + k 3 * Uq (j+1)))) ≤ Uq j := by decide +kernel
theorem moment : z 0 * ZR * Uq 0 ≤ 2^16 := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l ∧ 1 ≤ zC l ∧ 1 ≤ sib l ∧ 0 ≤ f l) ∧ (∀ j ≤ 26, 1 ≤ Uq j) ∧ (∀ i < 5, 0 ≤ k i) ∧
  (∀ s < 3, z (1 + s) ≤ z 15) ∧ 0 ≤ ZR := by decide +kernel

/-! ### Cycles and memory of the searches -/
def srt (m : Nat) : Nat := Nat.clog 2 m * (16*m + 21) + 36*m
def tailC (m u : Nat) : Nat := srt m + 50*u + 60
def wS : Shp → Nat → Nat
  | .tip r, z => 130*r + (4*r + tailC r r + 20) + 3*z + 1
  | .join b n l r, z => 130*(2*n) + 110*(2*l.cap) + (140*l.cap + 110*n + tailC (2*n) n + 120) + 3*z + 15 + wS l 1 + wS r (2^b)
def twS : Shp → Nat | .tip r => srt r + 28 | .join _ n l r => srt n + 28 + twS l + twS r
def TAB0 : Nat := 0x600000
def TAB1 : Nat := 0xe20000
def msSum (i tips : Nat) : Nat := match tr i with
  | .tip _ => 0
  | .join b _ l r => 29 + 3*12288 + 10*((TAB1 - TAB0)/64) + 126 + wS l 1 + 76*l.cap + wS r (2^b) + 76*r.cap + twS l + twS r + 74*tips + 43*l.cap + 60
def msCyc : Nat → Nat | 0 => 93000000 | 1 => 112000000 | 2 => 89000000 | 3 => 73000000 | _ => 59000000
theorem cycles : msSum 0 512 + 4000000 ≤ msCyc 0 ∧ msSum 1 992 + 4000000 ≤ msCyc 1 ∧ msSum 2 512 + 4000000 ≤ msCyc 2 ∧ msSum 3 412 + 3000000 ≤ msCyc 3 ∧
  ∀ i < 3, msSum (4+i) (2^(4+i)) + 4000000 ≤ msCyc 4 := by decide +kernel
def trBl (i : Nat) : Nat := N i/4 * (4*(L i*(w i - 1) + 1) + 5) + hard2 (tr i)
def trCyc (i : Nat) : Nat := N i/4 * 214173 + 1000
def PC : Nat := 80
def hsBl : Nat := (mT 0 + mT 1 + mT 2) + 3 + (trBl 0 + trBl 1 + trBl 2) + (sibC 0 + sibC 1 + sibC 2) + 5 + 926
def hsCyc : Nat := PC*(mT 0 + mT 1 + mT 2) + 4*300000 + trCyc 0 + trCyc 1 + trCyc 2 + 46 + msCyc 0 + msCyc 1 + msCyc 2
def bgBl : Nat := 988616 - 88584 - (Sheet.FS 64 - FS 64) + hard2 (tr 6) + mF + 1
def DEC : Nat := 1000
theorem sg_sum : 2^26*260 + 26*(130*bgBl + PC*mF + DEC + 90000000 + msCyc 4 + 130*hsBl + hsCyc + 2000) + 130*trBl 3 + trCyc 3 + msCyc 3 + 127000 ≤ 67000000000 ∧ 67000000000 < 2^36 := by decide +kernel
theorem vf_sum : 130*verifyCalls + 250200 + DEC ≤ 200*SZ := by decide +kernel
def entB (t m : Nat) : Nat := ((List.range m).map fun d => 2^(d+1) * 24 * (if d + 1 = m then R t else max (max (R t) (Rs t)) (2 * (ls.getD t []).getD d 0))).sum
def bktB (t m : Nat) : Nat := ((List.range m).map fun d => (if d = 0 then 1 else 2) * 2^(d+1) * 8 * 2^((mb.getD t []).getD d 0)).sum
theorem memory : (∀ t < 5, 0x190000 + entB t ([9, 10, 9, 9, 6].getD t 0) ≤ TAB0 ∧ TAB0 + bktB t ([9, 10, 9, 9, 6].getD t 0) ≤ TAB1) ∧ TAB1 ≤ 16690000 ∧
  ∀ t < 5, (ls.getD t []).getD 0 0 ≤ 8704 ∧ ∀ d < 9, 2 * (ls.getD t []).getD (d+1) 0 ≤ 4608 := by decide +kernel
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
def rateA : ℚ := Btot + 2/2^141 + (2^46*m2C + 1/2^367)/qMin
def rateB : ℚ := Btot + (1 + 2^32)/2^196 + (2^101*m2C + 1/2^367)/2^95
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
