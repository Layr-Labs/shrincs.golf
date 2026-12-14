import Mathlib.Data.Nat.Notation
/-! Numeric inputs for the quarter-nonce row. Index words by the layer receiving the offers. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2755
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 135
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 143
/-- Prime of the chain starts: `A * 2^121 - PSUB`. -/
def PSUB : Nat := 7
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 440 | 1 => 399 | 2 => 440 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 34 | 1 => 31 | 2 => 34 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 49902 | 1 => 54132 | 2 => 49902 | _ => 54132
def CR : Nat → Nat | 0 => 1184851 | 1 => 1179280 | 2 => 1184851 | _ => 1293403
/-- Carry of the digest. -/
def T_MSG : Nat := 108098
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Search rows by depth. The last two few-time joins have zero match bits. -/
def mb : List (List Nat) := [[6, 9, 8, 7, 5, 5, 4, 4, 0], [6, 9, 8, 7, 5, 5, 4, 4, 0, 0], [6, 9, 8, 7, 6, 5, 3, 4, 0], [19, 8, 7, 5, 5, 4, 4, 0, 0], [6, 9, 8, 8, 0, 0], [6, 9, 8, 4, 8, 0, 0], [6, 9, 8, 4, 4, 8, 0, 0]]
/-- Caps through the nonce tips, deep paths first. -/
def ls : List (List Nat) := [[8735, 2222, 833, 385, 147, 105, 71, 64, 8], [8758, 2229, 837, 388, 149, 107, 73, 66, 9, 3], [9148, 2275, 844, 389, 204, 118, 59, 62, 8], [7260, 1501, 546, 208, 158, 120, 114, 12, 5], [8758, 2228, 836, 543, 24, 5], [8758, 2228, 836, 147, 275, 17, 5], [8758, 2228, 836, 147, 80, 225, 15, 5]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 8 | 1 => 3 | 2 => 8 | 3 => 5 | _ => 5
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3595941603976085338766798909786625 | 1 => 3314937321959258818499682779276580 | 2 => 3595941603976085338766798909786625 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3569210134062878588652699579049221 | 1 => 3269656894528854493300944412468903 | 2 => 3569210134062878588652699579049221 | _ => 3269656894528854493300944412468903
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 74338 | 1 => 136596 | 2 => 74338 | _ => 136596
def K_MSG : Nat := 4002
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 9148
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 80
def THI : Nat := 524
def CLO : Nat → Nat | _ => 105
def CHI : Nat → Nat | 0 => 89 | 1 => 82 | 2 => 89 | _ => 82
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11749325001 | 1 => 11940694146 | 2 => 11749325001 | _ => 11940694146
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(12523616425387869174644160, 46325023419072802999205911139075676745853177), (12523857015110012636250983, 46315805140015898498845751272682040582759107), (12700956884984301893802743, 40004409586897260891728772748088053260445820), (15028339710465443009572992, 5834705169246018806696964698631567441124002), (15028628418132015163501180, 5833311929925805713327488933778312545642159), (15241148261981162272563292, 4892936470567728936188243242763944895017835), (18034007652558531611487590, 485582288669430452760474579130076570975208), (18034354101758418196201416, 485443152347189180795790638324119357180355), (18289377914377394727075950, 393118634941165917254651911468445892176331)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 43
def kap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 890
def MN : Nat := 576
def SN : Nat := 99999
end Match2769
