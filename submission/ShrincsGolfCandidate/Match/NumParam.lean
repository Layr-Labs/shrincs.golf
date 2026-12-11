import Mathlib.Data.Nat.Notation
/-! Parameters and witness literals of S = 2,760: matched siblings, folded leaf, weighted middle words (255 ranks), no counter sent, from `Next60Num.lean`. Layers are counted from the bottom. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2758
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
def V : Nat → Nat | 0 => 444 | 1 => 400 | 2 => 444 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 45635 | 1 => 53159 | 2 => 45635 | _ => 54132
def CR : Nat → Nat | 0 => 605321 | 1 => 859126 | 2 => 892051 | _ => 1293403
/-- Carry of the digest. -/
def T_MSG : Nat := 108200
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3, few-time tops with 16, 32, 64 owners (tip-join bt4 = 3 on trees 4..6). -/
def mb : List (List Nat) := [[6, 8, 9, 7, 6, 5, 5, 0], [6, 8, 9, 7, 6, 5, 4, 4, 0], [5, 9, 9, 7, 6, 5, 4, 0], [19, 8, 7, 6, 4, 4, 4, 0], [6, 9, 9, 3], [6, 9, 9, 4, 3], [6, 9, 9, 4, 4, 3]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7476, 1455, 961, 403, 201, 112, 92, 11], [7603, 1471, 972, 409, 205, 116, 72, 63, 10], [6485, 1932, 1104, 436, 213, 119, 75, 10], [7183, 1492, 543, 274, 134, 115, 112, 12], [6308, 1891, 1077, 114], [6308, 1891, 1077, 156, 114], [6308, 1891, 1077, 156, 75, 114]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 11 | 1 => 10 | 2 => 10 | 3 => 12 | _ => 114
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3375594372784055822939621682083396 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3329878497838854655930207939266466 | 2 => 3904133796984096631450854097079323 | _ => 3269656894528854493300944412468903
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 71219 | 1 => 135431 | 2 => 71219 | _ => 136596
def K_MSG : Nat := 3998
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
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
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11575610707 | 1 => 11898931406 | 2 => 11575610707 | _ => 11940694146
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11779288427085613129952365, 85744844971272583548217794963629914601859190), (11779514717610127693201547, 85728796484457853971430035053517745557060731), (11946088842590482519274141, 74694159082460324008533967906807430700376013), (14135146112502735755942839, 12214895675368288588757502201831101958258721), (14135417661132153231841856, 12212152276535811030159769649034603522384412), (14335306611108579023128969, 10351042922864891422765080849709402962419106), (16962175335003282907131406, 1178441025337489981836167056221172419012439), (16962501193358583878210228, 1178123426772128591613787615167594038719283), (17202367933330294827754763, 966097748840157360488501145092126106085443)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 44
def kap : Nat → Nat | 0 => 7185920937 | 1 => 4311552562 | _ => 2586931538
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 26
def MN : Nat := 121
def SN : Nat := 99999
end Match2769
