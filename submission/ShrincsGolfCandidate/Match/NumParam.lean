import Mathlib.Data.Nat.Notation
/-! Parameters and witness literals of S = 2,760: matched siblings, folded leaf, weighted middle words (255 ranks), no counter sent, from `Next60Num.lean`. Layers are counted from the bottom. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2757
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
def V : Nat → Nat | 0 => 444 | 1 => 399 | 2 => 444 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 30 | 1 => 26 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 45635 | 1 => 54132 | 2 => 45635 | _ => 54132
def CR : Nat → Nat | 0 => 955769 | 1 => 989073 | 2 => 892051 | _ => 1293403
/-- Carry of the digest. -/
def T_MSG : Nat := 104540
/-- Signing load: lifetime + early-hit allowance for 96-bit salt (`2^32 + 3 * 2^19`). -/
def LD : Nat := 2^40 + 2^32 + 3 * 2^19
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3 (H0-LN), few-time tops with 16, 32, 64 owners (tip-join bt4 = 3 on trees 4..6). -/
def mb : List (List Nat) := [[6, 9, 8, 7, 6, 5, 4, 3, 0], [6, 9, 8, 7, 6, 5, 4, 3, 2, 0], [5, 9, 8, 7, 6, 5, 4, 3, 0], [19, 8, 7, 6, 4, 3, 4, 0, 0], [6, 9, 9, 3], [6, 9, 9, 3, 3], [6, 9, 9, 3, 3, 3]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[8181, 2164, 819, 378, 198, 113, 71, 49, 7], [7806, 2116, 810, 378, 199, 115, 72, 49, 36, 6], [6644, 1968, 789, 378, 202, 118, 75, 49, 7], [7183, 1492, 543, 274, 134, 98, 109, 15, 5], [8076, 2151, 1155, 122], [8076, 2151, 1155, 122, 60], [8076, 2151, 1155, 122, 60, 46]]
/-- Nonce ranges: layers 0 to 3 (deep leaves), few-time top. -/
def R : Nat → Nat | 0 => 7 | 1 => 6 | 2 => 7 | 3 => 5 | _ => 122
/-- Shallow-leaf nonce ranges for uneven layers 1 and 3 (saves 120 auth bits so larger nonce still fits easily). -/
def Rs : Nat → Nat | 1 => 7 | 3 => 12 | i => R i
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 52480 | 1 => 20 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 52480 | 1 => 58 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3314937321959258818499682779276580 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3269656894528854493300944412468903 | 2 => 3904133796984096631450854097079323 | _ => 3269656894528854493300944412468903
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 71219 | 1 => 136596 | 2 => 71219 | _ => 136596
def K_MSG : Nat := 4138
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 8181
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 170
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 194 | 1 => 164 | 2 => 194 | _ => 164
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 2633 | 1 => 42121 | 2 => 10531 | _ => 165
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11575610707 | 1 => 11940694146 | 2 => 11575610707 | _ => 11940694146
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11802255586962532570171397, 84131241460678876840477431569911345178986853), (11802393001811011391032018, 84121679066865959326693820190222179127538140), (11969287388877957327912830, 73274488768635507951601968171163480830416285), (14162706704355039084205677, 11939575764526495182681307869973105307945956), (14162871602173213669238421, 11937947314133139020579083211369270020423658), (14363144866653548793495396, 10115410113253508329275084975118286607927325), (16995248045226046901046812, 1146639276089451708710119399271630715090533), (16995445922607856403086105, 1146451609148996332341482700994345950822387), (17235773839984258552194475, 939767308094805745216377205011142868599728)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 41
def kap : Nat → Nat | 0 => 7981704851 | 1 => 4789022911 | _ => 2873413747
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 29
def MN : Nat := 124
def SN : Nat := 99995
end Match2769
