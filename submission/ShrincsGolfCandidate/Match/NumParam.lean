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
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 45635 | 1 => 54132 | 2 => 45635 | _ => 54132
def CR : Nat → Nat | 0 => 605321 | 1 => 874950 | 2 => 892051 | _ => 1293403
/-- Carry of the digest. -/
def T_MSG : Nat := 108098
/-- Digest: raw bits and three words. -/
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3, few-time tops with 16, 32, 64 owners (tip-join bt4 = 3 on trees 4..6). -/
def mb : List (List Nat) := [[6, 8, 9, 7, 6, 5, 5, 0], [6, 8, 9, 7, 6, 5, 4, 4, 0], [6, 9, 9, 7, 6, 5, 4, 0], [19, 8, 7, 6, 4, 4, 4, 0], [6, 9, 9, 3], [6, 9, 9, 4, 3], [6, 9, 9, 4, 4, 3]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[7526, 1460, 962, 404, 201, 112, 92, 11], [7603, 1471, 972, 409, 205, 116, 72, 63, 10], [9147, 2274, 1188, 450, 216, 120, 75, 10], [7183, 1492, 543, 274, 134, 115, 112, 12], [6308, 1891, 1077, 114], [6308, 1891, 1077, 156, 114], [6308, 1891, 1077, 156, 75, 114]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 11 | 1 => 10 | 2 => 10 | 3 => 12 | _ => 114
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3314937321959258818499682779276580 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3269656894528854493300944412468903 | 2 => 3904133796984096631450854097079323 | _ => 3269656894528854493300944412468903
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 71219 | 1 => 136596 | 2 => 71219 | _ => 136596
def K_MSG : Nat := 4002
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 9147
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 164
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 97 | 1 => 164 | 2 => 97 | _ => 82
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11575610707 | 1 => 11940694146 | 2 => 11575610707 | _ => 11940694146
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(11948140852364700818264464, 74567482049009961845558625172707439588351584), (11948370386693297307246051, 74553325537588424980420427516279945703649904), (12117332299795640900645855, 64828973775211477967540020772202072683833283), (14337769022837640981917357, 10329980763028288047540372422551114667796494), (14338044464031956768695261, 10327627452278530345858823657185797157760258), (14540798759754769080775026, 8732993059935513813483030895571143645994719), (17205322827405169178300829, 963739266198093210638843165808387474189722), (17205653356838348122434313, 963475808634363920121387977144765018548715), (17448958511705722896930031, 787836099525946924732543782879494890231126)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 43
def kap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 55
def MN : Nat := 157
def SN : Nat := 99999
end Match2769
