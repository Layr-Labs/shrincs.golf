import Mathlib.Data.Nat.Notation
/-! Parameters and witness literals of S = 2,762: matched siblings, folded leaf, the few-time middle code with 47 words and three unsent counters, from `Next62Num.lean`. Layers are counted from the bottom. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2762
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 140
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 155
/-- Prime of the chain starts: `A * 2^121 - PSUB`. -/
def PSUB : Nat := 89
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 416
def deep : Nat → Nat | 0 => 512 | 1 => 896 | 2 => 512 | _ => 320
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def V : Nat → Nat | 0 => 444 | 1 => 399 | 2 => 444 | _ => 399
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. Layer 0 sends its counter; tree `l` offers `CR (l+1) + 100` pairs (`mTop`). -/
def CT : Nat → Nat | 0 => 47325 | 1 => 56137 | 2 => 47325 | _ => 56137
def CR : Nat → Nat | 0 => 623523 | 1 => 896969 | 2 => 918876 | _ => 1325954
/-- Carry of the digest. -/
def T_MSG : Nat := 138600
/-- Digest: raw bits and three words. -/
def RAW : Nat := 85
def W1 : Nat := 57
def W2 : Nat := 57
def W3 : Nat := 57
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def mb : List (List Nat) := [[6, 8, 8, 6, 6, 5, 4, 0], [6, 8, 8, 6, 5, 4, 4, 4, 0], [5, 8, 8, 6, 6, 4, 4, 0], [19, 7, 6, 5, 4, 3, 4, 0], [19, 8, 10, 0], [19, 8, 10, 4, 0], [19, 8, 10, 4, 4, 0]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[8113, 1649, 800, 317, 220, 145, 97, 11], [8233, 1676, 818, 327, 173, 107, 92, 88, 11], [7226, 1591, 809, 332, 235, 122, 99, 11], [7183, 1296, 493, 276, 188, 144, 162, 14], [7991, 1890, 1903, 45], [7991, 1890, 1903, 360, 45], [7991, 1890, 1903, 360, 222, 45]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 14 | _ => 45
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 600361 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 600361 | 1 => 145 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3314937321959258818499682779276580 | 2 => 3932138059078085353945536883126920 | _ => 3314937321959258818499682779276580
def NS : Nat → Nat | 0 => 3930526883419144316374457391066171 | 1 => 3307506442500997944281898101581310 | 2 => 3930526883419144316374457391066171 | _ => 3307506442500997944281898101581310
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 4098 | 1 => 22417 | 2 => 4098 | _ => 22417
def K_MSG : Nat := 10417607467
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 8
def O1 : Nat := 19
def T3 : Nat := 7
def O3 : Nat := 17
/-- Longest list. -/
def LMAX : Nat := 8233
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 84
def THI : Nat := 133
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 194 | 1 => 164 | 2 => 194 | _ => 164
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5292033 | 1 => 330753 | 2 => 10337 | _ => 162
/-- Over 10^10: counter search; then `a0 b0 a1 b1 a2 b2 zF0 zF1`. -/
def SrN : Nat → Nat | 0 => 11630715540 | 1 => 11999298859 | 2 => 11630715540 | _ => 11999298859
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(12000378012501113221594273, 71414072844939976111414895035462182119516395), (12000607288617955791212872, 71400530253245203030338812068432661048751267), (12169042604224831151529772, 62114463492023779841816331977916760100390080), (14400453615001335865913128, 9808005515522587113682947054215526907256537), (14400728746341546949455446, 9805773631137136063883181396046456439730296), (14602851125069797381835726, 8296051221804157247534108010580660477734632), (17280544338001603039095754, 905601181461590105677648638718938430811110), (17280874495609856339346536, 905353895572137397647980837944268302338117), (17523421350083756858202872, 740774200685006773996813961013848624867953)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 47
def kap : Nat → Nat | 0 => 5351117222 | 1 => 3210670334 | _ => 1926402200
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 92
def MN : Nat := 198
def SN : Nat := 99953
end Match2769
