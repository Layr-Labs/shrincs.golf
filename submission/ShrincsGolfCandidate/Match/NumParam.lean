import Mathlib.Data.Nat.Notation
/-! Parameters and witness literals of S = 2,761: matched siblings, folded leaf, the few-time middle code with 47 words and four unsent counters (the few-time top stands below layer 0), `k_top = 3`. Layers are counted from the bottom. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2761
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
def V : Nat → Nat | 0 => 442 | 1 => 400 | 2 => 445 | _ => 400
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No layer sends its counter; tree `l` offers `CR (l+1) + 100` pairs, the few-time top `CR 0 + 100` (`mTop`). -/
def CT : Nat → Nat | 0 => 49468 | 1 => 55128 | 2 => 46303 | _ => 55128
def CR : Nat → Nat | 0 => 655424 | 1 => 888835 | 2 => 903930 | _ => 1313929
/-- Carry of the digest. -/
def T_MSG : Nat := 138600
/-- Digest: raw bits and three words. -/
def RAW : Nat := 85
def W1 : Nat := 57
def W2 : Nat := 57
def W3 : Nat := 57
/-- Matched bits by depth, from depth 1: trees of layers 0 to 3, few-time tops with 16, 32, 64 owners. -/
def mb : List (List Nat) := [[6, 8, 8, 6, 6, 5, 4, 0], [6, 8, 8, 6, 5, 4, 4, 4, 0], [5, 8, 8, 6, 6, 4, 4, 0], [19, 7, 6, 5, 4, 3, 4, 0], [6, 8, 10, 0], [6, 8, 10, 4, 0], [6, 8, 10, 4, 4, 0]]
/-- List caps by depth. -/
def ls : List (List Nat) := [[8113, 1649, 800, 317, 220, 145, 97, 11], [8233, 1676, 818, 327, 173, 107, 92, 88, 11], [7226, 1591, 809, 332, 235, 122, 99, 11], [7183, 1296, 493, 276, 188, 144, 162, 14], [6909, 1540, 1487, 40], [6909, 1540, 1487, 231, 40], [6909, 1540, 1487, 231, 115, 40]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 14 | _ => 40
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 600361 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 600361 | 1 => 145 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: at most 2 largest digits, and the rule `FoldOK`. -/
def NX : Nat → Nat | 0 => 3761825389018849238967643690346265 | 1 => 3375594372784055822939621682083396 | 2 => 4018931963902491075325195238430936 | _ => 3375594372784055822939621682083396
def NS : Nat → Nat | 0 => 3739219043143903181788509992944466 | 1 => 3337775508287227868247196335987294 | 2 => 3995516591844903312972023404200023 | _ => 3337775508287227868247196335987294
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 60095 | 1 => 112037 | 2 => 58263 | _ => 112037
def K_MSG : Nat := 10417607467
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 8
def O1 : Nat := 19
def T3 : Nat := 7
def O3 : Nat := 17
/-- Longest list. -/
def LMAX : Nat := 8233
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 82
def THI : Nat := 177
def CLO : Nat → Nat | 0 => 104 | 1 => 104 | 2 => 104 | _ => 104
def CHI : Nat → Nat | 0 => 186 | 1 => 167 | 2 => 199 | _ => 167
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5292033 | 1 => 330753 | 2 => 10337 | _ => 162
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
