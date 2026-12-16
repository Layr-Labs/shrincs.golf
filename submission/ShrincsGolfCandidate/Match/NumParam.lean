-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Data.Nat.Notation
/-! Numeric inputs for the 91-bit survive row. Index words by the layer receiving the offers. -/
set_option maxRecDepth 100000
namespace Match2769
/-! ### Parameters -/
/-- Signature bytes. -/
def SZ : Nat := 2754
/-- Chain radix `A * 2^121`, Merkle radix `A * 2^120`. -/
def A : Nat := 135
/-- Guard step 1: radix `H1 * 2^121`. -/
def H1 : Nat := 143
/-- Prime of the chain starts: `A * 2^121 - PSUB`. -/
def PSUB : Nat := 2^21 - 1
/-- Leaves, deep leaves, height, chains, chain length, digit sum. -/
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def ht : Nat → Nat | 0 => 9 | 1 => 10 | 2 => 9 | _ => 9
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def cut : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
def V : Nat → Nat | 0 => 443 | 1 => 398 | 2 => 443 | _ => 398
/-- A leaf has no counter hit with probability at most `2^-B l`. -/
def B : Nat → Nat | 0 => 31 | 1 => 31 | 2 => 31 | _ => 34
/-- Carry of the counter search; tries after which a leaf fails with at most `2^-B l`. No counter is sent: tree `l` offers `CR (l+1) + 100` pairs (`mTop`), the few-time top `CR 0 + 100`. -/
def CT : Nat → Nat | 0 => 47072 | 1 => 56759 | 2 => 47072 | _ => 55139
def CR : Nat → Nat | 0 => 1129659 | 1 => 1362160 | 2 => 1012944 | _ => 1303158
/-- Each tree uses one polynomial. -/
def nCoef : Nat → Nat | 0 => 291 | 1 => 627 | 2 => 280 | _ => 329
def nCalls : Nat → Nat | 0 => 147 | 1 => 315 | 2 => 141 | _ => 166
/-- Carry of the digest. -/
def T_MSG : Nat := 111237
/-- Digest: raw bits and three words. -/
def RAW : Nat := 99
def W1 : Nat := 38
def W2 : Nat := 55
def W3 : Nat := 64
/-- Actual bucket counts, root first, including unmatched nonce joins. -/
def moduli : List (List Nat) :=
  [[72, 512, 256, 128, 64, 32, 16, 16, 1],
   [90, 512, 256, 128, 54, 32, 16, 32, 1, 1],
   [80, 512, 256, 128, 60, 32, 16, 16, 1],
   [524288, 256, 128, 36, 32, 16, 32, 1, 1],
   [80, 540, 320, 216, 1, 1, 1],
   [80, 540, 320, 32, 216, 1, 1, 1],
   [80, 540, 320, 32, 32, 216, 1, 1, 1]]
/-- Binary factors omitted from the low stream. -/
def mb : List (List Nat) :=
  [[3, 9, 8, 7, 6, 5, 4, 4, 0],
   [1, 9, 8, 7, 1, 5, 4, 5, 0, 0],
   [4, 9, 8, 7, 2, 5, 4, 4, 0],
   [19, 8, 7, 2, 5, 4, 5, 0, 0],
   [4, 2, 6, 3, 0, 0, 0],
   [4, 2, 6, 5, 3, 0, 0, 0],
   [4, 2, 6, 5, 5, 3, 0, 0, 0]]
/-- Caps through the nonce tips, deep paths first. -/
def ls : List (List Nat) :=
  [[9951, 2362, 854, 387, 201, 115, 72, 63, 8],
   [9599, 2319, 845, 384, 184, 110, 70, 81, 9, 3],
   [10260, 2397, 859, 388, 195, 114, 72, 63, 8],
   [7260, 1501, 546, 218, 160, 121, 140, 13, 5],
   [9559, 2376, 956, 523, 23, 5, 3],
   [9559, 2376, 956, 208, 280, 17, 5, 3],
   [9559, 2376, 956, 208, 115, 227, 16, 4, 3]]
/-- Nonce ranges: layers 0 to 3, few-time top. -/
def R : Nat → Nat | 0 => 8 | 1 => 3 | 2 => 8 | 3 => 5 | _ => 3
/-- Failed leaves per layer that a key of the strong and of the weak tier stays below. -/
def fs : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def fw : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-! ### Witnesses: every one is checked in `NumSheet`, `NumMoment` or `NumSec` -/
/-- Words with digit sum `V l`; those that the signer takes: all nine absorbing prefixes cover their required pairs. -/
def NX : Nat → Nat | 0 => 3812150893260546133690423634730045 | 1 => 3161529593673639901401198803959815 | 2 => 3812150893260546133690423634730045 | _ => 3254405873803217349654974377620625
def NS : Nat → Nat | 0 => 3812070238746119456974247406605721 | 1 => 3161451976596358254986818956997538 | 2 => 3812070238746119456974247406605721 | _ => 3254324700117419100135963013866939
/-- Skips per word, over 10^7. -/
def q : Nat → Nat | 0 => 212 | 1 => 246 | 2 => 212 | _ => 250
def K_MSG : Nat := 123489
/-- `Z1 = 2^T1 * O1`, `Z3 = 2^T3 * O3`. -/
def T1 : Nat := 7
def O1 : Nat := 39
def T3 : Nat := 4
def O3 : Nat := 135
/-- Longest list. -/
def LMAX : Nat := 10260
/-- Remainders of the carried nodes: raw low bits, radix of the top digit. -/
def TLO : Nat := 80
def THI : Nat := 510
def CLO : Nat → Nat | _ => 105
def CHI : Nat → Nat | 0 => 94 | 1 => 78 | 2 => 94 | _ => 81
/-- Weight of failing leaves. -/
def wt : Nat → Nat | 0 => 5391361 | 1 => 336961 | 2 => 10531 | _ => 165
/-- Over 10^10: counter search. -/
def SrN : Nat → Nat | 0 => 11619826297 | 1 => 12020537985 | 2 => 11619826297 | _ => 11951621811
/-- Upper bounds of e^-x, over 2^160. -/
def ex : List (Nat × Nat) := [(12523616425387869174644160, 46325023419072802999205911139075676745853177), (12523857015110012636250983, 46315805140015898498845751272682040582759107), (12700956884984301893802743, 40004409586897260891728772748088053260445820), (15028339710465443009572992, 5834705169246018806696964698631567441124002), (15028628418132015163501180, 5833311929925805713327488933778312545642159), (15241148261981162272563292, 4892936470567728936188243242763944895017835), (18034007652558531611487590, 485582288669430452760474579130076570975208), (18034354101758418196201416, 485443152347189180795790638324119357180355), (18289377914377394727075950, 393118634941165917254651911468445892176331)]
/-- Shift, over `100 * 2^127`; price of a light path. -/
def DN : Nat := 43
def kap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
/-- Second moment from coverage that is not direct, over 2^176; second moment, over 100 * 2^168; whole security sum, over 10^5 * 2^127. -/
def XN : Nat := 890
def MN : Nat := 589
def SN : Nat := 99999
end Match2769
