import ShrincsGolf
import ShrincsGolfCandidate.S2795.Targets
import ShrincsGolfCandidate.S2795.Layers
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
/-! Parameter sheet of the S = 2,790 design: every contest limit and the security sum as exact inequalities.
Tables (`Mt`, `Hc`, `Lc`, `Pt`) are literals computed outside Lean; this file checks the sums, not the tables. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option linter.all false
namespace ShrincsGolfCandidate.S2795.Sheet
open ShrincsGolf
def A : Nat := 140
abbrev N : Nat → Nat := htN
abbrev L : Nat → Nat := htL
abbrev w : Nat → Nat := htW
abbrev V : Nat → Nat := htV
abbrev B : Nat → Nat := htB
abbrev NX : Nat → Nat := N_HTX
abbrev NS : Nat → Nat := N_SKIP
abbrev CT : Nat → Nat := htCarryT
abbrev CR : Nat → Nat := htMaxCtr
def KH : Nat := 2^24 / A
def T_MSG : Nat := 116484
/-- words of `L` digits below `w` with digit sum `V`: coefficient of a power, read in base `2^160` -/
def coef (w L V : Nat) : Nat := ((2^(160*w) - 1) / (2^160 - 1)) ^ L / 2^(160*V) % 2^160
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l ∧
  ((List.range 3).map fun j => (L l).choose j * coef (w l - 1) (L l - j) (V l - j*(w l - 1))).sum = NS l := by decide +kernel
theorem carries : KH = 119837 ∧ ∀ l < 4, CT l * NX l ≤ A * 2^120 ∧ A * 2^120 < (CT l + 1) * NX l ∧ KH * CT l * NX l < 2^144 - 1 := by decide +kernel
theorem caps : ∀ l < 4, 2 * B l * 6931471808 * (2^144)^2 ≤ (2 * (KH * NS l) * 2^144 + (KH * NS l)^2) * CR l * 10000000000 := by decide +kernel
def q : Nat → Nat | 0 => 2086 | 1 => 16471 | 2 => 2086 | _ => 16471
theorem skips : ∀ l < 4, (NX l - NS l) * 10^7 ≤ q l * NX l := by decide +kernel
/-! digest: 80 raw bits, 58-bit word, 64-bit and 54-bit words with six middle codewords each; shallow leaf weight 6/5 -/
def Z1 : Nat := 896*5 + 64*6
def Z3 : Nat := 334*5 + 89*6
def Z : Nat := 2^18 * Z1 * Z3
def slot : Nat → Nat | 0 => 25 | 1 => 30 | _ => 36
def npos : Nat → Nat | 0 => 2^18*(896*334) | 1 => 2^18*(896*89 + 64*334) | _ => 2^18*(64*89)
def base : Nat := 19*551*173*167*143
def Q1 : Nat := 2^58 / base
def Q2 : Nat := 2^64 / 52^6
def Q3 : Nat := 2^54 / 52^6
def K_MSG : Nat := Q1 * Q3 / T_MSG
def acc : ℚ := (2^80 * base * 52^12 * (Q2 * K_MSG) : Nat) / 2^256
theorem digest : Z1 = 2^8*19 ∧ Z3 = 2^2*551 ∧ 80+58+64+54 = 256 ∧ 80 = 18+8+2+52 ∧ K_MSG = 52127756 ∧ K_MSG * T_MSG ≤ Q1 * Q3 ∧
  npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z := by decide +kernel
/-! signing moment -/
def tr (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2
def FS (u : Nat) : Nat := u - 2 + 30 + u*(tr [4,6,8,8] 16 + 1) + min (16*u) 512 * tr [6,7,7,4] 16 + 12*512*tr [8,9,6] 8 + 512*154
def prf (n : Nat) : Nat := n/4*5 + [0,2,3,4].getD (n%4) 0
/-- doubled levels below the root of each tree; the few-time tree has none -/
abbrev nd : Nat → Nat := htDbl
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 6 + if l = 0 ∨ l = 2 then 1 else 0) + prf (N l) + (N l - 2) + (2^(nd l + 1) - 2)
def keygen : Nat := tree 3 + 1
/-- z^n ≤ sn/10^12 * 2^ip with grid 2^-14: keygen-1, few-time (16/32/64), trees 0..2, opening of layer 3, caps, siblings -/
def ws : List (Nat × Nat × Nat × Nat) := [(394594, 1, 11237, 1608651765248), (832029, 3, 9089, 1468912576347), (884765, 3, 12781, 1717238391632), (892957, 3, 13354, 1759375560205), (585852, 2, 8241, 1417148283416), (895468, 3, 13530, 1772524617203), (585852, 2, 8241, 1417148283416), (542, 0, 38, 1001608934114), (775405, 3, 5126, 1242173082887), (1140497, 4, 14298, 1831062028248), (1142702, 4, 14452, 1843030668684), (1685952, 7, 3327, 1151140528373), (1146, 0, 81, 1003432692304), (935, 0, 66, 1002796120741), (1146, 0, 81, 1003432692304)]
theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = [keygen - 1, FS 16 + 1, FS 32 + 1, FS 64 + 1, tree 0, tree 1, tree 2, 22*42 - 387 + 5, CR 0, CR 1, CR 2, CR 3, 21*54+7+5, 22*42+6+5, 21*54+7+5] := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def ZR : ℚ := 1 + 29613885/10^13
theorem zr_ok : let t : ℚ := 16*693147181/(3744996*10^9); 1 + t + t^2 ≤ ZR := by decide +kernel
def Sr : Nat → ℚ | 0 => (1513977161/1250000000 : ℚ) | 1 => (2537602607/2000000000 : ℚ) | 2 => (1513977161/1250000000 : ℚ) | _ => (2537602607/2000000000 : ℚ)
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) := by decide +kernel
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) := z (4+l)
def zC (l : Nat) := z (8+l)
def f (l : Nat) : ℚ := sib l * zC l * (1/2^B l + (q l / 10^7)^14)
def a0 : ℚ := (431118709/400000 : ℚ)
def b0 : ℚ := (799433/12500000000 : ℚ)
def a2 : ℚ := (408375/2 : ℚ)
def b2 : ℚ := (1665 : ℚ)
def zF : ℚ := (24715829519/2000000000 : ℚ)
theorem affine : Sr 0*zT 0*(Sr 1*zT 1*(Sr 2*zT 2*(Sr 3*zT 3))) ≤ a0 ∧
  Sr 0*zT 0*(Sr 1*zT 1*(Sr 2*zT 2*f 3 + f 2) + f 1) + f 0 ≤ b0 ∧
  zC 0*zT 0*(zC 1*zT 1*(Sr 2*zT 2*(Sr 3*zT 3))) ≤ a2 ∧
  zC 0*(zT 0*(zC 1*(zT 1*(Sr 2*zT 2*f 3 + f 2) + sib 1)) + sib 0) ≤ b2 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≤ zF := by decide +kernel
def U : List Nat := [20358072529, 20448010553, 20538746700, 20630291644, 20722656249, 20815851578, 20909888890, 21004779651, 21100535535, 21197168430, 21294690444, 21393113908, 21492451383, 21592715663, 21693919782, 21796077023, 21899200915, 22003305250, 22108404080, 22214511727, 22321642792, 22429812157, 22539034924, 22649316713, 22759325234, 22691758096, 1000000]
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6
/-- potential after `j` rejected positions; the danger term uses the largest few-time cost and the heaviest leaves -/
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + zF * (a0 + b0 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (z 3 * (a2 + b2 * Uq (j+1))))) ≤ Uq j := by decide +kernel
/-- **signing moment** -/
theorem moment : z 0 * ZR * Uq 0 ≤ 2^16 ∧ z 0 * ZR * Uq 0 ≤ (65536 : ℚ) := by decide +kernel
/-! completeness: good positions at least 13/16, rejection cap 25, 2^26 digests -/
def wt : Nat → Nat | 0 => 5360129 | 1 => 335009 | 2 => 10470 | _ => 164
theorem fresh : ∀ l < 4, (NS l^14 + (NX l - NS l)^14 * 2^B l) * Z ≤ wt l * (2^B l * NS l^14) := by decide +kernel
def Nc : Nat → Nat → Nat | 0, _ => 1 | n+1, j => (25*36 + wt 0 + wt 2 + wt 3 + 512*36*j) * Nc n j + wt 1 * Nc n (j+1)
/-- a layer loses at most 1/32 of its leaves; heaviest leaves 6·423/Z3 and 6·960/Z1 times the average -/
theorem goodpos : (2/32*(6*423/Z3) + 2/32*(6*423/Z3)*(6*960/Z1) : ℚ) ≤ 3/16 ∧ 299 ≤ (33-7)*(423/32) := by decide +kernel
theorem rejcap : Nc 26 0 * 2^402 ≤ (Z - 3*Z/16)^26 ∧ Nc 26 0 * 2^483 ≤ (Z - 3*Z/16)^26 := by decide +kernel
theorem fuel : (400:ℚ) ≤ 2^26 * (13/16) * acc := by decide +kernel
/-- **wire**: 2^5 top chain bits, 9 salt bits, guard 155, 132 chains, 6 single and 30 doubled nodes, counters, carried digits -/
theorem wire : (133+36)*15 + 65 + 27 + 162 = 2789 ∧ 2^5 * 2^8 * 155 * A^132 * A^2 * 70^34 * (CR 0 * CR 1 * CR 2 * CR 3) * 20*78*129*78*129 ≤ 2^(8*162) := by decide +kernel
theorem his : (70*2^120 + 2*T_MSG - 1)/(2*T_MSG) ≤ 20*2^104 ∧ ∀ l < 4, ((if l = 0 ∨ l = 2 then 70 else A)*2^120 + CT l - 1)/CT l ≤ (if l = 0 ∨ l = 2 then 78 else 129)*2^104 := by decide +kernel
theorem verify : 2 + (40 + 37 + 12*36 + 47) + 4 + (9+10+9+9) + 4*6 + 2 + (V 0+V 1+V 2+V 3) + (nd 0+nd 1+nd 2+nd 3) + 1 = 2287 ∧ 2287 * 5024 ≤ 4121 * 2789 := by decide
theorem keygen_ok : keygen = 394595 ∧ keygen ≤ BUDGET_KEYGEN := by decide +kernel
/-- hash sites against `c`: guard step 1, doubled node, counter hit, prime-field start (p = 140*2^121 - 89) -/
def c : ℚ := (2^59+140)/(140*2^179)
theorem charges : (1:ℚ)/(155*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ (1:ℚ)/(2*70*2^120) + 1/2^184 ≤ c ∧ (KH:ℚ)/2^144 ≤ c ∧ (1:ℚ)/(140*2^121-89) + 1/(140*2^121) + 1/2^184 ≤ c := by decide +kernel
/-! key tails, B = 19/23/28/34 -/
def n0 : Nat := 423*512*960*512
def k0 : Nat := failStrong 0
theorem tail0 : 3*n0*10000 ≤ 9978*k0*2^19 ∧ 9978^320*2 ≤ 10000^320 ∧ 164 ≤ k0/320 := by decide +kernel
theorem tail1 : (423*512*960)^83*2^28 ≤ Nat.factorial 83 * 2^(23*83) ∧ (423*512*960)^145*2^164 ≤ Nat.factorial 145 * 2^(23*145) := by decide +kernel
theorem tail2 : (423*512)^3*2^33 ≤ Nat.factorial 3 * 2^(28*3) ∧ (423*512)^13*2^164 ≤ Nat.factorial 13 * 2^(28*13) := by decide +kernel
theorem tail3 : (423 : ℚ) * (1/2^34 + (q 3/10^7)^14) ≤ 27/32/2^25 ∧ (Nat.choose 423 6 : ℚ) * (1/2^34 + (q 3/10^7)^14)^6 ≤ 1/2^161 := by decide +kernel
/-- surviving weight: strong tier `Zm`, weak tier `Zw` (heaviest possible leaves lost) -/
def Zm : Nat := Z - (36*(k0-1) + 512*36*(failStrong 1-1) + 512*Z1*6*(failStrong 2-1))
def Zw : Nat := Z - (36*(k0-1) + 512*36*(failWeak 1-1) + 512*Z1*6*(failWeak 2-1) + 2^18*Z1*6*(failWeak 3-1))
theorem tails : 2/2^164 + 2/2^28 + 2/2^33 + 27/32/2^25 ≤ (1/2^24 : ℚ) ∧ 3*(2/2^164) + 1/2^161 ≤ (1/2^160 : ℚ) ∧ (1 - (Zm:ℚ)/Z) ≤ 3/10^5 := by decide +kernel
/-! security -/
def LD : Nat := 2^40 + 2^32 + 2^20 + 2^19
theorem chernoff : ((2:ℚ)^20 - (2^32 + 2^20 + 2^19 + 1) * (1/4096 - (1/4096)^2/2)) ≤ -255 ∧ (2:ℚ)^32/4096 = 2^20 := by norm_num
/-- upper bounds of e^-x (over 2^160) for x = (LD-128)*slot/Y, Y = Z, Zm, Zw, with x rounded down to 2^-80 -/
def ex : List (Nat × Nat) := [(11871024102656936475681041, 79479092128209829330250319940346830348247265), (11871249562379160840042990, 79464270984591448822767450353919761870569481), (12035723157070107761342740, 69356379348880616813557749828350366154283760), (14245228923188323770817249, 11151765176839528487057630927163015241798664), (14245499474854993008051588, 11149269745753650323770792761542980999569331), (14442867788484129313611288, 9469866022632627577436916003189862196404806), (17094274707825988524980699, 1056458587911366254130768630963040746382973), (17094599369825991609661905, 1056174909706566844652780824434646384167253), (17331441346180955176333545, 868265890890302787153427440866979960669456)]
def Y : Nat → Nat | 0 => Z | 1 => Zm | _ => Zw
def expsum (X : Nat) : Nat := (List.range 90).foldl (fun s k => s + X^k * (Nat.factorial 89 / Nat.factorial k) * 2^(80*(89-k))) 0
theorem ex_ok : ∀ k < 3, ∀ y < 3, let x := ex.getD (3*k+y) (0,0); x.1 * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ x.2 * expsum x.1 := by decide +kernel
/-- no integer between the two ends of the load interval, so the binomial mass is largest at an end -/
theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm := by decide +kernel
def cdv (a b : Nat) : Nat := (a + b - 1)/b
def pe (y k j : Nat) : Nat := cdv ((LD*slot k)^j * (ex.getD (3*k+y) (0,0)).2) (Nat.factorial j * Y y^j * 2^40)
/-- load weights over 2^120 -/
def pw (k j : Nat) : Nat := max (pe 0 k j) (pe 1 k j)
def sm (n : Nat) (g : Nat → Nat) : Nat := (List.range n).foldl (fun s i => s + g i) 0
def sh (y k : Nat) : ℚ := (npos k * slot k : Nat) / (Y y : ℚ)
def s3 (g : Nat → ℚ) : ℚ := g 0 + g 1 + g 2
def far (p : Nat → Nat → Nat) (g : Nat → Nat) (k : Nat) : Nat := sm 16 (fun i => p k (65+i))*at2 Mf k 0*g 80 + sm 16 (fun i => p k (81+i))*at2 Mf k 1*g 96 + sm 32 (fun i => p k (97+i))*at2 Mf k 2*g 128
def last (y : Nat) : ℚ := (LD*36 : Nat)^129 / ((Nat.factorial 129 * Y y^129 : Nat) : ℚ)
def muLo : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => pw k (i+1) * at2 Mt k (i+1) : Nat) / 2^320
def muHi : ℚ := s3 (fun k => sh 1 k * ((sm 36 fun i => pw k (i+29) * at2 Mt k (i+29)) + far pw (fun _ => 1) k : Nat) / 2^320) + last 1
/-- `Pt` with 0.1% more room at load 2, where the proved bound is 0.04% above the literal. -/
def Pu : List (List Nat) := Pt.map fun r => r.set 2 (r.getD 2 0 * 1001 / 1000)
def off : ℚ := s3 fun k => sh 1 k * (slot k/Zm) * (sm 28 fun i => pw k (i+1) * at2 Pu k (i+1) : Nat) / 2^440 / (own k * 2^44)
/-- `D = c - a*mu + shift`, per-class price of a light path (over 2^8) -/
def D : ℚ := (57/100 : ℚ)/2^127
def kap : Nat → Nat | 0 => 5183359639 | 1 => 3110015784 | _ => 1866009470
theorem price : ∀ k < 3, acc * (slot k/Zm) / (own k * 2^44) ≤ kap k/2^8 * (4*D) := by decide +kernel
def path : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => pw k (i+1) * (at2 Hc k (i+1) * 2^33 + kap k * at2 Lc k (i+1)) : Nat) / 2^293
def shift : ℚ := acc*muLo - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
/-- four full groups in one round, per position: paper bound (2^-142.0, 2^-132.9, 2^-123.9), not computed here; enters `m2` with coverage^2 at most 1/32 -/
def f4 : Nat → ℚ | 0 => 1/2^141 | 1 => 1/2^132 | _ => 13/12/2^124
/-- second moment of the coverage, with the share of usable owner paths -/
def fr (j : Nat) : Nat := min (2^45) (j*(j + 8*(j/8))^4)
def m2 (y : Nat) (p : Nat → Nat → Nat) (mt : ℚ) : ℚ := mt^2*(1+1/10^6) + last y + s3 (fun k => sh y k * (slot k/Y y) * f4 k / 32) + s3 fun k => sh y k * (slot k/Y y) * ((sm 64 fun i => p k (i+1) * at2 Mt k (i+1) * fr (i+1)) + far p fr k : Nat) / 2^365
/-- half-known root on the 64-owner route (direct union bound, 2^-19 for the indirect ways, 2^-40 for whole roots) -/
def half : ℚ := c*((npos 2 * 128 : Nat) * ((LD*36 : Nat)/(Zm*1024 : ℚ))^8 + 1/2^19)/2 + c/2^40
/-- firewall: allowance from a paper proof, not computed here -/
def fire : ℚ := 1/10^4/2^127
def sl : ℚ := 2/2^367 + 3/2^160 + 1/2^145
def perQ : ℚ := 1/(2^127*(1+5/2^24))
theorem security_main : 0 ≤ shift ∧ Bs ≤ (99868/100000 : ℚ)/2^127 := by decide +kernel
/-- **security**: both query ranges, two-tier factor, all small terms -/
theorem security : Bs + half + fire + 1/2^45*(2/2^95) + (2^45*m2 1 pw (muLo+muHi) + sl)/(keygen/6 : Nat) ≤ (49971/50000 : ℚ)*perQ ∧
  Bs + half + fire + 1/2^102*(1/2^95 + 2^127/(2^95)^2) + (2^102*m2 1 pw (muLo+muHi) + sl)/2^95 ≤ (49971/50000 : ℚ)*perQ ∧ (49971/50000 : ℚ)*perQ ≤ perQ := by decide +kernel
def mw : ℚ := s3 (fun k => sh 2 k * ((sm 64 fun i => max (pe 0 k (i+1)) (pe 2 k (i+1)) * at2 Mt k (i+1)) + far (pe 2) (fun _ => 1) k : Nat) / 2^320) + last 2
/-- weak tier: at most 5 times the strong value (integer loads inside the wider interval: factor 2 taken) -/
theorem weak : c + acc*(2*mw) ≤ 5*c ∧ m2 2 (fun k j => 2*max (pe 0 k j) (pe 2 k j)) (2*mw) ≤ 5*m2 1 pw (muLo+muHi) := by decide +kernel
end ShrincsGolfCandidate.S2795.Sheet
