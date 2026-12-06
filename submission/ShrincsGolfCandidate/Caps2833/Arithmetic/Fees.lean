import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Factorial.Basic

set_option Elab.async false

section
namespace F5Caps2833.Fees
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000
abbrev radix : Nat := 36079
def groupLoss (h g : Nat) : ℚ := ((2^h % radix^g : Nat):ℚ)/2^h
abbrev N : Nat := 170724950016
def allGroups := (N*123+12:Nat)*groupLoss 8192 512+groupLoss 1024 44+groupLoss 4864 296
def merkle : ℚ := (((2^128+radix-1)/radix:Nat):ℚ)/2^240
def seed : ℚ := 1/(2*radix*2^112)
def salt : ℚ := ((77263592389376864455554887443694259493:ℚ)/28948022309329048855892746252171976963317496166410141009864396001978282409984)
def occupancy : ℚ := ((5181357964356257233160549367245974599340883738559981785074392628107149312:ℚ)/8124356805236887694786615441766619682619301380772047052992530222495845)
def parentFee : ℚ := (2*2^128-45)/(5*2^256)
theorem private_charge : seed+merkle/2 ≤ merkle ∧ 2*salt ≤ merkle := by decide +kernel
theorem fee : merkle+merkle^2+parentFee*occupancy/1390+allGroups < (1:ℚ)/2^127 := by decide +kernel
def retry : ℚ := 1/2^356
def negBin : ℚ := (1+186+186*185/2+186*185*184/6)/2^186
theorem all_messages : retry + N*negBin + allGroups < (1:ℚ)/2^128 := by decide +kernel
#print axioms private_charge
#print axioms fee
#print axioms all_messages
end F5Caps2833.Fees
end

section

namespace F5Caps2833.MomentArithmetic
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def logUpper : ℚ := 6931471808/10000000000
def R : ℚ := 1/(1-logUpper*16/3744996)
def geom (p : ℚ) : ℚ := R*p/(1-R*(1-p))
def expUpper (x : ℚ) : ℚ :=
  ((List.range 10).map (fun i => x^i / (Nat.factorial i : ℚ))).sum + x^10/(Nat.factorial 10 : ℚ)/(1-x/11)
def det (fixed : Nat) : ℚ :=
  let k := 16*fixed/3744996
  (2:ℚ)^k * expUpper ((((16*fixed:Nat):ℚ)/3744996-k)*logUpper)
def hit : ℚ := (31*2367+97*1484)/(128*2^27)
def unit : ℚ := ((2^128 / 36079:Nat):ℚ)/2^240
def bounded (fixed : Nat) (counts : List Nat) : ℚ := det fixed * geom hit * (counts.map (fun (N : Nat) => geom (unit*(N:ℚ)))).prod
def moment := ((73377:ℚ)/217325) * bounded 3483470 [4708368718770033967667469472429254, 4324107740631707942401869142561158, 3504347682330904390901184007561194, 3504347682330904390901184007561194] + ((143948:ℚ)/217325) * bounded 3415906 [3646688659466712044662154897644370, 4064421039921872526461796897406893, 3353904537035030488315156156277422, 3814411267210776329190458860606108]
theorem exact_hit : hit = ((217325:ℚ)/17179869184) := by decide +kernel
theorem rational_ceiling : 65402 < moment ∧ moment ≤ 65403 := by decide +kernel
#print axioms rational_ceiling
end F5Caps2833.MomentArithmetic
end
