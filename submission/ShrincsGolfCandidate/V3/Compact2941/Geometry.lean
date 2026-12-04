import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace ShrincsGolfCandidate.V3.Compact2941.Numerics

set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000

def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

def scale : Nat := 2 ^ 640

def powUp (x n : Nat) : Nat → Nat
  | 0 => scale
  | fuel + 1 =>
    let half := powUp x (n / 2) fuel
    let sq := ceilDiv (half * half) scale
    if n % 2 = 0 then sq else ceilDiv (sq * x) scale

def roundedBad (a b : Nat) : Nat := ceilDiv (scale * (b-a)) b
def p0Num : Nat := 1679430242969114092747979846264415
def p0Den : Nat := 170141183460469231731687303715884105728
def p1Num : Nat := 3913020121831076309430509472098465
def p1Den : Nat := 170141183460469231731687303715884105728
def p2Num : Nat := 3419147681668773387930855923318885
def p2Den : Nat := 170141183460469231731687303715884105728
def p3Num : Nat := 2888703734414204258695085754475697
def p3Den : Nat := 170141183460469231731687303715884105728
def p4Num : Nat := 4752035700312141406298450859711785
def p4Den : Nat := 170141183460469231731687303715884105728
private theorem div_le_ceilDiv (n d : Nat) (hd : 0 < d) : (n : ℚ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast (show n ≤ ceilDiv n d * d by
    have h := Nat.mod_add_div (n + d - 1) d
    have hr := Nat.mod_lt (n + d - 1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega)

private theorem scale_pos : (0 : ℚ) < scale := by norm_num [scale]

private theorem mul_rounds_up (a b : Nat) :
    ((a : ℚ) / scale) * ((b : ℚ) / scale) ≤ (ceilDiv (a*b) scale : ℚ) / scale := by
  have h := div_le_ceilDiv (a*b) scale (by decide)
  have he : ((a : ℚ) / scale) * ((b : ℚ) / scale) = (((a*b : Nat) : ℚ) / scale) / scale := by
    push_cast
    ring
  rw [he]
  exact div_le_div_of_nonneg_right h scale_pos.le

theorem bad_rounds_up (a b : Nat) (ha : a ≤ b) (hb : 0 < b) :
    1 - (a : ℚ)/b ≤ (roundedBad a b : ℚ) / scale := by
  apply (le_div_iff₀ scale_pos).mpr
  have he := div_le_ceilDiv (scale*(b-a)) b hb
  unfold roundedBad
  calc
    (1 - (a : ℚ)/b) * (scale : ℚ) = ((scale*(b-a) : Nat) : ℚ)/b := by
      have nz : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
      push_cast [Nat.cast_sub ha] <;> field_simp [nz] <;> ring
    _ ≤ _ := he

theorem pow_rounds_up (x n fuel : Nat) (hx : x ≤ scale) :
    ((x : ℚ) / scale)^n ≤ (powUp x n fuel : ℚ) / scale := by
  induction fuel generalizing n with
  | zero =>
    rw [powUp,div_self scale_pos.ne']
    apply pow_le_one₀ (by positivity)
    apply (div_le_one scale_pos).mpr
    exact_mod_cast hx
  | succ k ih =>
    let half := powUp x (n/2) k
    let sq := ceilDiv (half*half) scale
    have hh : ((x : ℚ)/scale)^(n/2) ≤ (half : ℚ)/scale := ih _
    have hs : ((x : ℚ)/scale)^(n/2+n/2) ≤ (sq : ℚ)/scale := by
      rw [pow_add]
      exact (mul_le_mul hh hh (by positivity) (by positivity)).trans (mul_rounds_up half half)
    by_cases even : n%2=0
    · simp only [powUp,if_pos even]
      conv_lhs => rw [show n=n/2+n/2 by omega]
      exact hs
    · simp only [powUp,if_neg even]
      conv_lhs => rw [show n=(n/2+n/2)+1 by omega]
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (mul_rounds_up sq x)

theorem halfPowers :
    56^11 < 2^64 ∧ 45^11 < 2^64 ∧ 68^10 < 2^64 ∧ 46^11 < 2^64 := by decide +kernel

theorem rankSpace :
    140 + 21 + 4*8 + 39 = 29*8 ∧
    25*28*34*41*(Nat.choose 58 4) = 414002666000 ∧
    414002666000 < 2^39 ∧ (16*2^21 : Nat) ≤ 2^25 := by decide +kernel

theorem budgets :
    512*(21*56+7)-1 + (1024*(22*45+7)-1) + (512*(20*68+7)-1) +
      (384*(22*46+7)-1) + 702752 = 3420572 ∧
    384*(22*46+7)-1 = 391295 ∧ 391295 ≤ 395263 ∧
    2343+15+15+15+15+7 = 2410 ∧ 5024*2410 ≤ 4121*2939 := by decide +kernel

def blockMiss : Nat := (powUp (roundedBad p1Num p1Den) (16*256*25) 30) ⊔ (powUp (roundedBad p2Num p2Den) (16*256*28) 30) ⊔ (powUp (roundedBad p3Num p3Den) (16*256*34) 30) ⊔ (powUp (roundedBad p4Num p4Den) (8*256*41) 30)

theorem highSum : Nat.choose 58 3 * blockMiss ^ 55 * 2 ^ (37+130) ≤ scale ^ 55 := by decide +kernel

theorem messageCap : powUp (roundedBad p0Num p0Den) (16*2^21) 30 * 2^(256+190) ≤ scale := by decide +kernel

theorem exhaustion1 : powUp (roundedBad p1Num p1Den) (16*(2^23/16)) 30 * 2^(37+160) ≤ scale := by decide +kernel

theorem exhaustion2 : powUp (roundedBad p2Num p2Den) (16*(2^23/16)) 30 * 2^(28+160) ≤ scale := by decide +kernel

theorem exhaustion3 : powUp (roundedBad p3Num p3Den) (16*(2^23/16)) 30 * 2^(18+160) ≤ scale := by decide +kernel

theorem exhaustion4 : powUp (roundedBad p4Num p4Den) (8*(2^22/8)) 30 * 2^(9+160) ≤ scale := by decide +kernel

theorem acceptLower : 9870*p0Den ≤ 10^9*p0Num ∧
    22998*p1Den ≤ 10^9*p1Num ∧
    20095*p2Den ≤ 10^9*p2Num ∧
    16978*p3Den ≤ 10^9*p3Num ∧
    27929*p4Den ≤ 10^9*p4Num := by decide +kernel

def oneStep := (100000296145 / 100000000000 : ℚ)

theorem geometricCaps : oneStep * (1 + (1 - (9870/10^9 : ℚ)) * (428663/10^6)) ≤ 1 + 428663/10^6 ∧
  oneStep * (1 + (1 - (22998/10^9 : ℚ)) * (147802/10^6)) ≤ 1 + 147802/10^6 ∧
  oneStep * (1 + (1 - (20095/10^9 : ℚ)) * (172845/10^6)) ≤ 1 + 172845/10^6 ∧
  oneStep * (1 + (1 - (16978/10^9 : ℚ)) * (211282/10^6)) ≤ 1 + 211282/10^6 ∧
  oneStep * (1 + (1 - (27929/10^9 : ℚ)) * (118612/10^6)) ≤ 1 + 118612/10^6 := by decide +kernel

theorem joinedCaps : (1 + (428663/10^6 : ℚ)) * (1 + (147802/10^6 : ℚ)) * (1 + (172845/10^6 : ℚ)) * (1 + (211282/10^6 : ℚ)) * (1 + (118612/10^6 : ℚ)) * 2^14 * (153044/100000 : ℚ) ≤ 2^16 := by decide +kernel

end ShrincsGolfCandidate.V3.Compact2941.Numerics
