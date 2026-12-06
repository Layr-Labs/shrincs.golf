import ShrincsGolfCandidate.Caps2833.WirePackAccLimits

set_option Elab.async false
namespace F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 400000

def lane (n i : Nat) := (n / B^i) % B
def carry (n r d i : Nat) := (n % B^i*r+d)/B^i

/-- Decomposition into lower bits, one limb, and the still-higher limbs. -/
private theorem pieces (n a : Nat) (p : 0<a) :
    n%(a*B)=n%a+a*(n/a%B) := by
  let l:=n%a
  let x:=n/a%B
  let t:=n/a/B
  have E : n=l+a*x+(a*B)*t := by
    have H:=Nat.mod_add_div n a
    have J:=Nat.mod_add_div (n/a) B
    calc n = l+a*(n/a) := H.symm
         _ = l+a*(x+B*t) := by rw [←J]
         _ = _ := by ring
  have L : l<a := Nat.mod_lt _ p
  have X : x<B := Nat.mod_lt _ (by decide)
  have size := Nat.mul_le_mul_left a X
  rw [Nat.mul_succ] at size
  have room : l+a*x<a*B := by omega
  calc n % (a*B) = (l+a*x+(a*B)*t)%(a*B) := congrArg (·%(a*B)) E
       _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt room]

theorem carry_start (n r d : Nat) : carry n r d 0=d := by simp [carry, Nat.mod_one]

theorem carry_lt (n r d i : Nat) (digit : d<r) : carry n r d i<r := by
  have A : 0<B^i := Nat.pow_pos (by decide : 0<B)
  apply (Nat.div_lt_iff_lt_mul A).mpr
  have lo := Nat.mod_lt n A
  have H := Nat.mul_le_mul_right r lo
  rw [Nat.succ_mul,Nat.mul_comm (B^i) r] at H
  omega

theorem carry_step (n r d i : Nat) :
    let z:=lane n i*r+carry n r d i
    z%B=lane (n*r+d) i ∧ z/B=carry n r d (i+1) := by
  let a:=B^i
  let l:=n%a
  let x:=n/a%B
  let t:=n/a/B
  have A : 0<a := Nat.pow_pos (by decide : 0<B)
  have E : n=l+a*(n/a) := (Nat.mod_add_div n a).symm
  have F : n/a=x+B*t := (Nat.mod_add_div (n/a) B).symm
  have value : n*r+d=(l*r+d)+a*((n/a)*r) := by
    calc n*r+d=(l+a*(n/a))*r+d := congrArg (fun v=>v*r+d) E
         _ = _ := by ring
  have div : (n*r+d)/a=(l*r+d)/a+(n/a)*r := by rw [value,Nat.add_mul_div_left _ _ A]
  change ((x*r+(l*r+d)/a)%B=(n*r+d)/a%B) ∧ (x*r+(l*r+d)/a)/B=_
  constructor
  · rw [div,F]
    have eq : (l*r+d)/a+(x+B*t)*r=(x*r+(l*r+d)/a)+B*(t*r) := by ring
    rw [eq,Nat.add_mul_mod_self_left]
  · change _=(n%B^(i+1)*r+d)/B^(i+1)
    rw [pow_succ]
    change _=(n%(a*B)*r+d)/(a*B)
    rw [pieces _ _ A]
    have eq : (n%a+a*(n/a%B))*r+d=(l*r+d)+a*(x*r) := by change (l+a*x)*r+d=(l*r+d)+a*(x*r);ring
    rw [eq,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ A,Nat.add_comm]
#print axioms carry_step
end F5Caps2833.Wire.Limbs
