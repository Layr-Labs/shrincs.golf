import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WireUnpack
import ShrincsGolfCandidate.Caps2833.WireAppend

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 150000

/-- The two outputs of the verifier's in-place double-radix pop at pair number `j`. -/
theorem pair_high_digits (v j : Nat) :
    let x := v / (radix*radix)^j % (radix*radix)
    x%radix=digit (fun _=>radix) v (2*j) ∧ x/radix=digit (fun _=>radix) v (2*j+1) := by
  dsimp only
  have p := Limbs.double_pop (v/(radix*radix)^j) radix (by decide)
  have exp : (radix*radix)^j=radix^(2*j) := by rw [←pow_two,←pow_mul]
  rw [digit_formula,digit_formula,volume_const,volume_const]
  exact ⟨p.1.trans (by rw [exp]),p.2.1.trans (by rw [exp,Nat.div_div_eq_div_mul,pow_succ])⟩

private theorem after_replicate (v n d : Nat) : Cost.after v (List.replicate n d)=v/d^n := by
  induction n generalizing v with
  | zero => simp [Cost.after]
  | succ n ih =>
    rw [List.replicate_succ,Cost.after,ih,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm d]

theorem exhausted_group (v : Nat) : Cost.after v Cost.groups=0 ↔ v<radix^36 := by
  have p : (radix*radix)^18=radix^36 := by rw [←pow_two,←pow_mul]
  rw [Cost.groups,after_replicate,p,Nat.div_eq_zero_iff]
  simp

theorem tail_remainder (v : Nat) : Cost.after v Cost.tail=v/radix^29 := by
  have cat (l q : List Nat) (z : Nat) : Cost.after z (l++q)=Cost.after (Cost.after z l) q := by
    induction l generalizing z with
    | nil => rfl
    | cons h t ih => exact ih (z/h)
  rw [Cost.tail,cat,after_replicate]
  change v/(radix*radix)^14/radix=v/radix^29
  rw [Nat.div_div_eq_div_mul,←pow_two,←pow_mul,←pow_succ]
#print axioms pair_high_digits
#print axioms exhausted_group
#print axioms tail_remainder
end F5Caps2833.Wire
