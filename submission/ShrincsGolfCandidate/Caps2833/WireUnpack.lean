import ShrincsGolfCandidate.Caps2833.WireFields

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000

theorem digit_formula (rad : Nat → Nat) (v i : Nat) :
    digit rad v i=v/volume rad i%rad i := by
  induction i generalizing rad v with
  | zero => simp [digit,volume]
  | succ i ih =>
    rw [digit,ih,volume,Nat.div_div_eq_div_mul]

theorem pack_digits (rad : Nat → Nat) (n v : Nat) (hv : v<volume rad n) :
    pack rad (digit rad v) n=v := by
  induction n generalizing rad v with
  | zero =>
    simp only [volume] at hv; simp [pack, show v=0 by omega]
  | succ n ih =>
    have h : 0<rad 0 := by
      by_contra! h
      rw [volume,show rad 0=0 by omega,Nat.zero_mul] at hv; omega
    have q : v/rad 0<volume (fun i=>rad (i+1)) n :=
      (Nat.div_lt_iff_lt_mul h).2 (by simpa only [volume,Nat.mul_comm] using hv)
    change v%rad 0 + rad 0 * pack (fun i=>rad (i+1)) (digit (fun i=>rad (i+1)) (v/rad 0)) n=v
    rw [ih _ _ q,Nat.mod_add_div]

theorem field_offset (r : Raw) (i : Nat) : readPlane r i=r.toNat/volume widths i%widths i :=
  digit_formula _ _ _

theorem physical_salt_formula (r : Raw) :
    readSalt (readPlane r)=
      r.toNat/2^19648%2^112 + 2^112*(r.toNat/2^19896%2+
        2*(r.toNat/2^19897%2^545%36079)) := by
  have v2 : volume widths 2=2^19648 := by decide +kernel
  have v4 : volume widths 4=2^19896 := by decide +kernel
  have v5 : volume widths 5=2^19897 := by decide +kernel
  unfold readSalt
  rw [field_offset r 2, field_offset r 4,field_offset r 5,v2,v4,v5]
  rfl
#print axioms pack_digits
#print axioms physical_salt_formula
end F5Caps2833.Wire
