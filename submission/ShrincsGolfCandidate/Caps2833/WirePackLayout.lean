import ShrincsGolfCandidate.Caps2833.WireUnpack
import ShrincsGolfCandidate.Caps2833.WireLaws

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit encode

def offset : Nat → Nat
 | 0 => 0 | 1 => 19264 | 2 => 19648 | 3 => 19760 | 4 => 19896
 | i+5 => 19897+545*i

def width : Nat → Nat
 | 0 => 19264 | 1 => 384 | 2 => 112 | 3 => 136 | 4 => 1
 | 5 | 6 | 7 | 8 => 545 | _ => 587

theorem physical_layout (i : Fin 10) :
   volume widths i.val=2^(offset i.val) ∧ widths i.val=2^(width i.val) := by
   fin_cases i <;> decide +kernel

/-- All ten contiguous regions of the encoded signature, including the partly shared bytes. -/
theorem encode_slice {r : Bool} {m : Material} (h : Valid r m) (i : Fin 10) :
    (encode r m).toNat/2^(offset i.val)%2^(width i.val)=plane r m i.val := by
  obtain ⟨O,W⟩ := physical_layout i
  rw [←O,←W,←field_offset,readPlane_encode h i i.isLt]

theorem subslice (n base width shift nbits : Nat) (room : shift+nbits≤width) :
    (n/2^base%2^width)/2^shift%2^nbits=n/2^(base+shift)%2^nbits := by
  have P : 2^width=2^shift*2^(width-shift) := by rw [←pow_add];congr 1;omega
  rw [P,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : nbits≤width-shift)),
    Nat.div_div_eq_div_mul,←pow_add]

private theorem uniform_digit (rad n : Nat) (dig : Nat → Nat) (ok : ∀j<n,dig j<2^rad)
    (i : Nat) (hi : i<n) :
    pack (fun _=>2^rad) dig n/2^(rad*i)%2^rad=dig i := by
  have H := digit_pack (fun _=>2^rad) dig ok hi
  rwa [digit_formula,volume_const,←pow_mul] at H

theorem node_slice {r : Bool} {m : Material} (h : Valid r m) (i : Fin 172) :
    (encode r m).toNat/2^(112*i.val)%2^112=m.nodes i%2^112 := by
  have H := encode_slice h (0 : Fin 10)
  change (encode r m).toNat/2^0%2^19264=plane r m 0 at H
  have U := uniform_digit 112 172 (fun j=>atN m.nodes j%nodeBase)
    (fun _ _=>Nat.mod_lt _ (Nat.two_pow_pos _)) i.val i.isLt
  have R := subslice (encode r m).toNat 0 19264 (112*i.val) 112 (by have I:=i.isLt;omega)
  rw [H] at R
  rw [Nat.zero_add] at R
  exact R.symm.trans (U.trans (by rw [atN_fin]))

theorem quotient_slice {r : Bool} {m : Material} (h : Valid r m) (i : Fin 4) :
    (encode r m).toNat/2^(19264+96*i.val)%2^96=m.quotients i%2^96 := by
  have H := encode_slice h (1 : Fin 10)
  change (encode r m).toNat/2^19264%2^384=plane r m 1 at H
  have U := uniform_digit 96 4 (fun j=>atN m.quotients j%quotientBase)
    (fun _ _=>Nat.mod_lt _ (Nat.two_pow_pos _)) i.val i.isLt
  have R := subslice (encode r m).toNat 19264 384 (96*i.val) 96 (by have I:=i.isLt;omega)
  rw [H] at R
  exact R.symm.trans (U.trans (by rw [atN_fin]))

theorem node_parity {r : Bool} {m : Material} (h : Valid r m) (i : Fin 136) :
    (encode r m).toNat/2^(19760+i.val)%2=(atN m.nodes i.val/nodeBase)%2 := by
  have H := encode_slice h (3 : Fin 10)
  change (encode r m).toNat/2^19760%2^136=plane r m 3 at H
  have U := uniform_digit 1 136 (fun j=>(atN m.nodes j/nodeBase)%2)
    (fun _ _=>Nat.mod_lt _ (by decide)) i.val i.isLt
  have R := subslice (encode r m).toNat 19760 136 i.val 1 (by have I:=i.isLt;omega)
  rw [H] at R
  rw [Nat.one_mul] at U
  exact R.symm.trans U
#print axioms node_slice
#print axioms quotient_slice
#print axioms node_parity
end F5Caps2833.Wire
