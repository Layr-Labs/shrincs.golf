import ShrincsGolfCandidate.Caps2833.WirePackAcc

set_option Elab.async false
namespace F5Caps2833.Wire.Limbs
open F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 24000
attribute [local irreducible] pack buildBank little volume

private theorem tail_radices : ∀r : Bool, ∀i : Fin 38, 0<tailRad r i.val ∧ tailRad r i.val≤B := by
  decide +kernel

theorem tail_bank {r : Bool} {m : Material} (h : Valid r m) :
    let b:=buildBank (tailRad r) (tailValue r m) 38
    little b = plane r m 9 ∧ b.length≤19 ∧ minimal b := by
  dsimp only
  have bounds : ∀j<38, 0<tailRad r j ∧ tailRad r j≤B ∧ tailValue r m j<tailRad r j := by
    intro j hj
    have H:=tail_radices r ⟨j,hj⟩
    exact ⟨H.1,H.2,tail_bound h j hj⟩
  exact ⟨bank_value _ _ _,bank_space _ _ _ bounds (tail_volume r),(bank_canonical _ _ _ bounds).1⟩

theorem volume_tail_le (rad : Nat → Nat) (n k : Nat) (len : k≤n)
    (pos : ∀ i<n,0<rad i) :
    volume (fun j=>rad (k+j)) (n-k)≤volume rad n := by
  induction k generalizing n rad with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have rest:=ih (fun j=>rad (j+1)) n (by omega) (fun j hj=>pos (j+1) (by omega))
      have functions : (fun j=>rad (k+1+j))=(fun j=>rad ((k+j)+1)) := by
        funext j;congr 1;omega
      rw [functions,Nat.succ_sub_succ_eq_sub]
      exact rest.trans (by
        rw [volume]
        have positive:=pos 0 (by omega)
        simpa using Nat.mul_le_mul_right (volume (fun j=>rad (j+1)) n) positive)

theorem partial_bank_space (rad dig : Nat → Nat) (n k : Nat) (len : k≤n)
    (bounds : ∀j<n, 0<rad j ∧ rad j≤B ∧ dig j<rad j) (vol : volume rad n≤2^587) :
    (buildBank (fun j=>rad (k+j)) (fun j=>dig (k+j)) (n-k)).length≤19 := by
  exact bank_space _ _ _ (fun j hj=>bounds (k+j) (by omega))
    ((volume_tail_le rad n k len (fun j hj=>(bounds j hj).1)).trans vol)

theorem machine_product {r x carry : Nat} (radix : r≤B) (small : x<B) (input : carry<r) :
    let v := BitVec.ofNat 64 x * BitVec.ofNat 64 r + BitVec.ofNat 64 carry
    (v.truncate 32).toNat=(x*r+carry)%B ∧ (v >>> 32).toNat=(x*r+carry)/B := by
  dsimp only
  have room := (append_room radix small input).1
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room,Nat.shiftRight_eq_div_pow]
  constructor <;> first | trivial | rfl
#print axioms tail_bank
#print axioms partial_bank_space
#print axioms machine_product
end F5Caps2833.Wire.Limbs
