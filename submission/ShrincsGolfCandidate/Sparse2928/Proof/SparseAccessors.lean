import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace ShrincsGolfCandidate.Sparse2928.DigestGate
set_option maxRecDepth 12000

def atIndex (i : Fin (radix layout)) : Coordinates := coordinates ((little layout).symm i)

theorem read_value {x : BitVec 256} {c : Coordinates} (h : read x = some c) :
    c=atIndex ⟨x.toNat % radix layout,Nat.mod_lt _ (by decide)⟩ := by
  unfold read decode at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem width_mod (x m a b : Nat) (h : a*b∣m) : (x%m/a)%b=x/a%b := by
  rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x h, Nat.mod_mul_right_div_self]

theorem index_position (i : Fin (radix layout)) : (atIndex i).1.val=i.val%2^36 := rfl

theorem index_owner (i : Fin (radix layout)) :
    (atIndex i).2.1.1.val*16+(atIndex i).2.1.2.val=i.val/2^36%64 := by
  exact Nat.div_add_mod' (i.val/2^36%64) 16

theorem index_middle_edge (i : Fin (radix layout)) (j : Fin 10) :
    ((atIndex i).2.2.1 j).val=i.val/(2^42*16^j.val)%16 := by
  fin_cases j
  · change (i.val/68719476736/64)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16)%16=_
    simp only [Nat.div_div_eq_div_mul]
    rfl

theorem index_middle_rank (i : Fin (radix layout)) (j : Fin 10) :
    ((atIndex i).2.2.2.2.1 j).val=i.val/(2^85*1190^j.val)%1190 := by
  fin_cases j
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl
  · change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190/1190/1190/1190/1190)%1190=_
    simp only [Nat.div_div_eq_div_mul]
    rfl

theorem index_end_edge (i : Fin (radix layout)) :
    (atIndex i).2.2.2.1.val=i.val/(2^82)%8 := by
  change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16)%8=_
  simp only [Nat.div_div_eq_div_mul]
  rfl

theorem index_end_rank (i : Fin (radix layout)) :
    (atIndex i).2.2.2.2.2.val=i.val/(2^85*1190^10)%442 := by
  change (i.val/68719476736/64/16/16/16/16/16/16/16/16/16/16/8/1190/1190/1190/1190/1190/1190/1190/1190/1190/1190)%442=_
  simp only [Nat.div_div_eq_div_mul]
  rfl

theorem position_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) : c.1.val=x.toNat%2^36 := by
  rw [read_value h,index_position]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem owner_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) :
    c.2.1.1.val*16+c.2.1.2.val=x.toNat/2^36%64 := by
  rw [read_value h,index_owner]
  exact width_mod _ _ _ _ (by decide)

theorem middle_edge_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) (j : Fin 10) :
    (c.2.2.1 j).val=x.toNat/(2^42*16^j.val)%16 := by
  rw [read_value h,index_middle_edge]
  apply width_mod
  fin_cases j <;> decide

theorem middle_rank_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) (j : Fin 10) :
    (c.2.2.2.2.1 j).val=x.toNat/(2^85*1190^j.val)%1190 := by
  rw [read_value h,index_middle_rank]
  apply width_mod
  fin_cases j <;> decide

theorem end_edge_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) :
    c.2.2.2.1.val=x.toNat/(2^82)%8 := by
  rw [read_value h,index_end_edge]
  apply width_mod
  decide

theorem end_rank_field {x : BitVec 256} {c : Coordinates} (h : read x=some c) :
    c.2.2.2.2.2.val=x.toNat/(2^85*1190^10)%442 := by
  rw [read_value h,index_end_rank]
  apply width_mod
  decide

end ShrincsGolfCandidate.Sparse2928.DigestGate
#print axioms ShrincsGolfCandidate.Sparse2928.DigestGate.middle_rank_field
