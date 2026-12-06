import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false
set_option maxHeartbeats 1400000
abbrev lane (u:BitVec 256) (i:Nat) := u.extractLsb' (64*i) 64
def tailOf (u:BitVec 256) := lanes (lane u 1) (lane u 2) (lane u 3)
def typed (r:Bool) (x:BitVec 256) := splitTail r (tailOf x)
private theorem width_append {k:Nat} (x:BitVec 1) (y:BitVec k) :
 (x ++ y).toNat=y.toNat+x.toNat*2^k := by
 let t:=x ++ y
 have h:t.toNat/2^k<2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    (by simpa only [Nat.pow_add,Nat.pow_one] using t.isLt)
 have lo : (t.extractLsb' 0 k).toNat=y.toNat := congrArg BitVec.toNat BitVec.extractLsb'_append_eq_right
 have hi : (t.extractLsb' k 1).toNat=x.toNat := congrArg BitVec.toNat BitVec.extractLsb'_append_eq_left
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one,Nat.pow_one,Nat.mod_eq_of_lt h] at lo hi
 change t.toNat=_
 rw [←lo,←hi,Nat.mul_comm _ (2^k)]
 exact (Nat.mod_add_div t.toNat (2^k)).symm

theorem typed_owner (r:Bool) (u:BitVec 256) :
 (typed r u).1.toNat=field (word64 u 1) 47 (3+r.toNat) := by
 rw [typed,tailOf,owner_lanes]
 rfl
theorem typed_edge (r:Bool) (u:BitVec 256) (j:Fin 12) :
 ((typed r u).2.1 j).toNat=field (word64 u 1) (4*j.val) (if j.val=11 then 3 else 4) := by
 rw [typed,tailOf,edge_lanes]
 rfl
theorem typed_rank (r:Bool) (u:BitVec 256) (j:Fin 12) :
 ((typed r u).2.2.1 j).toNat=
 field (word64 u (rankLane j.val)) (rankOffset j.val) (rankBits j.val)+
 (field (word64 u 1 >>> (47+(3+r.toNat))) j.val 1)*2^(rankBits j.val) := by
 rw [typed,tailOf,rank_lanes,width_append]
 change ((if j.val=5 ∨ 8≤j.val then lane u 3 else lane u 2).extractLsb' _ _).toNat + _ = _
 unfold rankLane
 split <;> simp only [BitVec.extractLsb'_toNat,field,word64,lane,ownerWidth,Nat.shiftRight_add,rOff,rankOffset,rBits,rankBits]

theorem decode_tape {u:BitVec 256} {d:Decoded} (hit:decode u=some d) :
  d.owner=(typed d.route u).1.toNat ∧
  (∀j,d.leaves j=((typed d.route u).2.1 j).toNat) ∧
  (∀j,d.ranks j=((typed d.route u).2.2.1 j).toNat) ∧
  ∀j k,d.digits j k=Rows.digit d.route j.val ((typed d.route u).2.2.1 j).toNat k := by
  unfold decode at hit
  dsimp only [Id.run] at hit
  split at hit
  · contradiction
  · cases hit
    exact ⟨(typed_owner _ _).symm,fun j=>(typed_edge _ _ j).symm,
      fun j=>(typed_rank _ _ j).symm,fun j k=>congrArg (fun rk=>Rows.digit _ j.val rk k) (typed_rank _ _ j).symm⟩
#print axioms decode_tape
end F5Caps2833.Occupancy.Tape
