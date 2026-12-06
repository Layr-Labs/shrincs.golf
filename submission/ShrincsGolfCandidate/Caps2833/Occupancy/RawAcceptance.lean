import ShrincsGolfCandidate.Caps2833.Occupancy.RawCoordinates
import ShrincsGolfCandidate.Caps2833.Occupancy.TailDecode
import ShrincsGolfCandidate.Caps2833.Semantics.Fiber
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Security.ForestReceipt

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.Caps2833.Forest F5Caps2833.Address F5Caps2833.PositionMass
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Free := (Σ p:Position,Gated p) × Fin (2^191)
def scatter (c:Free) : Scalar := (c.1.2.val.1,c.1.2.val.2.1,c.1.2.val.2.2,c.2)
def fromFree (c:Free) := rawCoordinates.symm (scatter c)
private theorem raw_lt (s:Raw) : ordinal s<170724950016 := by
   have n:=s.1.isLt;have b:=s.2.isLt
   unfold ordinal;split <;> omega
def selectedPos (s:Raw) : Position:=positionOfFlat (ordinal s) (raw_lt s)
private theorem route_pos (s:Raw) : decide (33285996544≤s.1.val) = !decide (deep (selectedPos s)) := by
  have n:=s.1.isLt;have b:=s.2.isLt;change _= !decide ((ordinal s)/536870912<124)
  unfold ordinal;split <;> rename_i hh
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)]
    rfl
  · rw [decide_eq_true (by omega),decide_eq_false (by omega)]
    rfl
private theorem gate_pos (s:Raw) : gateSize (decide (33285996544≤s.1.val))=gate (selectedPos s) := by
  rw [route_pos];unfold gateSize gate;by_cases b:deep (selectedPos s) <;> simp [b]
def eligible (z:Scalar) := z.1.val<gate (selectedPos (z.2.1,z.2.2.1))
def freeEquiv : Free ≃ {z:Scalar // eligible z} where
 toFun c:=⟨scatter c,by
   rcases c with ⟨⟨p,⟨⟨g,s⟩,hg,hp⟩⟩,lo⟩
   have h: selectedPos s=p := flat_injective ((positionOfFlat_flat _ _).trans hp)
   change g.val<gate (selectedPos s)
   exact h ▸ hg⟩
 invFun z:=⟨⟨selectedPos (z.val.2.1,z.val.2.2.1),⟨(z.val.1,z.val.2.1,z.val.2.2.1),z.property,(positionOfFlat_flat _ _).symm⟩⟩,z.val.2.2.2⟩
 left_inv c:=by
   rcases c with ⟨⟨p,⟨⟨g,s⟩,hg,hp⟩⟩,lo⟩
   have he:selectedPos s=p := flat_injective ((positionOfFlat_flat _ _).trans hp)
   cases he
   rfl
 right_inv z:=rfl

theorem raw_accept_iff (u:BitVec 256) : (decode u).isSome=true ↔ eligible (rawCoordinates u) := by
 obtain ⟨g,i,t,y⟩:=raw_atoms u
 let z:=rawCoordinates u
 let s:Raw:=(z.2.1,z.2.2.1)
 have ix:s.1.val=word64 u 0%137438953472:=i
 have gx:z.1.val=word64 u 0/137438953472:=g
 change _ ↔ z.1.val<gate (selectedPos s)
 rw [←gate_pos,gx,ix]
 unfold decode;dsimp only [Id.run]
 split <;> rename_i hh
 · change false=true ↔ _
   exact ⟨Bool.noConfusion,fun h=>False.elim ((Nat.not_lt_of_ge hh) h)⟩
 · change true=true ↔ _
   exact ⟨fun _=>Nat.lt_of_not_ge hh,fun _=>rfl⟩

def accepted_repr : Free ≃ {u:BitVec 256 // (decode u).isSome=true} :=
 freeEquiv.trans <| Equiv.subtypeEquiv rawCoordinates.symm (fun z=>by
   rw [raw_accept_iff,Equiv.apply_symm_apply])


theorem output_pos (a : Free) {d:Decoded} (hit:decode (fromFree a)=some d) : d.position=a.1.1 := by
 obtain ⟨_,ix,t,_⟩:=raw_atoms (fromFree a)
 change (rawCoordinates (rawCoordinates.symm (scatter a))).2.1.val=_ at ix
 change (rawCoordinates (rawCoordinates.symm (scatter a))).2.2.1.val=_ at t
 rw [Equiv.apply_symm_apply] at ix t
 change a.1.2.val.2.1.val=word64 (fromFree a) 0%137438953472 at ix
 change a.1.2.val.2.2.val=word64 (fromFree a) 1/9223372036854775808%2 at t
 unfold decode at hit
 dsimp only [Id.run] at hit
 split at hit
 · contradiction
 · cases hit
   apply flat_injective;rw [positionOfFlat_flat]
   rw [←ix,←t]
   have hh:=a.1.2.property.2
   unfold ordinal at hh
   split at hh <;> rename_i h
   · rw [decide_eq_false (by omega)];exact hh
   · rw [decide_eq_true (by omega)];exact hh

theorem output_tail (a:Free) : tailOf (fromFree a)=BitVec.ofFin a.2 := by
 have h:=(raw_atoms (fromFree a)).2.2.2
 change (rawCoordinates (rawCoordinates.symm (scatter a))).2.2.2.val=_ at h
 rw [Equiv.apply_symm_apply] at h
 exact BitVec.eq_of_toNat_eq h.symm
#print axioms accepted_repr
#print axioms output_pos
#print axioms output_tail
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open F5Caps2833.Address F5Caps2833.PositionMass ShrincsGolfCandidate.Caps2833
open Forest Security.ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 1300000
private def nib (n:Nat) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
def toReceipt (p:Position) (r:Bool) (z:Fields r) : Receipt where
 pos:=p
 initialOwner:=nib z.1.toNat
 edge j:=nib (z.2.1 j).toNat
 digit j i:=Rows.digit r j.val (z.2.2.1 j).toNat i.val
theorem hit_receipt {u:BitVec 256} {d:Decoded} (hit:decode u=some d) :
  receipt d=toReceipt d.position d.route (typed d.route u) := by
   obtain ⟨h0,h1,_,h3⟩:=decode_tape hit
   have e0:nib d.owner=nib (typed d.route u).1.toNat:=congrArg nib h0
   have e1:(fun j=>nib (d.leaves j))=(fun j=>nib ((typed d.route u).2.1 j).toNat):=funext fun j=>congrArg nib (h1 j)
   have e3:(fun (j:Fin 12) (i:Fin 5)=>d.digits j i.val)=(fun j i=>Rows.digit d.route j.val ((typed d.route u).2.2.1 j).toNat i.val):=funext fun j=>funext fun i=>h3 j i.val
   exact congr(Receipt.mk d.position $e0 $e1 $e3)
theorem free_receipt (a:Free) {d:Decoded} (hit:decode (fromFree a)=some d) :
 receipt d=toReceipt a.1.1 (!decide (deep a.1.1)) (splitEquiv (!decide (deep a.1.1)) (BitVec.ofFin a.2)) := by
 rw [hit_receipt hit]
 have hp:=output_pos a hit
 have hr: d.route= !decide (deep a.1.1) := by
   rw [decoded_route _ _ hit,hp]
   change decide (124≤a.1.1.1.val)= !decide (a.1.1.1.val<124)
   by_cases h:a.1.1.1.val<124 <;> simp [h,show (124≤a.1.1.1.val)↔¬a.1.1.1.val<124 by omega]
 unfold typed
 rw [hp,hr,output_tail]
 rfl
#print axioms free_receipt
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open F5Caps2833.Address F5Caps2833.PositionMass ShrincsGolfCandidate.Caps2833
open Forest Security.ForestReceipt
set_option autoImplicit false
noncomputable section
open Classical
abbrev Hit := {u:BitVec 256 // (decode u).isSome=true}
def rawReceipt (u:Hit) := receipt ((decode u.val).get u.property)
def freeRead (a:Free) := toReceipt a.1.1 (!decide (deep a.1.1)) (splitEquiv (!decide (deep a.1.1)) (BitVec.ofFin a.2))
theorem accepted_repr_raw (a:Free) : (accepted_repr a).val=fromFree a := rfl
theorem accepted_read (a:Free) : rawReceipt (accepted_repr a)=freeRead a := by
   apply free_receipt
   exact (Option.some_get (accepted_repr a).property).symm
def selected (P:Receipt→Prop) (u:BitVec 256) := ∃ d:Decoded,decode u=some d ∧ P (receipt d)
def selectEquiv (P:Receipt→Prop) : {u:BitVec 256 // selected P u} ≃ {u:Hit // P (rawReceipt u)} where
 toFun u:=
   ⟨⟨u.val,by obtain ⟨d,e,_⟩:=u.property;simp [e]⟩,by
     obtain ⟨d,e,hp⟩:=u.property
     simpa [rawReceipt,e] using hp⟩
 invFun u:=⟨u.val.val,⟨_,(Option.some_get u.val.property).symm,u.property⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
def rawSelect (P:Receipt→Prop) : {a:Free // P (freeRead a)} ≃ {u:BitVec 256 //selected P u} :=
 (Equiv.subtypeEquiv accepted_repr (fun a=>by rw[accepted_read])).trans (selectEquiv P).symm

/-- Fixed arbitrary history, success measured on an unconditioned 256-bit challenger output.
Every positive gate preimage is retained even when several ranks yield the same word. -/
theorem raw_cover_card (hist:List Receipt) :
 Fintype.card {u:BitVec 256 //selected (bgsCoveredList hist) u} =
 Fintype.card {a:Free //bgsCoveredList hist (freeRead a)} :=
 (Fintype.card_congr (rawSelect (bgsCoveredList hist))).symm
/-- Simultaneous transport of the entire accepted history table, without independent resampling
of a logged byte string when an adversary accesses it again. -/
def histories (I:Type) : (I→Free) ≃ (I→Hit) := Equiv.arrowCongr (Equiv.refl _) accepted_repr
theorem history_read {I:Type} (t:I→Free) (i:I) : rawReceipt (histories I t i)=freeRead (t i) :=
 accepted_read _
#print axioms raw_cover_card
#print axioms history_read
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.Caps2833 Forest Security.ForestReceipt
set_option autoImplicit false
noncomputable section
open Classical

/-- Selection may depend on the target itself, repeat entries and choose their order. The
dominating history remains fixed within this comparison. -/
theorem subset_charge (pool:List Receipt) (pick:BitVec 256→List Receipt)
 (sub:∀u,pick u⊆pool) :
 Fintype.card {u:BitVec 256 //selected (bgsCoveredList (pick u)) u} ≤
 Fintype.card {a:Free //bgsCoveredList pool (freeRead a)} := by
   rw [←raw_cover_card]
   let f : {u:BitVec 256 //selected (bgsCoveredList (pick u)) u}→
           {u:BitVec 256 //selected (bgsCoveredList pool) u} :=
     fun u=>⟨u.val,by
        obtain ⟨d,hd,h⟩:=u.property
        exact ⟨d,hd,bgsCoveredList_mono (sub u.val) (receipt d) h⟩⟩
   apply Fintype.card_le_of_injective f
   intro a b eq
   apply Subtype.ext
   exact congrArg (fun z:{u:BitVec 256 //selected (bgsCoveredList pool) u}=>z.val) eq
#print axioms subset_charge
end
end F5Caps2833.Occupancy.Tape
end
