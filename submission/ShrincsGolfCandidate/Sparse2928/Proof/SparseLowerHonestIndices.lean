import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestStages
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

theorem guard_at (w : Words) (r : RowRef) (p : OpenRow r.shape) (j : Coordinate r.shape) :
    guardOpen w r p p.owner j.val=loNode129 (w (startPoint r p j)) := by
  have sj:(⟨j.val%(r.shape.depth+1),Nat.mod_lt _ (by omega)⟩ : Coordinate r.shape)=j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have ei:i16 (openIndex p j)=requestedIx r p j := by
    apply Fin.ext
    have eq:=requested_ix r p j
    rw [←eq];exact Nat.mod_eq_of_lt (requestedIx r p j).isLt
  simp only [guardOpen,sj,atChain,startPoint]
  change loNode129 (w (chainAt r _ (i16 (openIndex p j)) j _))=_
  rw [ei]

theorem row_slot (w : Words) (t : SampleTape.Fields) (r : RowRef) (j : Coordinate r.shape) :
    (rowLabels w t r).getD j.val zero=loNode129 (w (startPoint r (r.opened t) j)) := by
  let p:=r.opened t
  let f:=guardOpen w r p p.owner
  let d:=r.shape.depth
  change ((List.range d).map f++[f d]).getD j.val zero=_
  have len:((List.range d).map f).length=d:=by simp
  have eq : ((List.range d).map f++[f d]).getD j.val zero=f j.val := by
    by_cases small:j.val<d
    · rw [List.getD_append _ _ _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_map,List.getElem_range]
    · have e:j.val=d:=by have:=j.isLt;change j.val<d+1 at this;omega
      rw [e,List.getD_append_right _ _ _ _ (by omega),len,Nat.sub_self];rfl
  exact eq.trans (guard_at w r p j)

theorem row_len (w : Words) (t : SampleTape.Fields) (r : RowRef) : (rowLabels w t r).length=r.shape.depth+1 := by
  simp [rowLabels,rowSlots]

abbrev chunks (w : Words) (t : SampleTape.Fields) (n : Nat) := (List.range n).reverse.flatMap (middleLabels w t)

theorem chunks_succ (w : Words) (t : SampleTape.Fields) (n : Nat) :
    chunks w t (n+1)=middleLabels w t n++chunks w t n := by
  simp only [chunks,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.flatMap_cons]

theorem chunks_len (w : Words) (t : SampleTape.Fields) (n : Nat) : (chunks w t n).length=5*n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [chunks_succ,List.length_append,ih]
    have e:(middleLabels w t n).length=5:=row_len w t (.middle (midAt n))
    omega

theorem chunks_at (w : Words) (t : SampleTape.Fields) (s : Fin 10) (j : Fin 5) (n : Nat)
    (lo:s.val<n) (hi:n≤10) :
    (chunks w t n).getD (5*(n-1-s.val)+j.val) zero=(rowLabels w t (.middle s)).getD j.val zero := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [chunks_succ]
    have len:(middleLabels w t n).length=5:=row_len w t (.middle (midAt n))
    by_cases eq:s.val=n
    · have iss:midAt n=s:=Fin.ext (by rw [←eq];exact Nat.mod_eq_of_lt s.isLt)
      rw [eq,Nat.add_one_sub_one,Nat.sub_self,Nat.mul_zero,Nat.zero_add,List.getD_append _ _ _ _ (by omega)]
      simp only [middleLabels,iss]
    · have next:=ih (by omega) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega),len,show 5*(n+1-1-s.val)+j.val-5=5*(n-1-s.val)+j.val by omega]
      exact next

theorem path_at (f : Nat→Nat→Label) (n lev i : Nat) (j : Fin n) :
    (pathSlots f lev i n).getD j.val zero=f (lev+j.val) ((i/2^j.val)^^^1) := by
  induction n generalizing lev i with
  | zero=>exact Fin.elim0 j
  | succ n ih=>
    cases j using Fin.cases with
    | zero=>simp [pathSlots]
    | succ j=>
      change (pathSlots f (lev+1) (i/2) n).getD j.val zero=_
      rw [ih]
      simp only [Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ']
      congr 1;omega

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
