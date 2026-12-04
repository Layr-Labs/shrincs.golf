import ShrincsGolfCandidate.Sparse2928.Proof.SparseDisclosures
import Mathlib.Data.Nat.Bitwise
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {shape : GuardShape} {I : Type}

def openIndex (o : OpenRow shape) (j : Coordinate shape) : Nat :=
  if j.val=shape.depth then o.edge.val else pathChild j o.edge ^^^ 1

theorem registered_at (s : Rounds) (source target : OpenRow shape) (j : Coordinate shape) (index step : Nat) :
    registered s source (guardAddr s target j index) step ↔
    source.pos=target.pos ∧ source.owner=target.owner ∧
      ((index=openIndex source j ∧ shape.caps j-source.word.val j≤step) ∨
       (j.val≠shape.depth ∧ index=pathChild j source.edge)) := by
  constructor
  · rintro ⟨k,transmitted|computed⟩
    · change guardAddr s target j index=guardAddr s source k (openIndex source k) ∧ _ at transmitted
      obtain ⟨pos,owner,rfl,e⟩:=(guardAddr_eq ..).mp transmitted.1
      exact ⟨pos.symm,owner.symm,Or.inl ⟨e,transmitted.2⟩⟩
    · obtain ⟨pos,owner,rfl,e⟩:=(guardAddr_eq ..).mp computed.2
      exact ⟨pos.symm,owner.symm,Or.inr ⟨computed.1,e⟩⟩
  · rintro ⟨pos,owner,transmitted|computed⟩
    · refine ⟨j,Or.inl ⟨?_,transmitted.2⟩⟩
      exact (guardAddr_eq ..).mpr ⟨pos.symm,owner.symm,rfl,transmitted.1⟩
    · exact ⟨j,Or.inr ⟨computed.1,(guardAddr_eq ..).mpr ⟨pos.symm,owner.symm,rfl,computed.2⟩⟩⟩

theorem registered_forward (s : Rounds) (source : OpenRow shape) (addr : GuardAddress) (k k' : Nat)
    (le : k≤k') (known : registered s source addr k) : registered s source addr k' := by
  obtain ⟨j,⟨same,bound⟩|whole⟩:=known
  · exact ⟨j,Or.inl ⟨same,bound.trans le⟩⟩
  · exact ⟨j,Or.inr whole⟩

/-- Once both children of a physical local merge are fully advanced, either child endpoint is
registered on precisely the same successful signatures at the same owner and position. -/
theorem full_child (s : Rounds) (source target : OpenRow shape) (j : Fin shape.depth) (index : Nat) :
    registered s source (guardAddr s target j.castSucc index) (shape.caps j.castSucc) ↔
      source.pos=target.pos ∧ source.owner=target.owner ∧ index/2=pathChild j.castSucc source.edge/2 := by
  have neq : j.castSucc.val≠shape.depth:=by change j.val≠shape.depth;omega
  rw [registered_at]
  simp only [openIndex,if_neg neq,not_false_eq_true,neq,not_false_eq_true,Nat.sub_le,true_and,and_true]
  have parity (a n : Nat) : (n=a^^^1 ∨ n=a) ↔ n/2=a/2 := by
    by_cases e:a%2=0
    · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)];omega
    · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))];omega
  apply and_congr_right';apply and_congr_right'
  have p := parity (pathChild j.castSucc source.edge) index
  tauto

theorem symmetric_children (s : Rounds) (prior : I→OpenRow shape) (target : OpenRow shape)
    (j : Fin shape.depth) (parent : Nat) :
    (∃i,registered s (prior i) (guardAddr s target j.castSucc (2*parent)) (shape.caps j.castSucc)) ↔
    (∃i,registered s (prior i) (guardAddr s target j.castSucc (2*parent+1)) (shape.caps j.castSucc)) := by
  simp only [full_child,show 2*parent/2=parent by omega,show (2*parent+1)/2=parent by omega]

theorem path_up (x : Edge shape) (j k : Fin shape.depth) (next : j.val=k.val+1) :
    pathChild j.castSucc x/2=pathChild k.castSucc x := by
  have exp : shape.depth-1-k.val=shape.depth-1-j.val+1:=by omega
  simp only [pathChild,Fin.val_castSucc,Nat.div_div_eq_div_mul,exp,pow_succ]

theorem local_closed (s : Rounds) (source target : OpenRow shape) (j k : Fin shape.depth) (next : j.val=k.val+1)
    (parent side : Nat) (choice : side<2)
    (proved : registered s source (guardAddr s target j.castSucc (2*parent+side)) (shape.caps j.castSucc)) :
    registered s source (guardAddr s target k.castSucc parent) 0 := by
  obtain ⟨pos,owner,path⟩:=(full_child ..).mp proved
  have same : parent=pathChild k.castSucc source.edge := by rw [←path_up source.edge j k next];omega
  exact (registered_at ..).mpr ⟨pos,owner,Or.inr ⟨by change k.val≠shape.depth;omega,same⟩⟩

theorem mix_closed (s : Rounds) (source target : OpenRow shape) (j : Fin shape.depth) (bottom : j.val+1=shape.depth)
    (edge : Nat) (proved : registered s source (guardAddr s target (Fin.last shape.depth) edge)
      (shape.caps (Fin.last shape.depth))) :
    registered s source (guardAddr s target j.castSucc edge) 0 := by
  obtain ⟨pos,owner,path⟩:=(registered_at ..).mp proved
  have e : edge=source.edge.val := by simpa [openIndex] using path
  have address : pathChild j.castSucc source.edge=source.edge.val := by
    simp only [pathChild,Fin.val_castSucc,show shape.depth-1-j.val=0 by omega,pow_zero,Nat.div_one]
  exact (registered_at ..).mpr ⟨pos,owner,Or.inr ⟨by change j.val≠shape.depth;omega,e.trans address.symm⟩⟩
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.symmetric_children
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.local_closed
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.mix_closed
