import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerShortRisk
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerChain
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open UpperSecurity (fullLabel fieldWide fields_step fields_pair)
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
variable {I : Type}

theorem visit_root (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word)
    (was : ∃i,let o:=r.opened (prior i);domain o.pos o.owner=addr) : rowRootVisible prior r.number addr := by
  obtain ⟨i,loc⟩:=was
  unfold rowRootVisible
  split
  next top=>
    cases r with
    | terminal=>contradiction
    | middle s=>
      have zero : s=0:=Fin.ext top
      subst s
      let x:=prior i
      refine ⟨x.1,Owner.initial x.2.1.1 x.2.1.2,loc,Or.inr ⟨i,rfl,?_⟩⟩
      rfl
  next _=>rw [RowRef.restore];exact ⟨i,loc⟩

theorem local_closed_frame (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (p : Fin 8)
    (j : Fin r.shape.depth) (x y : Node129) (valid : p.val<2^j.val)
    (input : ∀a∈(localFrame r addr p j x y).inputs,Visible prior a.1) :
    Visible prior (localFrame r addr p j x y).site := by
  have tip:=(endpoint_known prior r addr (localLeft p) j.castSucc).mp (input _ (List.mem_cons_self ..))
  have depth:=row_depth r
  have small:j.val<4:=by omega
  simp only [localFrame,Visible,RowRef.restore,Nat.mod_eq_of_lt small]
  by_cases zero:j.val=0
  · rw [if_pos zero]
    have ix:p.val=0:=by simpa only [zero,pow_zero,Nat.lt_one_iff] using valid
    refine ⟨ix,visit_root prior r addr ?_⟩
    obtain ⟨i,_,_,loc,_⟩:=tip
    exact ⟨i,loc⟩
  · rw [if_neg zero]
    let k : Fin r.shape.depth:=⟨j.val-1,by omega⟩
    exact chain_to_parent prior r addr j k (by change j.val=j.val-1+1;omega) p.val 0 (by decide) tip

theorem outer_closed_frame (prior : I→SampleTape.Fields) (pos : Position) (p : Fin 32) (j : Fin 6)
    (small : j.val≠0→2*p.val+1<32) (x y : Node129)
    (input : ∀a∈(outerFrame pos p j x y).inputs,Visible prior a.1) : Visible prior (outerFrame pos p j x y).site := by
  have ix (z : j.val≠0) : (outerLeft p).val<32:=by have:=small z;change 2*p.val<32;omega
  have child:=(outer_known prior pos (outerLeft p) j ix).mp (input _ (List.mem_cons_self ..))
  exact ⟨pos,rfl,outer_closed prior pos j.val p.val 0 j.isLt (by decide) child⟩

def lastJ (r : RowRef) : Fin r.shape.depth:=⟨r.shape.depth-1,by have:=row_depth r;omega⟩

theorem mix_visible (prior : I→SampleTape.Fields) (r : RowRef) (addr : Word) (i : Fin 16)
    (input : Visible prior (endpoint r addr i (Fin.last r.shape.depth))) : Visible prior (.mix r.number addr i) := by
  have known:=(endpoint_known ..).mp input
  have depth:=row_depth r
  simp only [Visible,RowRef.restore]
  exact terminal_to_parent prior r addr (lastJ r) (by change r.shape.depth-1+1=r.shape.depth;omega) i.val known
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.local_closed_frame
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.outer_closed_frame
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.mix_visible
