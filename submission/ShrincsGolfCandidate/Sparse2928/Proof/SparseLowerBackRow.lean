import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerLocations
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests PublicSign
set_option maxHeartbeats 950000
set_option maxRecDepth 10000
variable {I K : Type}

theorem back_rowstep (c : TraceContext I K) (r : RowRef) (o : OpenRow r.shape) (given : Coordinate r.shape→Expr K)
    (u : Expr K) (j : Fin r.shape.depth)
    (inner : c.Checks u (rowLocation r o (j.val+1) j.isLt) false)
    (provided : c.Checks (given j.castSucc) (startPoint r o j.castSucc) false) :
    c.Checks (rowStep r.number o given u j) (rowLocation r o j.val (by omega)) (rowShort r j.val) := by
  let i:=rowIx r o (j.val+1) j.isLt
  let t:=domain o.pos o.owner
  let cap:=r.shape.caps j.castSucc
  let v:=o.word.val j.castSucc
  have small : i.val<2^(j.val+1):=row_index_lt o (j.val+1) j.isLt
  have depth : j.val≠r.shape.depth:=by omega
  have proper : ProperIndex r j.castSucc i := by simpa only [ProperIndex,Fin.val_castSucc,if_neg depth] using small
  have mateProper : ProperIndex r j.castSucc (mate i) := by
    simp only [ProperIndex,Fin.val_castSucc,if_neg depth,mate];exact xor_bound small
  have on : c.Checks u (chainAt r t i j.castSucc 0) false :=
    (location_step r o j) ▸ inner
  have side : c.Checks (given j.castSucc) (chainAt r t (mate i) j.castSucc (cap-v)) false := by
    simpa only [startPoint,requestedIx,Fin.val_castSucc,dif_neg depth,i,t,cap,v] using provided
  have le : v≤cap:=o.word.property.1 j.castSucc
  have own:=back_chain c r t i j.castSucc proper 0 cap u (by omega) on
  have other:=back_chain c r t (mate i) j.castSucc mateProper (cap-v) v (given j.castSucc) (by omega) side
  rw [Nat.zero_add,chain_end] at own
  rw [Nat.sub_add_cancel le,chain_end] at other
  have conclusion:=back_local c r t i j small _ _ own other
  rw [local_location] at conclusion
  simpa only [rowStep,i,t,cap,v,rowIx,rowIndex,show r.shape.depth-1-j.val=r.shape.depth-(j.val+1) by omega,
    mate,localShort,rowShort,domain,Fin.val_castSucc] using conclusion

theorem fold_row (c : TraceContext I K) (r : RowRef) (o : OpenRow r.shape) (given : Coordinate r.shape→Expr K)
    (guards : ∀j,c.Checks (given j) (startPoint r o j) false) (n : Nat) (hn : n≤r.shape.depth) (u : Expr K)
    (inner : c.Checks u (rowLocation r o n hn) (rowShort r n)) :
    c.Checks ((stages n hn).foldl (rowStep r.number o given) u)
      (.localTree r.number (domain o.pos o.owner) 0 0) (rowShort r 0) := by
  induction n generalizing u with
  | zero=>simpa only [stages,List.finRange_zero,List.reverse_nil,List.map_nil,List.foldl_nil,root_location] using inner
  | succ n ih=>
    let j : Fin r.shape.depth:=⟨n,by omega⟩
    have cur : c.Checks u (rowLocation r o (j.val+1) j.isLt) false := by simpa [j,rowShort] using inner
    have next:=back_rowstep c r o given u j cur (guards j.castSucc)
    rw [stages_succ,List.foldl_cons]
    exact ih (by omega) _ next

theorem back_row (c : TraceContext I K) (r : RowRef) (o : OpenRow r.shape) (given : Coordinate r.shape→Expr K)
    (child : Option (Expr K)) (guards : ∀j,c.Checks (given j) (startPoint r o j) false)
    (base : c.Checks (rowStart r.number o given child) (.mix r.number (domain o.pos o.owner) (edgeIx r o)) false) :
    c.Checks (rowTree r.number o given child) (.localTree r.number (domain o.pos o.owner) 0 0) (rowShort r 0) := by
  have d:=row_depth r
  have s : rowShort r r.shape.depth=false := by simp [rowShort,show r.shape.depth≠0 by omega]
  rw [rowTree,←stages_all]
  apply fold_row c r o given guards
  rwa [base_location,s]

theorem back_tip (c : TraceContext I K) (r : RowRef) (o : OpenRow r.shape) (given : Coordinate r.shape→Expr K)
    (guards : ∀j,c.Checks (given j) (startPoint r o j) false) :
    let d:=Fin.last r.shape.depth
    let t:=domain o.pos o.owner
    c.Checks (climbChain 3 r.number o.edge.val d.val t (r.shape.caps d-o.word.val d) (given d) (o.word.val d))
      (endpoint r t (edgeIx r o) d) false := by
  intro d t
  have inRange : ProperIndex r d (edgeIx r o) := by simp only [ProperIndex,d,Fin.val_last,if_true,edgeIx];exact o.edge.isLt
  have eq : requestedIx r o d=edgeIx r o := by unfold requestedIx;exact dif_pos (show d.val=r.shape.depth from rfl)
  have initial:=guards d
  unfold startPoint at initial;rw [eq] at initial
  have le:=o.word.property.1 d
  have hi:=back_chain c r t (edgeIx r o) d inRange (r.shape.caps d-o.word.val d) (o.word.val d) (given d) (by omega) initial
  rwa [Nat.sub_add_cancel le,chain_end] at hi
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_row
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_tip
