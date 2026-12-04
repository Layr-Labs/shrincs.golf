import ShrincsGolfCandidate.Sparse2928.Proof.SparseGuardReplay

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 700000

theorem row_replays {g : GuardShape} (h : Hash) (sk : SecretKey) (s : Fin 11) (r : OpenRow g)
    (next : Option Table) :
    let result := run h (guardedRow sk s r r.owner.addr next)
    result.2.length=g.depth+1 ∧ ∀ given : Fin (g.depth+1)→Label,
      (∀ j,given j=result.2.getD j.val zero) →
      run h (row s r given (next.map (fun t=>t ((r.owner.addr%16)*16+r.edge.val))))=result.1 := by
  let who:=r.owner.addr
  let vertices := fun j : Fin (2^g.depth)=>run h (guardedLeaf sk s r who j.val next)
  let xs := extend zero (fun j=>(vertices j).1)
  let terminal :=(vertices r.edge).2
  let initial : Table × List Label := (xs,[terminal])
  let state:=run h ((List.finRange g.depth).reverse.foldlM (guardLevel s r who) initial)
  have eq : run h (guardedRow sk s r who next)=(state.1 0,state.2) := by
    simp only [run,guardedRow,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]; rfl
  obtain ⟨proof,lp,layout,good⟩:=guard_levels h s r who g.depth (le_refl _) initial
  rw [stages_all] at layout good
  change state.2=proof++[terminal] at layout
  change (run h (guardedRow sk s r who next)).2.length=_ ∧ _
  rw [eq]
  simp only
  refine ⟨by rw [layout,List.length_append,lp];rfl,?_⟩
  intro given same
  let supplied : Table:=fun k=>state.2.getD k zero
  have know : ∀ j : Fin (g.depth+1),supplied j.val=given j := fun j=>(same j).symm
  rw [row_check h s r given _ supplied know]
  have last : given (Fin.last g.depth)=terminal := by
    rw [same,layout,List.getD_append_right _ _ _ _ (by simpa [lp]),Fin.val_last,lp,Nat.sub_self]
    rfl
  have others k (small : k<g.depth) : supplied k=proof.getD k zero := by
    change state.2.getD k zero=_
    rw [layout,List.getD_append _ _ _ _ (by omega)]
  have target := good supplied others
  have leaf := leaf_checked h sk s r who next
  change run h (afterLeaf s r who terminal _)=(vertices r.edge).1 at leaf
  have ix : rowIndex r g.depth = r.edge.val := by simp [rowIndex]
  have hx : xs r.edge.val=(vertices r.edge).1 := dif_pos r.edge.isLt
  change (List.finRange g.depth).reverse.foldl _ (initial.1 (rowIndex r g.depth))=state.1 0 at target
  change (List.finRange g.depth).reverse.foldl _ (xs (rowIndex r g.depth))=state.1 0 at target
  rw [ix,hx] at target
  rw [last,leaf]
  exact target

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.row_replays
