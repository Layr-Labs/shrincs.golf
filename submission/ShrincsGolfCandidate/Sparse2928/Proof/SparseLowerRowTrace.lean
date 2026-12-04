import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerTrace
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
set_option maxHeartbeats 800000
set_option maxRecDepth 9000
variable {K : Type}

def rowClimb {s : GuardShape} (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Node129) (cur : Node129) (j : Fin s.depth) : M Node129 := do
  let addr:=BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let i:=r.edge.val/2^(s.depth-1-j.val)
  let c:=s.caps j.castSucc
  let w:=r.word.val j.castSucc
  let left←walk 3 n.val i j.val addr 0 cur c
  let side←walk 3 n.val (i^^^1) j.val addr (c-w) (given j.castSucc) w
  parent 5 n.val i j.val addr left side

theorem rowClimb_value {s : GuardShape} (h : Hash) (v : K→Node129) (n : Fin 11) (r : OpenRow s)
    (given : Coordinate s→Expr K) (u : Expr K) (j : Fin s.depth) :
    run h (rowClimb n r (fun k=>(given k).value h v) (u.value h v) j)=(rowStep n r given u j).value h v := by
  simp only [rowClimb,run,evalWithAnswerFn_bind,eval_walk]
  unfold rowStep
  rw [←join_value,climb_value,climb_value]

theorem rowClimb_allowed {s : GuardShape} (h : Hash) (v : K→Node129) (P : Query→Prop)
    (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Expr K) (u : Expr K) (j : Fin s.depth)
    (cur : u.Allowed h v P) (side : (given j.castSucc).Allowed h v P)
    (ok : Allows h P (rowClimb n r (fun k=>(given k).value h v) (u.value h v) j)) :
    (rowStep n r given u j).Allowed h v P := by
  let addr:=BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let i:=r.edge.val/2^(s.depth-1-j.val)
  let c:=s.caps j.castSucc
  let w:=r.word.val j.castSucc
  let l:=walk 3 n.val i j.val addr 0 (u.value h v) c
  let sprog:=walk 3 n.val (i^^^1) j.val addr (c-w) ((given j.castSucc).value h v) w
  have a:=split_allows h P l (fun z=>sprog >>= fun y=>parent 5 n.val i j.val addr z y) ok
  have b:=split_allows h P sprog (fun y=>parent 5 n.val i j.val addr (run h l) y) a.2
  apply join_allowed h v P
  · exact climb_allowed h v P _ _ _ _ _ _ _ _ cur a.1
  · exact climb_allowed h v P _ _ _ _ _ _ _ _ side b.1
  · simp only [climb_value]
    simpa only [run,l,sprog,eval_walk] using b.2

theorem row_allowed {s : GuardShape} (h : Hash) (v : K→Node129) (P : Query→Prop)
    (n : Fin 11) (r : OpenRow s) (given : Coordinate s→Expr K) (child : Option (Expr K))
    (guards : ∀j,(given j).Allowed h v P) (inner : ∀u∈child,u.Allowed h v P)
    (ok : Allows h P (row n r (fun i=>(given i).value h v) (child.map (Expr.value h v)))) :
    (rowTree n r given child).Allowed h v P := by
  let addr:=BitVec.ofNat 64 (r.pos.val+2^48*r.owner.addr)
  let ix:=r.edge.val
  let d:=Fin.last s.depth
  let m:=r.word.val d
  let tip:=climbChain 3 n.val ix d.val addr (s.caps d-m) (given d) m
  let pre:=walk 3 n.val ix d.val addr (s.caps d-m) ((given d).value h v) m
  let query (x : Node129) : Query:=match child.map (Expr.value h v) with
    | none=>Frames.stepRequest 4 n.val ix 0 0 addr x
    | some y=>Frames.pairRequest 4 n.val ix 0 addr x y
  let rest:= (List.finRange s.depth).reverse
  let climb:=rowClimb n r (fun i=>(given i).value h v)
  have first:=split_allows h P pre (fun tip=>V3.Spec.queryH (query tip) >>= fun a=>rest.foldlM climb (loNode129 a)) ok
  have second:=split_allows h P (V3.Spec.queryH (query (run h pre))) (fun a=>rest.foldlM climb (loNode129 a)) first.2
  have same : run h pre=tip.value h v := by
    simp only [pre,tip,run,eval_walk,climb_value]
  have step : P (query (tip.value h v)) := by rw [←same];exact one_allowed h P _ second.1
  have tipK : tip.Allowed h v P := climb_allowed h v P _ _ _ _ _ _ _ _ (guards d) first.1
  have beginK : (rowStart n r given child).Allowed h v P := by
    cases child with
    | none=>exact ⟨tipK,step⟩
    | some y=>exact ⟨tipK,inner y rfl,step⟩
  have yret : loNode129 (run h (V3.Spec.queryH (query (run h pre))))=(rowStart n r given child).value h v := by
    rw [same]
    cases child <;> rfl
  apply fold_allowed h v P rest (rowStart n r given child) climb (rowStep n r given) (rowClimb_value h v n r given)
    (fun x j base calls=>rowClimb_allowed h v P n r given x j base (guards _) calls) beginK
  rw [←yret]
  exact second.2
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.row_allowed
