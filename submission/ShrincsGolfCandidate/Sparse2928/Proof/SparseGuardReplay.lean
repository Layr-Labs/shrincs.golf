import ShrincsGolfCandidate.Sparse2928.Proof.SparseGuardStep
import Mathlib.Data.List.GetD

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

def guardPath {g : GuardShape} (h : Hash) (s : Fin 11) (r : OpenRow g) (who : Nat)
    (given : Table) (cur : Label) (j : Fin g.depth) : Label := run h (guardCheck s r who j cur (given j.val))

theorem guard_levels {g : GuardShape} (h : Hash) (s : Fin 11) (r : OpenRow g) (who : Nat)
    (n : Nat) (hn : n≤g.depth) (acc : Table × List Label) :
    let rounds := stages n hn
    let z := run h (rounds.foldlM (guardLevel s r who) acc)
    ∃ xs : List Label, xs.length=n ∧ z.2=xs++acc.2 ∧
      ∀ given : Table, (∀ k<n,given k=xs.getD k zero) →
        rounds.foldl (guardPath h s r who given) (acc.1 (rowIndex r n))=z.1 0 := by
  induction n generalizing acc with
  | zero =>
    have ri : rowIndex r 0=0 := by have e:=row_index_lt r 0 (by omega);simpa using e
    exact ⟨[],rfl,rfl,fun _ _=>congrArg acc.1 ri⟩
  | succ n ih =>
    let j : Fin g.depth := ⟨n,by omega⟩
    let p := run h (guardLevel s r who acc j)
    have step := guard_checked h s r who j acc
    obtain ⟨opening,tail,replay⟩:=step
    obtain ⟨xs,len,layout,pass⟩:=ih (by omega) p
    simp only [stages_succ,List.foldlM_cons,run,evalWithAnswerFn_bind,List.foldl_cons]
    refine ⟨xs++[opening],by simp [len],?_,?_⟩
    · change (run h ((stages n _).foldlM (guardLevel s r who) p)).2=_
      change p.2=opening::acc.2 at tail
      rw [layout,tail,List.append_assoc];rfl
    · intro given eq
      have last := eq n (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega),←len,Nat.sub_self] at last
      rw [len] at last
      change given n=opening at last
      have small k (hk:k<n) : given k=xs.getD k zero := by
        rw [eq k (by omega),List.getD_append _ _ _ _ (by omega)]
      change (stages n _).foldl (guardPath h s r who given)
        (run h (guardCheck s r who j (acc.1 (rowIndex r (n+1))) (given n))) = _
      rw [last,replay]
      exact pass given small

def rowSeed {g : GuardShape} (s : Fin 11) (r : OpenRow g) (sk : SecretKey) (who : Nat) (h : Hash) :=
  loNode129 (h (Frames.seedRequest (Frames.seed sk) 1 s.val r.edge.val 0 (address r who)))

def afterLeaf {g : GuardShape} (s : Fin 11) (r : OpenRow g) (who : Nat)
    (opening : Label) (next : Option Label) : M Label := do
  let a := address r who
  let d := Fin.last g.depth
  let tip ← walk 3 s.val r.edge.val d.val a (g.caps d-r.word.val d) opening (r.word.val d)
  let q := match next with
  | none => Frames.stepRequest 4 s.val r.edge.val 0 0 a tip
  | some y => Frames.pairRequest 4 s.val r.edge.val 0 a tip y
  let x ← V3.Spec.queryH q
  pure (loNode129 x)

theorem leaf_checked {g : GuardShape} (h : Hash) (sk : SecretKey) (s : Fin 11) (r : OpenRow g)
    (who : Nat) (next : Option Table) :
    let y := run h (guardedLeaf sk s r who r.edge.val next)
    run h (afterLeaf s r who y.2 (next.map (fun table=>table ((who%16)*16+r.edge.val))))=y.1 := by
  let a:=address r who
  let d:=Fin.last g.depth
  let c:=g.caps d
  let v:=r.word.val d
  let inp:=rowSeed s r sk who h
  let initial:=run h (expose 3 s.val r.edge.val d.val a inp c v)
  have replay:=replay_expose h 3 s.val r.edge.val d.val a inp c v (r.word.property.1 d)
  change run h (walk 3 s.val r.edge.val d.val a (c-v) initial.2 v) = initial.1 at replay
  cases next with
  | none =>
    simp only [run,guardedLeaf,afterLeaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,Option.map_none]
    exact congrArg (fun tip=>loNode129 (h (Frames.stepRequest 4 s.val r.edge.val 0 0 a tip))) replay
  | some t =>
    simp only [run,guardedLeaf,afterLeaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,Option.map_some]
    exact congrArg (fun tip=>loNode129 (h (Frames.pairRequest 4 s.val r.edge.val 0 a tip (t ((who%16)*16+r.edge.val))))) replay

/-- The verifier’s real row code uses the same climbing steps as the addressed guard tree. -/
theorem row_check {g : GuardShape} (h : Hash) (s : Fin 11) (r : OpenRow g)
    (given : Fin (g.depth+1)→Label) (child : Option Label) (openings : Table)
    (agree : ∀ j, openings j.val = given j) :
    run h (row s r given child) =
    (List.finRange g.depth).reverse.foldl (guardPath h s r r.owner.addr openings)
      (run h (afterLeaf s r r.owner.addr (given (Fin.last g.depth)) child)) := by
  let round := fun (cur : Label) (j : Fin g.depth)=>guardCheck s r r.owner.addr j cur (openings j.val)
  have idx (j : Fin g.depth) : r.edge.val/2^(g.depth-1-j.val)=rowIndex r (j.val+1) := by
    unfold rowIndex; rw [show g.depth-1-j.val=g.depth-(j.val+1) by omega]
  unfold row
  simp only [run,evalWithAnswerFn_bind,eval_queryH]
  have fold := fold_run h round (List.finRange g.depth).reverse
    (run h (afterLeaf s r r.owner.addr (given (Fin.last g.depth)) child))
  change _ = (List.finRange g.depth).reverse.foldl (fun cur j=>run h (round cur j)) _
  rw [←fold]
  simp only [round,guardCheck,show ∀ j : Fin g.depth, openings j.val=given j.castSucc from fun j=>agree j.castSucc,
    ←idx,address]
  simp only [run,afterLeaf,address,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH]

  cases child <;> rfl

end ShrincsGolfCandidate.Sparse2928.PublicSign
