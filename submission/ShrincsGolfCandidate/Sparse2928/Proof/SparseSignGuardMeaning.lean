import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNodes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForest
namespace ShrincsGolfCandidate.Sparse2928.SignGuardMeaning
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign
set_option maxRecDepth 11000
set_option maxHeartbeats 650000

theorem node (h:Hash) (off:Nat) (r:Fin 11) (route:Fin 16) (l:Fin 4) (cap digit:Fin 12)
    (addr own selected:Word) (old:Nat→Node129) (i:Nat):
    SignGuardNodes.words (fun _=>h) off r route l cap digit addr own selected old i =
      let x:=evalWithAnswerFn h (expose 3 r.val i l.val addr (old i) cap.val digit.val)
      (x.1,if own=selected ∧ i=(route.val^^^1) then some x.2 else none):=by
  rw [eval_expose]
  unfold SignGuardNodes.words
  rw [SignGuardClimb.iterate_value]
  dsimp only
  by_cases hit:own=selected ∧ i=(route.val^^^1)
  · rw [SignGuardSelect.mark,if_pos hit,if_pos hit]
    rw [if_pos (by omega : 0<cap.val-digit.val+1 ∧ cap.val-digit.val+1≤0+cap.val+1)]
    simp only [Nat.zero_add,Nat.add_sub_cancel]
  · rw [SignGuardSelect.mark,if_neg hit,if_neg hit,if_neg (by omega)]
theorem parents (h:Hash) (off:Nat) (r:Fin 11) (l:Fin 4) (addr:Word) (x:Nat→Node129) (i:Nat):
    SignGuardParents.parents (fun _=>h) off r l addr x i=
      evalWithAnswerFn h (parent 5 r.val (2*i) l.val addr (x (2*i)) (x (2*i+1))) :=by
  unfold parent SignGuardParents.parents SignGuardPairStore.select ordered
  have v:2*i%2=0:=by omega
  have q:2*i/2=i:=by omega
  have oracle (z:Query):evalWithAnswerFn h (V3.Spec.queryH z)=h z:=rfl
  simp [v,q,evalWithAnswerFn_bind,evalWithAnswerFn_pure,oracle]

theorem oneOpening (owner selected:Word) (index count:Nat) (g:Nat→Node129):
    SignGuardNodes.opening (fun i=>if owner=selected ∧ i=index then some (g i) else none) count=
      if owner=selected ∧ index<count then some (g index) else none :=by
  induction count with
  | zero=>simp [SignGuardNodes.opening]
  | succ n ih=>
    rw [SignGuardNodes.opening,ih]
    by_cases hit:owner=selected <;> simp [hit]
    by_cases at':n=index
    · subst n;simp
    · have split:index<n+1 ↔ index<n:=by omega
      simp [at',show index≤n ↔ index<n by omega]

theorem chosen (h:Hash) (off:Nat) (r:Fin 11) (route:Fin 16) (l:Fin 4) (cap digit:Fin 12)
    (addr own selected:Word) (old:Nat→Node129) (count:Nat):
    SignGuardNodes.opening (fun i=>(SignGuardNodes.words (fun _=>h) off r route l cap digit addr own selected old i).2) count=
      if own=selected ∧ (route.val^^^1)<count then some ((evalWithAnswerFn h
        (expose 3 r.val (route.val^^^1) l.val addr (old (route.val^^^1)) cap.val digit.val)).2) else none:=by
  simp only [node];apply oneOpening
end ShrincsGolfCandidate.Sparse2928.SignGuardMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardMeaning.chosen
