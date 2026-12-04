import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerLeaf
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardMeaning
namespace ShrincsGolfCandidate.Sparse2928.SignLeafMeaning
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
theorem fixed (h:Hash) (off:Nat) (sk:SecretKey) (row i edge depth cap digit:Nat) (addr own selected:Word):
    SignLeafFirst.model (fun _=>h) off sk row i edge depth cap digit addr own selected =
      let a:=h (Frames.seedRequest (Frames.seed sk) 1 row i 0 addr)
      let pair:=evalWithAnswerFn h (expose 3 row i depth addr (loNode129 a) cap digit)
      (pair.1,if own=selected ∧ i=edge then some pair.2 else none):=by
  dsimp only;rw [eval_expose];unfold SignLeafFirst.model
  rw [SignLeafClimb.iterate_value]
  by_cases hit:own=selected ∧ i=edge
  · rw [SignLeafSelect.mark,if_pos hit,if_pos hit,if_pos (by omega : 0<cap-digit+1 ∧ cap-digit+1≤0+cap+1)]
    simp only [Nat.zero_add,Nat.add_sub_cancel]
  · rw [SignLeafSelect.mark,if_neg hit,if_neg hit,if_neg (by omega)]
def previous (roots:Option Table) (who i:Nat):Node129:=
  match roots with | none=>zero | some tab=>tab ((who%16)*16+i)
theorem leaf (h:Hash) (off:Nat) (sk:SecretKey) (row:Fin 11) (shape:GuardShape) (r:OpenRow shape)
    (who i:Nat) (roots:Option Table) (old:Node129) (own selected:Word) (whoEq:own=selected↔who=r.owner.addr)
    (nodes:roots.isSome=true → old=previous roots who i) :
    SignOwnerLeaf.model (fun _=>h) off sk row.val i r.edge.val shape.depth (shape.caps (Fin.last shape.depth))
      (r.word.val (Fin.last shape.depth)) roots.isSome (BitVec.ofNat 64 (r.pos.val+2^48*who)) own selected old =
       let o:=evalWithAnswerFn h (guardedLeaf sk row r who i roots)
       (o.1,if who=r.owner.addr ∧ i=r.edge.val then some o.2 else none):=by
  unfold SignOwnerLeaf.model guardedLeaf
  rw [fixed]
  have qry (q:Query):evalWithAnswerFn h (V3.Spec.queryH q)=h q:=rfl
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,qry,whoEq]
  cases roots with
  | none=>rfl
  | some tab=>
    rw [nodes rfl]
    rfl
end ShrincsGolfCandidate.Sparse2928.SignLeafMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafMeaning.leaf
