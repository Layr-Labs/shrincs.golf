import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperCharges
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPublic
namespace ShrincsGolfCandidate.Sparse2928.VerifyComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyUpperLoop PublicVerify
open KeygenCost SignCost
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

structure Report where
  accepted : Bool
  blocks : Nat
  queries : Nat

noncomputable def report (ans:Tape) (idx:Nat) (m:Message) (pk:PublicKey) (w:Wire.Signature) : Report :=
  match Wire.decodeNodes w with
  | none=>⟨false,0,0⟩
  | some p=>match DigestGate.read (ans idx (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)) with
    | none=>⟨false,1,1⟩
    | some co=>
      let x:=VerifyForestPhysical.nativeRoot ans (idx+1) co p
      let f:=flight ans p co.1 (fromLayer 0) (idx+458) x
      ⟨verdict pk f.root,458+f.blocks,458+f.queries⟩

private theorem eval_queryH (h:Hash) (q:Query):evalWithAnswerFn h (Spec.queryH q)=h q:=rfl

private theorem answer_eq (r:Option Node129) (pk:PublicKey) :
    (r.bind (fun root=>if Spec.packNode16 (node129To128 root)=pk then some () else none)).isSome = verdict pk r:=by
  cases r with
  | none=>rfl
  | some a=>by_cases e:Spec.packNode16 (node129To128 a)=pk <;> simp [verdict,e]

theorem decision (h:Hash) (idx:Nat) (m:Message) (pk:PublicKey) (w:Wire.Signature) :
    (evalWithAnswerFn h (verify m pk w)).isSome=(report (fun _=>h) idx m pk w).accepted:=by
  unfold verify report
  cases hw:Wire.decodeNodes w with
  | none=>rfl
  | some p=>
    unfold verifyDecoded;rw [evalWithAnswerFn_bind,eval_queryH]
    cases hg:DigestGate.read (h (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)) with
    | none=>simp only [SampleTape.decode,hg,Option.map_none];rfl
    | some co=>
      simp only [SampleTape.decode,hg,Option.map_some,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      let x:=evalWithAnswerFn h (forest (SampleTape.expand co) p)
      change ((evalWithAnswerFn h ((fromLayer 0).foldlM (next p co.1) (some x))).bind _).isSome=_
      rw [folded h p co.1 _ (idx+458),answer_eq,← VerifyForestGeometry.root_eq h (idx+1) co p]

theorem charges (b:Bool) (h:Hash) (idx:Nat) (m:Message) (pk:PublicKey) (w:Wire.Signature) :
    cost (weight b) h (verify m pk w)=
      if b then (report (fun _=>h) idx m pk w).blocks else (report (fun _=>h) idx m pk w).queries:=by
  unfold verify report
  cases hw:Wire.decodeNodes w with
  | none=>cases b <;> rfl
  | some p=>
    unfold verifyDecoded
    rw [bind_cost,query_cost,eval_queryH]
    have one:weight b (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)=1:=by cases b <;> rfl
    rw [one]
    cases hg:DigestGate.read (h (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)) with
    | none=>simp only [SampleTape.decode,hg,Option.map_none];cases b <;> rfl
    | some co=>
      simp only [SampleTape.decode,hg,Option.map_some,bind_cost,pure_cost,Nat.add_zero]
      rw [exact_cost h (VerifyCost.forest_cost b _ _)]
      let x:=evalWithAnswerFn h (forest (SampleTape.expand co) p)
      change 1+(457+cost (weight b) h ((fromLayer 0).foldlM (next p co.1) (some x)))=_
      rw [fold_cost b h p co.1 _ (idx+458),← VerifyForestGeometry.root_eq h (idx+1) co p]
      cases b <;> simp only [Bool.false_eq_true,if_true,if_false,used,x] <;> omega

end ShrincsGolfCandidate.Sparse2928.VerifyComplete
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyComplete.decision
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyComplete.charges
