import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLayers
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyReport
namespace ShrincsGolfCandidate.Sparse2928.VerifyComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyUpperLoop
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
attribute [local irreducible] flight fromLayer VerifyForestPhysical.nativeRoot

private theorem upper_caps : allowed stepsCap (fromLayer 0)+112=48174 ∧
    allowed cyclesCap (fromLayer 0)+112=299208 ∧
    allowed (rate true) (fromLayer 0)=1942 ∧ allowed (rate false) (fromLayer 0)=1922:=by
  unfold allowed fromLayer;decide +kernel

theorem trace (ans:Tape) (idx:Nat) (m:Message) (pk:PublicKey) (w:Wire.Signature):
    let r:=report ans idx m pk w
    ∃ k c t,Trace Images.verifyImage ans idx (VerifyWireEntry.loaded m pk w) k c r.blocks r.queries t ∧
      k≤103608 ∧ c≤419434 ∧ r.blocks≤2400 ∧ r.queries≤2380 ∧
      fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=if r.accepted then 0 else 1:=by
  intro r
  cases hw:Wire.decodeNodes w with
  | none=>
    obtain ⟨k,c,t,path,kb,cb,halt,sel,ret⟩:=VerifyLaunch.invalid_wire m pk w hw
    have eq:r=⟨false,0,0⟩:=by simp only [r,report,hw]
    rw [eq]
    exact ⟨k,c,t,Trace.ofSteps path,by omega,by omega,by decide,by decide,halt,sel,ret⟩
  | some p=>
    cases hg:DigestGate.read (ans idx (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)) with
    | none=>
      obtain ⟨k,c,t,path,kb,cb,endp⟩:=VerifyLaunch.accepted_wire ans idx m pk w p hw
      rw [hg] at endp
      have eq:r=⟨false,1,1⟩:=by simp only [r,report,hw,hg]
      rw [eq]
      exact ⟨k,c,t,path,by omega,by omega,by decide,by decide,endp⟩
    | some co=>
      let x:=VerifyForestPhysical.nativeRoot ans (idx+1) co p
      let f:=flight ans p co.1 (fromLayer 0) (idx+458) x
      have eq:r=⟨verdict pk f.root,458+f.blocks,458+f.queries⟩:=by simp only [r,report,hw,hg];rfl
      obtain ⟨s,k,c,forest,kb,cb,ready⟩:=VerifyForestPublic.launch ans idx m pk w p co hw hg
      obtain ⟨entry,state⟩:=initial s p pk co x ready
      obtain ⟨k',c',t,upper,ub,vb,halt,svc,ret⟩:=run ans (idx+458) _ p pk co.1 0 x state
      have cap:=upper_caps
      have fq:=bound ans p co.1 (fromLayer 0) (idx+458) x
      change f.blocks≤_ ∧ f.queries≤_ at fq
      have path:=forest.trans (Trace.ordinary entry upper)
      rw [eq]
      exact ⟨_,_,t,path,by omega,by omega,by change 458+f.blocks≤2400;omega,by change 458+f.queries≤2380;omega,halt,svc,ret⟩

theorem summary (h:Hash) (m:Message) (pk:PublicKey) (w:Wire.Signature) :
    let p:=Images.submission.run .verify (m,pk,w)
    (evalWithAnswerFn h p).output=evalWithAnswerFn h (PublicVerify.verify m pk w) ∧
    (evalWithAnswerFn h p).compressions=SignCost.cost (KeygenCost.weight true) h (PublicVerify.verify m pk w) ∧
    Spec.hashCalls h p=SignCost.cost (KeygenCost.weight false) h (PublicVerify.verify m pk w) ∧
    (evalWithAnswerFn h p).cycles≤419435 ∧ (evalWithAnswerFn h p).compressions≤2400 := by
  let r:=report (fun _=>h) 0 m pk w
  obtain ⟨k,c,t,path,hk,hc,bc,_,halt,service,exit⟩:=trace (fun _=>h) 0 m pk w
  let fuel:=CYCLE_LIMIT-k-1
  have enough:fuel+1+k=CYCLE_LIMIT:=by unfold fuel CYCLE_LIMIT;omega
  have halted:=execute_halt fuel halt service
  have ev:=path.evaluate (fuel+1)
  rw [enough,halted] at ev
  change evalWithAnswerFn h (execute (Images.submission.image .verify) CYCLE_LIMIT (initialState Images.submission .verify (m,pk,w)))=_ ∧
    Spec.hashCalls h (execute (Images.submission.image .verify) CYCLE_LIMIT (initialState Images.submission .verify (m,pk,w)))=_ at ev
  have dec:=decision h 0 m pk w
  have blk:=charges true h 0 m pk w
  have qry:=charges false h 0 m pk w
  change (evalWithAnswerFn h (PublicVerify.verify m pk w)).isSome=r.accepted at dec
  change _=r.blocks at blk
  change _=r.queries at qry
  change t.getReg .x10=if r.accepted then 0 else 1 at exit
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind,Spec.hashCalls_bind]
  rw [ev.1,ev.2,blk,qry]
  cases ver:evalWithAnswerFn h (PublicVerify.verify m pk w) with
  | none=>
    rw [ver] at dec
    rw [←dec] at exit
    simp only [Option.isSome_none,Bool.false_eq_true,if_false] at exit
    have no:t.getReg .x10≠0:=by rw [exit];decide
    simp only [if_neg no,evalWithAnswerFn_pure,Spec.hashCalls_pure,Nat.add_zero]
    exact ⟨rfl,rfl,rfl,by change c+1≤419435;omega,bc⟩
  | some x=>
    cases x
    rw [ver] at dec
    rw [←dec] at exit
    simp only [Option.isSome_some,if_true] at exit
    simp only [if_pos exit,evalWithAnswerFn_pure,Spec.hashCalls_pure,Nat.add_zero]
    exact ⟨rfl,rfl,rfl,by change c+1≤419435;omega,bc⟩

theorem bounded (m:Message) (pk:PublicKey) (w:Wire.Signature):
    Spec.AllQueriesBounded (Images.submission.run .verify (m,pk,w)):=by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _=>Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro ans
  obtain ⟨k,c,t,path,hk,_,_,_,ecall,svc,_⟩:=trace ans 0 m pk w
  let fuel:=CYCLE_LIMIT-k-1
  have enough:fuel+1+k=CYCLE_LIMIT:=by unfold fuel CYCLE_LIMIT;omega
  rw [←enough]
  apply path.boundedOn
  rw [execute_halt fuel ecall svc];rfl

end ShrincsGolfCandidate.Sparse2928.VerifyComplete
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyComplete.trace
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyComplete.summary
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyComplete.bounded
