import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMaster
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestCarry
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open SignController (cost)
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
theorem front:Front:=fun h i sk m=>SignForestEnter.run_carry (fun _=>h) i sk m

private def machine (sk:SecretKey)(m:Message):=execute Images.signImage CYCLE_LIMIT (SignFront.loaded sk m)
private def report (e:Execution):RunResult Wire.Public:=
  ⟨if e.exit=.success then some (readBuffer e.state 80 2926) else none,e.cycles,e.compressions⟩
private theorem run_eval (h:Hash)(sk:SecretKey)(m:Message):
    evalWithAnswerFn h (Images.publicSubmission.run .sign (sk,m))=report (evalWithAnswerFn h (machine sk m)):=by
  unfold Submission.run;rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
private theorem run_calls (h:Hash)(sk:SecretKey)(m:Message):
    Spec.hashCalls h (Images.publicSubmission.run .sign (sk,m))=Spec.hashCalls h (machine sk m):=by
  unfold Submission.run;rw [Spec.hashCalls_bind,Spec.hashCalls_pure,Nat.add_zero];rfl

private theorem exit_value (t:MachineState)(v:Option Wire.Signature)(halt:SignController.Halt t v):
    fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧
    (if t.getReg .x10=0 then some (readBuffer t 80 2926) else none)=v.map Wire.compact:=by
  cases v with
  | none=>exact ⟨halt.1,halt.2.1,by rw [halt.2.2];rfl⟩
  | some w=>exact ⟨halt.1,halt.2.1,by rw [halt.2.2.1,if_pos rfl,halt.2.2.2];rfl⟩

private def rawEnd (t:MachineState)(c b:Nat):Execution:=
  ⟨if t.getReg .x10=0 then .success else .failure,t,c+1,b⟩
private theorem terminal {im:Image}{s t:MachineState}{h:Hash}{k c b q limit:Nat}
    (tr:Trace im (fun _=>h) 0 s k c b q t)(hl:k+1<limit)
    (fetch:ShrincsGolf.Riscv.fetch im t=some (.base .ECALL))(svc:t.getReg .x5=1):
    evalWithAnswerFn h (execute im limit s)=rawEnd t c b ∧ Spec.hashCalls h (execute im limit s)=q:=by
  let fuel:=limit-k-1
  have whole:fuel+1+k=limit:=by unfold fuel;omega
  have v:=tr.evaluate (fuel+1)
  rw [whole,execute_halt fuel fetch svc,evalWithAnswerFn_pure,Spec.hashCalls_pure,Nat.add_zero] at v
  exact ⟨v.1.trans (by unfold Execution.charge rawEnd;rw [Nat.add_zero]),v.2⟩

private theorem reported {e:Execution}{res:RunResult Wire.Public}{c b:Nat}{t:MachineState}{w:Option Wire.Public}
    (rv:res=report e)(ev:e=rawEnd t c b)(lim:c+1<CYCLE_LIMIT)
    (code:(if t.getReg .x10=0 then some (readBuffer t 80 2926) else none)=w):
    res.output=w ∧ res.compressions=b ∧ res.cycles<CYCLE_LIMIT:=by
  subst res;subst e;by_cases good:t.getReg .x10=0 <;> simpa [report,rawEnd,good,lim] using code

private theorem handover {h:Hash}{sk:SecretKey}{m:Message}{c b q:Nat}{t:MachineState}{w:Option Wire.Public}
    (ev:evalWithAnswerFn h (machine sk m)=rawEnd t c b)(cnt:Spec.hashCalls h (machine sk m)=q)
    (lim:c+1<CYCLE_LIMIT)(code:(if t.getReg .x10=0 then some (readBuffer t 80 2926) else none)=w):
    let native:=Images.publicSubmission.run .sign (sk,m)
    let res:=evalWithAnswerFn h native
    res.output=w ∧ res.compressions=b ∧ res.cycles<CYCLE_LIMIT ∧ Spec.hashCalls h native=q:=by
  have a:=reported (run_eval h sk m) ev lim code
  exact ⟨a.1,a.2.1,a.2.2,(run_calls h sk m).trans cnt⟩

theorem summary (h:Hash)(sk:SecretKey)(m:Message)(t:MachineState)(k c blocks calls:Nat)(v:Option Wire.Signature)
    (path:Trace Images.signImage (fun _=>h) 0 (SignFront.loaded sk m) k c blocks calls t)
    (ks:k+1<CYCLE_LIMIT)(cs:c+1<CYCLE_LIMIT)(out:SignController.Halt t v):
    let native:=Images.publicSubmission.run .sign (sk,m)
    let res:=evalWithAnswerFn h native
    res.output=v.map Wire.compact ∧ res.compressions=blocks ∧ res.cycles<CYCLE_LIMIT ∧ Spec.hashCalls h native=calls:=by
  obtain ⟨hf,svc,code⟩:=exit_value t v out
  obtain ⟨ev,cnt⟩:=terminal path ks hf svc
  exact handover ev cnt cs code

theorem role_of (bottom:Bottom)(h:Hash)(sk:SecretKey)(m:Message):
    let p:=sign sk m
    let native:=Images.publicSubmission.run .sign (sk,m)
    let res:=evalWithAnswerFn h native
    res.output=(run h p).map Wire.compact ∧ res.compressions=cost true h p ∧ res.cycles<CYCLE_LIMIT ∧
      Spec.hashCalls h native=Spec.hashCalls h p:=by
  obtain ⟨t,k,c,path,ks,cs,out⟩:=physical front bottom h 0 sk m
  exact summary h sk m t k c _ _ _ path ks cs out

end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.role_of
