import ShrincsGolfCandidate.Caps2833.Security.SharedReplay
import ShrincsGolfCandidate.Caps2833.Security.Measured
import ShrincsGolfCandidate.Caps2833.Security.LabelSession

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def billed {A:Type} (h:Hash) (p:OracleComp HashSpec A) (n:Nat) : A×Nat :=
  (evalWithAnswerFn h p,n+calls h p)

private theorem bill_bind {A B:Type} (h:Hash) (p:OracleComp HashSpec A) (f:A→OracleComp HashSpec B) (n:Nat) :
  billed h (p >>= f) n=billed h (f (billed h p n).1) (billed h p n).2 := by
   simp only [billed,evalWithAnswerFn_bind,RawCalls.bind_calls,Nat.add_assoc]

private theorem bill_pure {A:Type} (h:Hash) (a:A) (n:Nat) : billed h (pure a) n=(a,n) := by
  simp only [billed,evalWithAnswerFn_pure,RawCalls.pure_calls,Nat.add_zero]

def activity {A:Type} (e:LabelSession.Entries) (p:OracleComp API A) :
  SigningLog sizes→OracleComp HashSpec (A×SigningLog sizes) :=
   OracleComp.construct (fun a l=>pure (a,l)) (fun q _ next l=>match q with
    | .inl req=> HashSpec.query req >>= fun y=>next y l
    | .inr msg=> e.sigs msg >>= fun y=>next y (l++[⟨msg,y⟩])) p

def publicPlay (e:LabelSession.Entries) (plan:Plan) : OracleComp HashSpec Bool := do
   let pk←e.key
   let (final,l)←activity e (plan pk) []
   let some f:=final | return false
   let v←e.check f.message pk f.signature
   return decide l.WithinLifetime && (v && decide (¬ l.Contains f.message f.signature))

private def reassemble {A:Type} (a:(A×SigningLog sizes)×Nat):A×CounterState:=(a.1.1,a.1.2,a.2)

private theorem activity_billed {A:Type} (h:Hash) (e:LabelSession.Entries) (p:OracleComp API A)
 (l:SigningLog sizes) (u:Nat) :
 reassemble (billed h (activity e p l) u)=run (reply h (fun m=>(evalWithAnswerFn h (e.sigs m),calls h (e.sigs m)))) p (l,u) := by
  induction p using OracleComp.inductionOn generalizing l u with
  | pure a=>simp only [activity,construct_pure,bill_pure,run,reassemble]
  | query_bind q k ih=>
    cases q with
    | inl req=>
      simp only [activity,construct_query_bind,bill_bind,run,reply]
      exact ih (h req) l (u+1)
    | inr msg=>
      simp only [activity,construct_query_bind,run,reply]
      rw [bill_bind]
      simp only [billed,Nat.zero_add]
      exact ih (evalWithAnswerFn h (e.sigs msg)) (l++[⟨msg,evalWithAnswerFn h (e.sigs msg)⟩]) (u+calls h (e.sigs msg))

/-- A fixed public plan evaluates the exact ordered SHA programs for the three
entries. The equality retains the rejection paths and the query bill. -/
theorem plan_billed (h:Hash) (sk:SecretKey) (bill:Bills) (e:LabelSession.Entries)
 (ok:LabelSession.At h sk bill e) (plan:Plan) (u:Nat) :
 billed h (publicPlay e plan) u=trial h (GameLog.entries h bill) sk plan u := by
   have key:billed h e.key u=(Logical.keygen h sk,u+bill .keygen sk):=Prod.ext ok.key (congrArg (u+·) ok.keyCalls)
   have sigs:(fun m=>(evalWithAnswerFn h (e.sigs m),calls h (e.sigs m)))=(fun m=>(GameLog.entries h bill) .sign (sk,m)):=by
     funext m;apply Prod.ext (ok.sign m);exact ok.signCalls m
   rw [publicPlay,bill_bind,key]
   simp only [trial,GameLog.entries]
   let k:=Logical.keygen h sk
   let tick:=u+bill .keygen sk
   have actual:=activity_billed h e (plan k) [] tick
   rw [sigs] at actual
   change billed h ((activity e (plan k) []) >>= _) tick=finish (entries h bill) k (run (reply h (fun m=>entries h bill .sign (sk,m))) (plan k) ([],tick))
   rw [←actual,bill_bind]
   cases info:billed h (activity e (plan k) []) tick with
   | mk a n=>
    rcases a with ⟨(_|f),log⟩
    · exact bill_pure h false n
    · simp only [reassemble,finish,GameLog.entries,billed,evalWithAnswerFn_bind,evalWithAnswerFn_pure,RawCalls.bind_calls,RawCalls.pure_calls,Nat.add_zero,ok.verify,ok.verifyCalls]
      dsimp only [k]
      cases Logical.verify h (Logical.keygen h sk) f.message f.signature <;>rfl

#print axioms plan_billed
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
