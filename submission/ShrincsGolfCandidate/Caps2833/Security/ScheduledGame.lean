import ShrincsGolfCandidate.Caps2833.Security.ScheduledSigner
import ShrincsGolfCandidate.Caps2833.Security.SharedPlanted

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Signer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins GameLog LabelSession
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def scheduleActions {A:Type} (t:Table Vertex) (seeds:JointCells.Seeds) (p:OracleComp API A) :
 CounterState→OracleComp ScheduleSpec (A×CounterState) :=
  OracleComp.construct (fun a s=>pure (a,s)) (fun q _ next s=>match q with
    | .inl req =>do
      let out←countedLift t (HashSpec.query req)
      next out.1 (s.1,s.2+1)
    | .inr msg =>do
      let out←scheduledSign t seeds msg
      next out.1 (s.1++[⟨msg,out.1⟩],s.2+out.2)) p

theorem schedule_actions {A:Type} (t:Table Vertex) (seeds:JointCells.Seeds) (h:Hash) (p:OracleComp API A)
 (log:SigningLog sizes) (u:Nat):
 let g:=Blind.canonical t decodePublic h
 let f:=familyAt t
 scheduleEval h (scheduleActions t seeds p (log,u))=
   run (reply g (fun m=>(evalWithAnswerFn g (Labelled.signer seeds f m),calls g (Labelled.signer seeds f m)))) p (log,u) := by
   induction p using OracleComp.inductionOn generalizing log u with
   | pure x=>rfl
   | query_bind q k ih=>
     dsimp only
     cases q with
     | inl req=>
       simp only [scheduleActions,construct_query_bind,read_bind,lift_bill,run,reply]
       exact ih (Blind.canonical t decodePublic h req) log (u+1)
     | inr msg=>
       simp only [scheduleActions,construct_query_bind,read_bind,scheduled_sign,run,reply]
       exact ih _ _ _

def finishSchedule (t:Table Vertex) (pk:PublicKey) (out:Option (Forgery sizes)×CounterState) :
  OracleComp ScheduleSpec (Bool×Nat) := match out.1 with
 | none=>pure (false,out.2.2)
 | some f=>do
   let last←countedLift t (verifier f.message pk f.signature)
   pure (decide out.2.1.WithinLifetime && (last.1 && decide (¬out.2.1.Contains f.message f.signature)),out.2.2+last.2)

def finishPlan (pk:PublicKey) (v:Option (Forgery sizes)×SigningLog sizes) : OracleComp HashSpec Bool :=
 match v.1 with
 | none=>pure false
 | some f=>do
   let ok←verifier f.message pk f.signature
   pure (decide v.2.WithinLifetime && (ok && decide (¬v.2.Contains f.message f.signature)))

theorem finish_eq (t:Table Vertex) (h:Hash) (pk:PublicKey) (v:Option (Forgery sizes)×SigningLog sizes) (u:Nat):
 scheduleEval h (finishSchedule t pk (v.1,v.2,u))=SharedCoins.billed (Blind.canonical t decodePublic h) (finishPlan pk v) u := by
   rcases v with ⟨(_|f),log⟩
   · change (false,u)=(false,u+0);rw [Nat.add_zero]
   · simp only [finishSchedule,finishPlan,read_bind,lift_bill,SharedCoins.billed,evalWithAnswerFn_bind,
       evalWithAnswerFn_pure,RawCalls.bind_calls,RawCalls.pure_calls,Nat.add_zero]
     rfl

def complete (t:Table Vertex) (seeds:JointCells.Seeds) (plan:Plan) : OracleComp ScheduleSpec (Bool×Nat) := do
   let root←countedLift t (Labelled.publicKey (familyAt t))
   let out←scheduleActions t seeds (plan root.1) ([],root.2)
   finishSchedule t root.1 out

attribute [local irreducible] evalWithAnswerFn calls Labelled.signer Labelled.publicKey Blind.canonical activity publicPlay scheduleEval publicCode

open private activity_billed reassemble bill_bind from ShrincsGolfCandidate.Caps2833.Security.SharedPlay in
/-- The complete public-plan game, now using deferred decisions for the search
of every responsive signing request, has exactly the original value and bill. -/
theorem complete_game (t:Table Vertex) (seeds:JointCells.Seeds) (h:Hash) (plan:Plan):
 let g:=Blind.canonical t decodePublic h
 let p:=publicCode plan (seeds,familyAt t)
 scheduleEval h (complete t seeds plan)=(evalWithAnswerFn g p,calls g p) := by
   let g:=Blind.canonical t decodePublic h
   let e:=staged verifier seeds (familyAt t)
   let pk:=evalWithAnswerFn g e.key
   let n:=calls g e.key
   let a:=activity e (plan pk) []
   have sess:=activity_billed g e (plan pk) [] n
   dsimp only
   unfold publicCode
   simp only [complete,read_bind,lift_bill,schedule_actions]
   dsimp only [pk,n,e,staged,g] at sess
   rw [←sess]
   change scheduleEval h (finishSchedule t pk ((evalWithAnswerFn g a).1,(evalWithAnswerFn g a).2,n+calls g a))=
     (evalWithAnswerFn g (publicPlay e plan),calls g (publicPlay e plan))
   rw [finish_eq t h pk (evalWithAnswerFn g a) (n+calls g a)]
   have form:publicPlay e plan=(e.key >>= fun key=>activity e (plan key) [] >>= finishPlan key):=by
     unfold publicPlay finishPlan
     apply bind_congr;intro key
     apply bind_congr;rintro ⟨(_|f),log⟩ <;>rfl
   rw [form]
   simp only [SharedCoins.billed,evalWithAnswerFn_bind,RawCalls.bind_calls,Nat.add_assoc]
   rfl
#print axioms complete_game
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
