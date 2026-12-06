import ShrincsGolfCandidate.Caps2833.Security.SaltSchedule
import ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Forest.Evaluation Signer F5_2871.SecTransfer
open PublicPlant Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def siteReply (t:Table Vertex) (q:Query) : Option (BitVec 256) := by
   classical
   exact (decodePublic q).bind (fun f=>if f.Matches t then some (t f.site).1 else none)

theorem site_reply (t:Table Vertex) (h:Hash) (q:Query):
  (siteReply t q).getD (h q)=Blind.canonical t decodePublic h q := by
   classical
   cases dec:decodePublic q with
   | none=>simp only [siteReply,Blind.canonical,dec,Option.bind_none,Option.getD_none]
   | some f=>
     by_cases m:f.Matches t <;>simp [siteReply,Blind.canonical,dec,m]

theorem hmsg_direct (t:Table Vertex) (m:Message) (salt:Nat) : siteReply t (hmsgQuery salt m)=none := by
   simp only [siteReply,decodePublic,hmsg_tag,show forestKind 3=false from rfl,Bool.false_eq_true,if_false,htDecode,
     show (3:Nat)≠24 by decide,show (3:Nat)≠28 by decide,show (3:Nat)≠32 by decide,Option.bind_none]

private abbrev schedHash (t:Table Vertex) (q:Query) : OracleComp ScheduleSpec (BitVec 256) :=
 match siteReply t q with
 | none=>ScheduleSpec.query (.inl q)
 | some v=>pure v

theorem read_bind {A B:Type} (h:Hash) (p:OracleComp ScheduleSpec A) (f:A→OracleComp ScheduleSpec B):
 scheduleEval h (p >>= f)=scheduleEval h (f (scheduleEval h p)) := by
   induction p using OracleComp.inductionOn with
   | pure x=>rw [pure_bind];rfl
   | query_bind q t ih=>
     rw [bind_assoc]
     cases q with
     | inl req=>exact ih (h req)
     | inr pair=>rcases pair with ⟨m,x⟩;exact ih (costop h m x)

private theorem ask_eval (t:Table Vertex) (h:Hash) (q:Query):
 scheduleEval h (schedHash t q)=Blind.canonical t decodePublic h q := by
   rw [←site_reply];cases got:siteReply t q <;> simp only [schedHash,got] <;>rfl

/-- Only genuinely residual SHA addresses enter the physical shared-cache
schedule. The counted program still bills every SHA evaluation, including a
known/read site and repeated reads, as the benchmark does. -/
def countedLift {A:Type} (t:Table Vertex) (p:OracleComp HashSpec A) : OracleComp ScheduleSpec (A×Nat) :=
 OracleComp.construct (fun a=>pure (a,0)) (fun q _ next=>do
   let y←schedHash t q
   let (v,n)←next y
   return (v,1+n)) p

theorem lift_bill {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp HashSpec A):
 scheduleEval h (countedLift t p) = (evalWithAnswerFn (Blind.canonical t decodePublic h) p,calls (Blind.canonical t decodePublic h) p) := by
   induction p using OracleComp.inductionOn with
   | pure x=>rfl
   | query_bind q k ih=>
     simp only [countedLift,construct_query_bind,read_bind,ask_eval]
     let g:=Blind.canonical t decodePublic h
     let y:=g q
     change ((scheduleEval h (countedLift t (k y))).1,1+(scheduleEval h (countedLift t (k y))).2)=
       (evalWithAnswerFn g (k y),1+calls g (k y))
     rw [ih y]

theorem cutoff_row (t:Table Vertex) (h:Hash) (m:Message) (x:Advance.Answer):
 costop (Blind.canonical t decodePublic h) m x=costop h m x := by
   unfold costop
   apply congrArg (fun f:Nat→Bool=>F5_2871.Spec.findCtrAux f (2^25) 0)
   funext i;rw [←site_reply];unfold wire;rw [hmsg_direct];rfl

#print axioms lift_bill
#print axioms cutoff_row
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
