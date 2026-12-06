import ShrincsGolfCandidate.Caps2833.Security.SaltLift

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Signer F5_2871.SecTransfer
open PublicPlant Blind F5Caps2833.PublicOracle
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def pickRead (m:Message) (x:Advance.Answer) : Option Nat→OracleComp ScheduleSpec Pick
 | none=>pure none
 | some j=>do
   let y←ScheduleSpec.query (.inl (wire m x j))
   pure ((decode y).map (fun d=>(initialSalt x^^^j,j+1,d)))

private theorem pick_result (h:Hash) (m:Message) (x:Advance.Answer) (stop:Option Nat):
 scheduleEval h (pickRead m x stop)=picked h m x stop := by
   cases stop <;>rfl

theorem picked_plant (t:Table Vertex) (h:Hash) (m:Message) (x:Advance.Answer) (stop:Option Nat):
 picked (Blind.canonical t decodePublic h) m x stop=picked h m x stop := by
  unfold picked
  apply congrArg (fun f:Nat→Option Decoded=>selected f (fun j=>initialSalt x^^^j) stop)
  funext j
  apply congrArg decode
  rw [←site_reply];unfold wire;rw [hmsg_direct];rfl

def scheduledSign (t:Table Vertex) (seeds:JointCells.Seeds) (m:Message) :
  OracleComp ScheduleSpec (Option (Bytes 2833)×Nat) := do
   let x:=BitVec.ofFin (seeds m)
   let stop←ScheduleSpec.query (.inr (m,x))
   let d←pickRead m x stop
   let (sig,cost)←countedLift t (afterSalt (familyAt t) d)
   pure (sig,scanBill 0 (2^25) stop+cost)

/-- A full signing request in the shared residual schedule preserves its returned
bytes and all SHA calls, including a failed full scan or a failed later layer. -/
theorem scheduled_sign (t:Table Vertex) (seeds:JointCells.Seeds) (h:Hash) (m:Message) :
 scheduleEval h (scheduledSign t seeds m)=
  let g:=Blind.canonical t decodePublic h
  let p:=Labelled.signer seeds (familyAt t) m
  (evalWithAnswerFn g p,calls g p) := by
  let g:=Blind.canonical t decodePublic h
  let x:=BitVec.ofFin (seeds m)
  have scanned:scheduleEval h (ScheduleSpec.query (.inr (m,x)))=costop h m x:=rfl
  simp only [scheduledSign,read_bind,scanned,pick_result,lift_bill]
  change (_,_)=(evalWithAnswerFn g (Labelled.signer seeds (familyAt t) m),calls g (Labelled.signer seeds (familyAt t) m))
  rw [signer_result,signer_bill]
  rw [cutoff_row,picked_plant]
  rfl
#print axioms scheduled_sign
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
