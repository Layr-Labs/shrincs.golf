import ShrincsGolfCandidate.Caps2833.Security.ScheduledPhysical

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Signer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev AtomicSpec:=HashSpec+(Message →ₒ (Advance.Answer×Option Nat))

def atomHandler:QueryImpl AtomicSpec (OracleComp SeedSpec)
 | .inl r=>SeedSpec.query (.inl (.inl r))
 | .inr m=>do
   let seed←SeedSpec.query (.inr m)
   let x:=BitVec.ofFin seed
   let stop←SeedSpec.query (.inl (.inr (m,x)))
   pure (x,stop)

def ordinary:QueryImpl ScheduleSpec (OracleComp AtomicSpec)
 | .inl r=>AtomicSpec.query (.inl r)
 | .inr _=>pure none

def toAtomic {A:Type} (p:OracleComp ScheduleSpec A):OracleComp AtomicSpec A:=simulateQ ordinary p

open private schedHash from ShrincsGolfCandidate.Caps2833.Security.SaltLift in
private theorem ordinary_lift {A:Type} (t:Table Vertex) (p:OracleComp HashSpec A) :
 simulateQ atomHandler (toAtomic (countedLift t p))=promote (countedLift t p) := by
   induction p using OracleComp.inductionOn with
   | pure x=>rfl
   | query_bind q tail ih=>
     cases old:siteReply t q with
     | none=>
       simp only [countedLift,construct_query_bind,schedHash,old,toAtomic,promote,simulateQ_bind,simulateQ_spec_query,ordinary,atomHandler,simulateQ_pure]
       apply bind_congr;intro x
       exact congrArg (fun h:OracleComp SeedSpec (A×Nat)=>h >>=fun v=>pure (v.1,1+v.2)) (ih x)
     | some v=>
       simp only [countedLift,construct_query_bind,schedHash,old,pure_bind,toAtomic,promote,simulateQ_bind,simulateQ_pure]
       exact congrArg (fun h:OracleComp SeedSpec (A×Nat)=>h >>=fun z=>pure (z.1,1+z.2)) (ih v)

private theorem ordinary_pick (m:Message) (x:Advance.Answer) (j:Option Nat):
 simulateQ atomHandler (toAtomic (pickRead m x j))=promote (pickRead m x j) := by
 cases j with
 | none=>rfl
 | some k=>simp only [toAtomic,promote,pickRead,simulateQ_bind,simulateQ_spec_query,ordinary,atomHandler,simulateQ_pure]

def atomSign (t:Table Vertex) (m:Message):OracleComp AtomicSpec (Option (Bytes 2833)×Nat):=do
 let (x,stop)←AtomicSpec.query (.inr m)
 let d←toAtomic (pickRead m x stop)
 let (sig,cost)←toAtomic (countedLift t (afterSalt (familyAt t) d))
 pure (sig,scanBill 0 (2^25) stop+cost)

theorem atom_sign (t:Table Vertex) (m:Message):
 simulateQ atomHandler (atomSign t m)=signSeedProgram t m := by
   simp only [atomSign,signSeedProgram,simulateQ_bind,simulateQ_spec_query,atomHandler,bind_assoc,pure_bind,simulateQ_pure,ordinary_pick,ordinary_lift]

def atomActions {A:Type} (t:Table Vertex) (p:OracleComp API A):CounterState→OracleComp AtomicSpec (A×CounterState):=
 OracleComp.construct (fun a s=>pure (a,s)) (fun q _ next s=>match q with
    | .inl req =>do
      let out←toAtomic (countedLift t (HashSpec.query req))
      next out.1 (s.1,s.2+1)
    | .inr msg =>do
      let out←atomSign t msg
      next out.1 (s.1++[⟨msg,out.1⟩],s.2+out.2)) p

theorem atom_actions {A:Type} (t:Table Vertex) (p:OracleComp API A) (s:CounterState):
 simulateQ atomHandler (atomActions t p s)=seedActions t p s := by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rfl
 | query_bind q tail ih=>
    cases q <;>simp only [atomActions,seedActions,construct_query_bind,simulateQ_bind,ordinary_lift,atom_sign]
    all_goals exact bind_congr (fun o=>ih _ _)

def atomicGame (t:Table Vertex) (plan:Plan):OracleComp AtomicSpec (Bool×Nat):=do
 let root←toAtomic (countedLift t (Labelled.publicKey (familyAt t)))
 let out←atomActions t (plan root.1) ([],root.2)
 toAtomic (finishSchedule t root.1 out)

private theorem ordinary_finish (t:Table Vertex) (pk:PublicKey) (out:Option (Forgery sizes)×CounterState):
 simulateQ atomHandler (toAtomic (finishSchedule t pk out))=promote (finishSchedule t pk out) := by
 rcases out with ⟨(_|f),state⟩
 · rfl
 · simp only [finishSchedule,toAtomic,promote,simulateQ_bind,simulateQ_pure]
   rw [show simulateQ atomHandler (simulateQ ordinary (countedLift t (verifier f.message pk f.signature)))=_ from ordinary_lift _ _]
   rfl

/-- In the actual game the salt request and its whole signing search are adjacent
and refer to the same message. Every other operation is an addressed raw query. -/
theorem atom_game (t:Table Vertex) (plan:Plan):
 simulateQ atomHandler (atomicGame t plan)=seedGame t plan := by
 simp only [atomicGame,seedGame,simulateQ_bind,ordinary_lift,atom_actions,ordinary_finish]

#print axioms atom_game
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
