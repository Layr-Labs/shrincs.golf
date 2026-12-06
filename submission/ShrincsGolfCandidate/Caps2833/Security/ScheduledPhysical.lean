import ShrincsGolfCandidate.Caps2833.Security.PledgedOnline
import ShrincsGolfCandidate.Caps2833.Security.ScheduledGame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem rows_inside (E:Finset Query) (all:structuredQueries⊆E):withinRow E := by
 intro m x i _
 apply all
 apply (mem_structuredQueries _).2
 exact (by decide : 0<7)

/-- The winning bit and every compulsory hash charge in a fixed public strategy
have the same law when the residual SHA table is filled online and an independent
accepted sample is allocated at each genuine signing call. The continuation may
inspect the whole residual table, including the table of already-paid key guesses. -/
theorem scheduled_physical {A:Type} (E:Finset Query) (all:structuredQueries⊆E)
 (t:Table Vertex) (seeds:JointCells.Seeds) (plan:Plan) (k:(Bool×Nat)→Hash→ProbComp A):
 𝒮[($ᵗ Words E) >>=fun b=>
     let h:=extend E ∅ b
     let g:=Blind.canonical t decodePublic h
     let p:=publicCode plan (seeds,familyAt t)
     k (evalWithAnswerFn g p,calls g p) h]=
 𝒮[allotted E (complete t seeds plan) ∅ >>=fun v=>
      ($ᵗ Words E) >>=fun b=>k v.1 (extend E v.2 b)] := by
   simp_rw [← complete_game t seeds _ plan]
   refine (schedule_law E (rows_inside E all) (complete t seeds plan) ∅ k).trans ?_
   exact congrArg (fun μ=>μ >>=fun v=>
     𝒮[($ᵗ Words E) >>=fun b=>k v.1 (extend E v.2 b)]) (allot_law E (complete t seeds plan) ∅).symm
     |> fun h=>by simpa only [evalSPMF_bind] using h

#print axioms scheduled_physical
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Signer F5_2871.SecTransfer
open PublicPlant Blind SharedCoins GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev SaltSource:=Message →ₒ Fin (2^256)
abbrev SeedSpec:=ScheduleSpec + SaltSource
def promote {A:Type} (p:OracleComp ScheduleSpec A):OracleComp SeedSpec A:=
  simulateQ (fun q=> (SeedSpec.query (.inl q) : OracleComp SeedSpec _)) p
def inserted (seeds:JointCells.Seeds):QueryImpl SeedSpec (OracleComp ScheduleSpec)
 | .inl q=>ScheduleSpec.query q
 | .inr m=>pure (seeds m)

def projectSeeds {A:Type} (seeds:JointCells.Seeds) (p:OracleComp SeedSpec A):OracleComp ScheduleSpec A:=
 simulateQ (inserted seeds) p

theorem promote_id {A:Type} (seeds:JointCells.Seeds) (p:OracleComp ScheduleSpec A):
 projectSeeds seeds (promote p)=p := by
   induction p using OracleComp.inductionOn with
   | pure a=>rfl
   | query_bind q tail ih=>
     simp only [projectSeeds,promote,simulateQ_bind,simulateQ_spec_query,inserted]
     exact bind_congr (fun y=>ih y)

def signSeedProgram (t:Table Vertex) (m:Message):OracleComp SeedSpec (Option (Bytes 2833)×Nat):=do
 let seed←SeedSpec.query (.inr m)
 let x:=BitVec.ofFin seed
 let stop←SeedSpec.query (.inl (.inr (m,x)))
 let d←promote (pickRead m x stop)
 let (sig,cost)←promote (countedLift t (afterSalt (familyAt t) d))
 pure (sig,scanBill 0 (2^25) stop+cost)

theorem sign_seed (t:Table Vertex) (m:Message) (seeds:JointCells.Seeds):
 projectSeeds seeds (signSeedProgram t m)=scheduledSign t seeds m := by
   simp only [signSeedProgram,projectSeeds,simulateQ_bind,simulateQ_spec_query,inserted,pure_bind,simulateQ_pure,scheduledSign]
   apply bind_congr;intro j
   rw [show simulateQ (inserted seeds) (promote (pickRead _ _ j))=_ from promote_id seeds _]
   apply bind_congr;intro o
   rw [show simulateQ (inserted seeds) (promote (countedLift t (afterSalt (familyAt t) o)))=_ from promote_id seeds _]

def seedActions {A:Type} (t:Table Vertex) (p:OracleComp API A) :
 CounterState→OracleComp SeedSpec (A×CounterState) :=
  OracleComp.construct (fun a s=>pure (a,s)) (fun q _ next s=>match q with
    | .inl req =>do
      let out←promote (countedLift t (HashSpec.query req))
      next out.1 (s.1,s.2+1)
    | .inr msg =>do
      let out←signSeedProgram t msg
      next out.1 (s.1++[⟨msg,out.1⟩],s.2+out.2)) p

theorem action_seed {A:Type} (t:Table Vertex) (seeds:JointCells.Seeds) (p:OracleComp API A) (s:CounterState):
 projectSeeds seeds (seedActions t p s)=scheduleActions t seeds p s := by
   induction p using OracleComp.inductionOn generalizing s with
   | pure a=>rfl
   | query_bind q tail ih=>
     cases q with
     | inl req=>
       simp only [seedActions,scheduleActions,construct_query_bind,projectSeeds,simulateQ_bind]
       rw [show simulateQ (inserted seeds) (promote (countedLift t (HashSpec.query req)))=_ from promote_id seeds _]
       exact bind_congr (fun x=>ih _ _)
     | inr m=>
       simp only [seedActions,scheduleActions,construct_query_bind,projectSeeds,simulateQ_bind]
       rw [show simulateQ (inserted seeds) (signSeedProgram t m)=_ from sign_seed t m seeds]
       exact bind_congr (fun x=>ih _ _)

/-- The only access to the private message-indexed salt table in the entire
adaptive game is at a real call to sign that very message. -/
def seedGame (t:Table Vertex) (plan:Plan):OracleComp SeedSpec (Bool×Nat):=do
 let root←promote (countedLift t (Labelled.publicKey (familyAt t)))
 let out←seedActions t (plan root.1) ([],root.2)
 promote (finishSchedule t root.1 out)

theorem seed_game (t:Table Vertex) (plan:Plan) (seeds:JointCells.Seeds):
 projectSeeds seeds (seedGame t plan)=complete t seeds plan := by
   simp only [seedGame,complete,projectSeeds,simulateQ_bind]
   rw [show simulateQ (inserted seeds) (promote (countedLift t (Labelled.publicKey (familyAt t))))=_ from promote_id seeds _]
   apply bind_congr;intro root
   rw [show simulateQ (inserted seeds) (seedActions t (plan root.1) ([],root.2))=_ from action_seed t seeds _ _]
   exact bind_congr (fun out=>promote_id seeds _)

#print axioms seed_game
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end
