import ShrincsGolfCandidate.Caps2833.Security.SharedHybrid
import ShrincsGolfCandidate.Caps2833.Security.JointPlanted
import ShrincsGolfCandidate.Caps2833.Security.PlantScheme

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SharedCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecPlanting
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession PublicPlant
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

local instance vertex_finite : Finite Vertex:= by
  change Finite (PacketWords.SeedCoord⊕PublicPlant.Address)
  infer_instance
local instance table_type : Fintype (Blind.Table Vertex):=Fintype.ofFinite _

def plantedScore (D:Finset Query) (plan:Plan) (Q:Nat) : ℚ :=
 mean (fun z:Seeds=>mean (fun t:Blind.Table Vertex=>mean (fun base:Words D=>
   let labels:=familyAt t
   let h:=schemeHash D labels (publicAt t) base
   let steps:=eventCode plan Q (z,labels)
   indicator (QueryLimit.answer (evalWithAnswerFn h steps))+charged h steps)))

private theorem plant_public (D:Finset Query) (plan:Plan) (Q:Nat) :
  ideal D (eventCode plan Q) QueryLimit.answer=plantedScore D plan Q := by
   exact joint_score D schemeForest (eventCode plan Q) QueryLimit.answer

attribute [local irreducible] LabelSession.domain ideal eventCode plantedScore
/-- The measured physical game's probability is now expressed on a single joint
table for all hidden sites, after conditioning only on a public deterministic plan.
All SHA costs through the Q cutoff and the one packet fee are retained. -/
theorem counted_public_planted (cert:Runs) (a:Adversary sizes) (Q:Nat) :
 Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
 expectedValue (sample a) (fun plan=>liftRate (plantedScore (LabelSession.domain a) plan Q+invoice)) := by
   exact (counted_public_hybrid cert a Q).trans_eq (congrArg (expectedValue (sample a))
     (funext fun plan=>congrArg (fun r:ℚ=>liftRate (r+invoice)) (plant_public _ plan Q)))

#print axioms counted_public_planted
end
end ShrincsGolfCandidate.Caps2833.Security.SharedCoins
