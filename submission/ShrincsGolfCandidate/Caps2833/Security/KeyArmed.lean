import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.SharedPlanted

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.KeySwitch
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist GameLog F5_2871.SecPlanting F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells CoinFamily LabelSession PublicPlant PacketWords SharedCoins
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

local instance vertex_finite : Finite Vertex:= by
  change Finite (SeedCoord⊕PublicPlant.Address)
  infer_instance
local instance table_type : Fintype (Blind.Table Vertex):=Fintype.ofFinite _
local instance fn_family : Fintype (SeedCoord→Fin Logical.ChainSize):=Fintype.ofFinite _
local instance addr_fam : Fintype (PublicPlant.Address→Fin Logical.ChainSize):=Fintype.ofFinite _
local instance coord_words : Fintype (Words SeedCoord):=Fintype.ofFinite _

def payoff (E:Finset Query) (plan:Plan) (Q:Nat):ℚ:=
 mean (fun z:Seeds=>mean (fun t:Blind.Table Vertex=>mean (fun b:Words E=>mean (fun k:Keys=>
    indicator (flag k (schemeHash E (familyAt t) (publicAt t) b) (eventCode plan Q (z,familyAt t)) QueryLimit.answer)))))

attribute [local irreducible] mean evalWithAnswerFn circuit F5_2871.SecTransfer.extend Circuit.overlay eventCode
open private transpose3 for_tables from ShrincsGolfCandidate.Caps2833.Security.PlantedAverage in
open private same_mean from ShrincsGolfCandidate.Caps2833.Security.JointPlanted in
theorem armed (E:Finset Query) (inc:∀k x,loc k x∈E) (plan:Plan) (Q:Nat):
 real E inc (eventCode plan Q) QueryLimit.answer ≤ payoff E plan Q+invoice:=by
 apply (finite E inc (fun z l=>eventCode plan Q (z,l)) QueryLimit.answer).trans_eq
 apply congrArg (·+invoice)
 let f (z:Seeds) (l:Family) (h:Hash):=mean (fun k:Keys=>indicator (flag k h (eventCode plan Q (z,l)) QueryLimit.answer))
 rw [transpose3 (fun b z l=>f z l (PacketHybrid.extend E b))]
 unfold payoff
 apply congrArg mean;funext z
 let score (l:Family) (g:Words PublicPlant.Address):=mean (fun b:Words E=>f z l (schemeHash E l g b))
 calc
   _ = mean (fun l:Family=>mean (score l)) := by
       apply congrArg mean;funext l
       refine (for_tables E (circuit E (labelStart l) (schemeForest l)) (f z l)).trans ?_
       apply same_mean;intro g;apply same_mean;intro b;rfl
   _ = mean (fun t:Blind.Table Vertex=>score (familyAt t) (publicAt t)) :=(table_average score).symm
   _ = _ := by apply same_mean;intro t;apply same_mean;intro b;rfl

attribute [local irreducible] LabelSession.domain CoinFamily.real CoinFamily.liftRate payoff

open private fresh_mean from ShrincsGolfCandidate.Caps2833.Security.SharedHybrid in
/-- Stronger physical reduction: the hidden secret is sampled once, and
winning or guessing either half is a single indicator in the complete
planted game. Only packet normalization is charged outside the event. -/
theorem counted (cert:Runs) (a:Adversary sizes) (Q:Nat):
 Pr[fun z=>z.1=true ∧ z.2≤Q | submission.securityExperiment a] ≤
 expectedValue (sample a) (fun plan=>liftRate (payoff (LabelSession.domain a) plan Q+invoice)):=by
 apply (counted_shared cert a Q).trans
 unfold publicExperiment
 rw [probEvent_bind_eq_expectedValue]
 apply expectedValue_mono;intro plan
 refine (fresh_mean (LabelSession.domain a) (domain_spec a).2.1 plan Q).le.trans ?_
 exact lift_mono (armed (LabelSession.domain a) (domain_spec a).2.1 plan Q)

#print axioms counted
end
end ShrincsGolfCandidate.Caps2833.Security.KeySwitch
