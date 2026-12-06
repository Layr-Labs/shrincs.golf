import ShrincsGolfCandidate.Caps2833.Security.JournalWin
import ShrincsGolfCandidate.Caps2833.Security.JournalBound
import ShrincsGolfCandidate.Caps2833.Security.GoodCounted

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecPlanting F5_2871.SecTransfer ProbeOrder ResidualCoins CoinFamily JointCells PacketHybrid
open F5Caps2833.OracleSites F5Caps2833.PublicOracle
open scoped Classical ENNReal
open GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

local instance vertex_finite : Finite Vertex:=by change Finite (PacketWords.SeedCoord⊕PublicPlant.Address);infer_instance
local instance vert_dec : DecidableEq Vertex:=Classical.decEq _
local instance table_type : Fintype (Blind.Table Vertex):=Fintype.ofFinite _
local instance label_sampler : SampleableType (Table Vertex):=@SampleableType.ofFintype _ table_type ⟨fun _=>(0,0)⟩
local instance addr_fam : Fintype (PublicPlant.Address→Fin Logical.ChainSize):=Fintype.ofFinite _
local instance coord_words : Fintype (Words PacketWords.SeedCoord):=Fintype.ofFinite _

/-- The declared SHA bad flag, exact capped verifier acceptance, and the two
private-key guesses are observed on the same ledger and public transcript. -/
def rate (E:Finset Query) (plan:SharedCoins.Plan) (Q:Nat):ENNReal:=
 expectedValue ($ᵗ Seeds) (fun z=>expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue ($ᵗ Keys) (fun k=>
 Pr[event k | (simulateQ (monitor t) (program E (completeGame z plan) Q)).run (fun _=>none,false)])))

open private mean_nonneg from ShrincsGolfCandidate.Caps2833.Security.SharedHybrid in
private theorem scored (E:Finset Query) (plan:SharedCoins.Plan) (Q:Nat):
 liftRate (KeySwitch.payoff E plan Q) =
 expectedValue ($ᵗ Seeds) (fun z=>expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue ($ᵗ Keys) (fun k=>
 Pr[actual E t z plan Q k | $ᵗ Words E]))) :=by
 let f (z:Seeds) (t:Table Vertex) (b:Words E) (k:Keys):ℚ:=indicator (decide (actual E t z plan Q k b))
 have fpos z t b k:0≤f z t b k:=by unfold f indicator;split <;>decide
 have one z t k:Pr[actual E t z plan Q k | $ᵗ Words E]=expectedValue ($ᵗ Words E) (fun b=>liftRate (f z t b k)):=by
   simp only [f,indicator,liftRate,probEvent_eq_tsum_ite,expectedValue,decide_eq_true_eq]
   apply tsum_congr;intro b;by_cases yes:actual E t z plan Q k b <;>simp [yes]
 simp only [one]
 have moved z t:=CoinFamily.flip ($ᵗ Keys) ($ᵗ Words E) (fun k b=>liftRate (f z t b k))
 simp only [moved,CoinFamily.uniform _ (fpos _ _ _),CoinFamily.uniform _ (fun b=>mean_nonneg _ (fpos _ _ b)),
   CoinFamily.uniform _ (fun t=>mean_nonneg _ (fun b=>mean_nonneg _ (fpos _ t b))),
   CoinFamily.uniform _ (fun z=>mean_nonneg _ (fun t=>mean_nonneg _ (fun b=>mean_nonneg _ (fpos z t b))))]
 have flagE z t b k : f z t b k=indicator (KeySwitch.flag k (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)) QueryLimit.answer):=by
   unfold f actual
   cases KeySwitch.flag k (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)) QueryLimit.answer <;>simp
 have funEq : f=(fun z t b k=>indicator (KeySwitch.flag k (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)) QueryLimit.answer)) := funext (fun z=>funext (fun t=>funext (fun b=>funext (flagE z t b))))
 rw [funEq];rfl

private theorem payoff_bound (E:Finset Query) (all:structuredQueries⊆E) (plan:SharedCoins.Plan) (Q:Nat):
 liftRate (KeySwitch.payoff E plan Q)≤rate E plan Q:=by
 rw [scored];unfold rate;exact expectedValue_mono _ (fun z=>expectedValue_mono _ (fun t=>expectedValue_mono _ (fun k=>joint E all t z plan Q k)))

attribute [local irreducible] LabelSession.domain CoinFamily.liftRate KeySwitch.payoff rate
open private expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger in
theorem original (cert:LabelSession.Runs) (a:Adversary sizes) (Q:Nat):
 Pr[fun v=>v.1=true ∧ v.2≤Q | submission.securityExperiment a] ≤
 expectedValue (SharedCoins.sample a) (fun plan=>rate (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q)+
 liftRate F5Caps2833.PublicOracle.invoice+FAILURE:=by
 apply (NoFailedSessions.physical_counted cert a Q).trans
 apply add_le_add _ le_rfl
 calc _ ≤ expectedValue (SharedCoins.sample a) (fun plan=>rate (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q+liftRate F5Caps2833.PublicOracle.invoice) :=by
        apply expectedValue_mono;intro plan
        apply le_trans _ (add_le_add (payoff_bound _ (LabelSession.domain_spec a).2.2.1 _ Q) le_rfl)
        unfold liftRate;rw [Rat.cast_add];exact ENNReal.ofReal_add_le ..
      _ = _ :=by rw [expectedValue_add,expectedValue_const]

#print axioms original
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
