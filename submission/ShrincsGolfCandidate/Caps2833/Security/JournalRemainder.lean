import ShrincsGolfCandidate.Caps2833.Security.JournalCharges

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open CoinFamily PacketHybrid JointCells
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

attribute [local instance] Journal.vertex_finite Journal.vert_dec Journal.table_type Journal.label_sampler
local instance obs_vertex_type : Fintype Vertex:=Fintype.ofFinite _

def digestSeen (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects Bool) (Q:Nat) (g:Raw E):Prop:=
 ∃q∈(Hazard.eval g (Hazard.whole E t p Q)).1.1.2,Hydrate.digestRisk t (Hydrate.forestRoot t) (Hazard.base E g) q

def pending (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects Bool) (Q:Nat):ENNReal:=
 Pr[fun g:Raw E=>clean (Hazard.eval g (Hazard.whole E t p Q)) ∧ ¬digestSeen E t p Q g|$ᵗ Raw E]

abbrev Billed:=Visible×Nat
def used (v:Billed):ENNReal:=Blind.invoice v+keyFee v.1.1.2+Hazard.charged v.1.1.2

private theorem quiet (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects Bool) (Q:Nat):
 Pr[clean|(simulateQ (monitor t) (program E p Q)).run (fun _=>none,false)] ≤ pending E t p Q+
     expectedValue (billed t (program E p Q)) (fun v=>Hazard.charged v.1.1.2):=by
 have law:=Journal.law E t p Q
 simp only [Hazard.whole_eq,←map_eq_pure_bind] at law
 rw [probEvent_def,←law,←probEvent_def,probEvent_map]
 let residual:=fun g:Raw E=>clean (Hazard.eval g (Hazard.whole E t p Q)) ∧ ¬digestSeen E t p Q g
 apply (probEvent_mono (q:=fun g:Raw E=>residual g ∨ digestSeen E t p Q g) _).trans
 · exact (probEvent_or_le _ _ _).trans (add_le_add le_rfl (Hazard.digest_charged E t p Q))
 · intro g _ win
   by_cases e:digestSeen E t p Q g
   · exact Or.inr e
   · exact Or.inl ⟨win,e⟩

def averaged (score:Seeds→Table Vertex→ENNReal):ENNReal:=
 expectedValue ($ᵗ Seeds) (fun z=>expectedValue ($ᵗ Table Vertex) (score z))

theorem rate_residual (E:Finset Query) (plan:SharedCoins.Plan) (Q:Nat):
 rate E plan Q≤averaged (fun z t=>pending E t (completeGame z plan) Q)+
 averaged (fun z t=>expectedValue (billed t (program E (completeGame z plan) Q)) used):=by
 unfold rate averaged
 rw [←expectedValue_add]
 apply expectedValue_mono;intro z
 let p:=completeGame z plan
 apply (separated (program E p Q)).trans
 have s:=expectedValue_mono ($ᵗ Table Vertex) (fun t=>quiet E t p Q)
 apply (add_le_add s le_rfl).trans
 change _ ≤ (expectedValue ($ᵗ Table Vertex) (fun t=>pending E t p Q)) + expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue (billed t (program E p Q)) (fun v=>Blind.invoice v+keyFee v.1.1.2+Hazard.charged v.1.1.2))
 simp only [expectedValue_add]
 have shuffle (a b c d:ENNReal):(a+b)+(c+d)=a+((c+d)+b):=by ac_rfl
 exact (shuffle _ _ _ _).le

def remaining (E:Finset Query) (plan:SharedCoins.Plan) (Q:Nat):Prop:=
 averaged (fun z t=>pending E t (completeGame z plan) Q)≤
 averaged (fun z t=>expectedValue (billed t (program E (completeGame z plan) Q)) (fun v=>saltFee v.1.1.2))+
 (Q:ENNReal)*occupancyFee

open private expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger in
theorem rate_of_remaining (E:Finset Query) (plan:SharedCoins.Plan) (Q:Nat) (actual:remaining E plan Q):
 rate E plan Q≤(Q:ENNReal)*publicFee+(Q:ENNReal)*occupancyFee:=by
 apply (rate_residual E plan Q).trans
 refine (add_le_add actual le_rfl).trans ?_
 unfold averaged
 let N:=fun z t=>billed t (program E (completeGame z plan) Q)
 have total' (z:Seeds) (t:Table Vertex):expectedValue (N z t) (fun v=>used v+saltFee v.1.1.2)≤(Q:ENNReal)*publicFee:=by
   rw [←expectedValue_const (p:=N z t) ((Q:ENNReal)*publicFee)]
   apply expectedValue_mono_of_support
   intro v mem;exact shared_bound _ _ _ _ _ mem
 have total:=expectedValue_mono ($ᵗ Seeds) (fun z=>expectedValue_mono ($ᵗ Table Vertex) (fun t=>total' z t))
 simp only [expectedValue_add,expectedValue_const,N] at total
 calc _ = _ :=by rw [add_right_comm,add_assoc];ac_rfl
      _ ≤ _ :=add_le_add total le_rfl

#print axioms rate_of_remaining
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
