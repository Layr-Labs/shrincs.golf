import ShrincsGolfCandidate.F5_2871.SecCoverage
import ShrincsGolfCandidate.Caps2833.Security.JournalExperiment
import ShrincsGolfCandidate.Caps2833.Security.JournalKeys

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecCoverage (mean_indicator)
open CoinFamily PacketHybrid JointCells
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def clean (o:Output):Prop:=o.2.2=false ∧ o.1.1.1=some true
def keyFee (xs:List Query):ENNReal:=liftRate ((keys xs:ℚ)/2^128)

private def ind (e:Prop):ENNReal:=if e then 1 else 0
private theorem average {A:Type} (p:ProbComp A) (e:A→Prop):expectedValue p (fun x=>ind (e x))=Pr[e|p]:=mean_indicator p e

private theorem fixed (μ:ProbComp Output) :
 expectedValue ($ᵗ Keys) (fun k=>Pr[event k|μ])≤
 Pr[fun r=>r.2.2=true|μ]+Pr[clean|μ]+expectedValue μ (fun r=>keyFee r.1.1.2):=by
 simp only [←average,CoinFamily.flip ($ᵗ Keys) μ]
 rw [←expectedValue_add,←expectedValue_add]
 apply expectedValue_mono;intro r
 by_cases bad:r.2.2=true
 · simp only [ind,bad,if_true]
   apply le_trans (b:=1)
   · rw [mean_indicator];exact probEvent_le_one ..
   · exact (le_add_of_nonneg_right (zero_le)).trans (le_add_of_nonneg_right (zero_le))
 · have quiet:=Bool.eq_false_of_not_eq_true bad
   by_cases win:r.1.1.1=some true
   · have good:clean r:=⟨quiet,win⟩
     simp only [ind,bad,if_false,Bool.false_eq_true,good,if_true,zero_add]
     apply le_trans (b:=1) _ (le_add_of_nonneg_right (zero_le))
     rw [mean_indicator];exact probEvent_le_one ..
   · have neither:¬clean r:=fun yes=>win yes.2
     have eq (k:Keys):event k r↔Salt.EitherHit k r.1.1.2:=by simp only [event,quiet,Bool.false_eq_true,win,false_or]
     simp only [eq,ind,quiet,Bool.false_eq_true,neither,if_false,zero_add]
     exact (mean_indicator ($ᵗ Keys) (fun k=>Salt.EitherHit k r.1.1.2)).le.trans (one_key _)

abbrev Visible:Type:=(Option Bool×List Query)×Cache Vertex

open private expectedValue_map from ShrincsGolfCandidate.Caps2833.Security.Ledger in
private theorem query_fee [Fintype Vertex] [DecidableEq Vertex] [SampleableType (Table Vertex)]
 (t:Table Vertex) (p:OracleComp (Blind Vertex) Visible):
 expectedValue ((simulateQ (monitor t) p).run (fun _=>none,false)) (fun o=>keyFee o.1.1.2)=
 expectedValue (billed t p) (fun o=>keyFee o.1.1.2):=by
 let fee:Visible→ENNReal:=fun o=>keyFee o.1.2
 rw [←show expectedValue (Prod.fst <$> (simulateQ (monitor t) p).run (fun _=>none,false)) fee=_
       from expectedValue_map ..,monitor_projection,←billed_projection]
 exact expectedValue_map ..

/-- The measured physical win-or-private-key event splits into clean
acceptance, the exact billed hidden-label fee and the numbers of private
address candidates observed on that same execution. -/
theorem separated [Fintype Vertex] [DecidableEq Vertex] [SampleableType (Table Vertex)]
 (p:OracleComp (Blind Vertex) Visible):
 expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue ($ᵗ Keys)
   (fun k=>Pr[event k|(simulateQ (monitor t) p).run (fun _=>none,false)]))≤
 expectedValue ($ᵗ Table Vertex) (fun t=>Pr[clean|(simulateQ (monitor t) p).run (fun _=>none,false)])+
 expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue (billed t p) (fun o=>Blind.invoice o+keyFee o.1.1.2)):=by
 apply (expectedValue_mono _ (fun t=>fixed ((simulateQ (monitor t) p).run (fun _=>none,false)))).trans
 simp only [query_fee,expectedValue_add]
 have h:=from_empty p
 rw [probEvent_bind_eq_expectedValue,F5_2871.SecCoverage.mean_bind] at h
 calc _ ≤ (expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue (billed t p) Blind.invoice)+expectedValue ($ᵗ Table Vertex) (fun t=>Pr[clean|(simulateQ (monitor t) p).run (fun _=>none,false)]))+expectedValue ($ᵗ Table Vertex) (fun t=>expectedValue (billed t p) (fun o=>keyFee o.1.1.2)) :=add_le_add (add_le_add h le_rfl) le_rfl
      _ = _ :=by ac_rfl

#print axioms separated
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
