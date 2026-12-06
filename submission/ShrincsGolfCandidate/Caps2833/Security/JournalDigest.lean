import ShrincsGolfCandidate.Caps2833.Security.AdaptiveHazard

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hazard
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped ENNReal Classical
open private expectedValue_const from ShrincsGolfCandidate.Caps2833.Security.Ledger
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def base (E:Finset Query) (g:Raw E):Hash:=fun q=>(asHash E g q).1
def risk (E:Finset Query) (t:Table Vertex) (g:Raw E) (i:E):Prop:=Hydrate.digestRisk t (Hydrate.forestRoot t) (base E g) i
def fee (q:Query):ENNReal:=if Fence.tag q=36 then ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) else 0

private theorem update (E:Finset Query) (c:Seen E) (g:Raw E) (i:E) (v:Sample):
 base E (table (Function.update c i (some v)) g)=Function.update (base E (table c g)) i.val v.1:=by
 funext q;by_cases eq:q=i.val
 · subst q;simp only [base,asHash,dif_pos i.property,table,Function.update_self,Option.getD_some]
 · rw [Function.update_of_ne eq]
   by_cases inside:q∈E
   · have ne:(⟨q,inside⟩:E)≠i:=fun u=>eq (congrArg Subtype.val u)
     simp only [base,asHash,dif_pos inside,table,Function.update_of_ne ne]
   · simp only [base,asHash,dif_neg inside]

private theorem draw (t:Table Vertex) (h:Hash) (q:Query):
 Pr[fun v:Sample=>Hydrate.digestRisk t (Hydrate.forestRoot t) (Function.update h q v.1) q|$ᵗ Sample]≤fee q:=by
 let test:=fun v:Dig=>Hydrate.digestRisk t (Hydrate.forestRoot t) (Function.update h q v) q
 have law:Pr[fun v:Sample=>test v.1|$ᵗ Sample]=Pr[test|$ᵗ Dig]:=by
   rw [←show Pr[test|Prod.fst <$> ($ᵗ Sample)]=Pr[fun v:Sample=>test v.1|$ᵗ Sample] from probEvent_map ..]
   rw [probEvent_def,evalSPMF_map_fst_uniformSample_prod,←probEvent_def]
 change Pr[fun v:Sample=>test v.1|$ᵗ Sample]≤_
 rw [law]
 by_cases tag:Fence.tag q=36
 · simp only [fee,tag,if_true]
   cases a:Hydrate.parseDigest q with
   | none=>have impossible:Pr[test|$ᵗ Dig]=0:=by
             apply probEvent_eq_zero_iff.mpr;intro v _;simp [test,Hydrate.digestRisk,a]
           rw [impossible];exact zero_le
   | some d=>simpa only [test,Hydrate.digestRisk,a] using WotsFresh.one h
                  (Hydrate.layerWire d.pos d.layer (Hydrate.fixedChild t (Hydrate.forestRoot t) d.pos d.layer))
                  (params (route d.pos) d.layer.val) (Hydrate.firstSibling t d.pos d.layer) q
 · have impossible:Pr[test|$ᵗ Dig]=0:=by
     apply probEvent_eq_zero_iff.mpr
     intro v _ hit;exact tag (Hydrate.digest_tag_of_risk t _ _ q hit)
   rw [impossible];exact zero_le

theorem priced (E:Finset Query) (t:Table Vertex):Price E (risk E t) (fun i=>fee i.val):=by
 intro c i fresh
 rw [←F5_2871.SecCoverage.mean_indicator]
 let f:=fun (v:Sample) (g:Raw E)=>if risk E t g i then (1:ENNReal) else 0
 change expectedValue ($ᵗ Raw E) (fun g=>f ((table c g) i) (table c g))≤_
 rw [opened E c i fresh f,CoinFamily.flip]
 refine (expectedValue_mono _ (fun g=>?_)).trans_eq (expectedValue_const (fee i.val))
 simpa only [f,risk,update,F5_2871.SecCoverage.mean_indicator] using draw t (base E (table c g)) i.val

/-- An adversary can visit any number of digest sites, before or after their
first signing. Only tag 36 pays the projected-target fee. -/
theorem digest_event {A:Type} {E:Finset Query} (t:Table Vertex) (p:OracleComp (Read E) A):
 Pr[fun g=>∃i∈visited g p,risk E t g i|$ᵗ Raw E]≤expectedValue ($ᵗ Raw E) (fun g=>bill (fun i=>fee i.val) g p):=
 event _ _ (priced E t) p

#print axioms digest_event
end
end ShrincsGolfCandidate.Caps2833.Security.Hazard
