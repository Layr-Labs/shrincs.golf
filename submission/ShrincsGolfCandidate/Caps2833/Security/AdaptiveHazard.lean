import ShrincsGolfCandidate.Caps2833.Security.JournalSeparation
import ShrincsGolfCandidate.Caps2833.Security.WotsInvoice

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hazard
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped ENNReal Classical
open private expectedValue_bind expectedValue_pure expectedValue_const same_mean from ShrincsGolfCandidate.Caps2833.Security.Ledger
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
noncomputable section

abbrev Read (E:Finset Query):=E →ₒ Sample

def visited {A:Type} {E:Finset Query} (g:Raw E) (p:OracleComp (Read E) A):List E:=
 OracleComp.construct (fun _=>[]) (fun i _ next=>i::next (g i)) p

def bill {A:Type} {E:Finset Query} (fee:E→ENNReal) (g:Raw E) (p:OracleComp (Read E) A):ENNReal:=
 ((visited g p).map fee).sum

def harm {A:Type} {E:Finset Query} (bad:Raw E→E→Prop) (g:Raw E) (p:OracleComp (Read E) A):Seen E→ENNReal:=
 OracleComp.construct (fun _ _=>0) (fun i _ next c=>
 match c i with
 | some _=>next (g i) c
 | none=>(if bad g i then 1 else 0)+next (g i) (Function.update c i (some (g i)))) p

theorem opened (E:Finset Query) (c:Seen E) (i:E) (fresh:c i=none) (F:Sample→Raw E→ENNReal):
 expectedValue ($ᵗ Raw E) (fun x=>F ((table c x) i) (table c x))=
 expectedValue ($ᵗ Sample) (fun v=>expectedValue ($ᵗ Raw E) (fun x=>F v (table (Function.update c i (some v)) x))):=by
 let k (v:Sample) (g:Raw E):ProbComp (Sample×Raw E):=pure (v,g)
 have law:=same_mean (openAt E c i fresh k) (fun x=>F x.1 x.2)
 simpa only [k,expectedValue_bind,expectedValue_pure] using law

def Price (E:Finset Query) (bad:Raw E→E→Prop) (fee:E→ENNReal):Prop:=
 ∀(c:Seen E) (i:E),c i=none→Pr[fun x=>bad (table c x) i|$ᵗ Raw E]≤fee i

/-- Each paid event may depend on the complete fixed table. Subsequent
decisions may use only the words already read, and repeated addresses reuse
their original answers and incur no second event. -/
theorem budget {A:Type} {E:Finset Query} (bad:Raw E→E→Prop) (fee:E→ENNReal) (priced:Price E bad fee)
 (p:OracleComp (Read E) A) (c:Seen E):
 expectedValue ($ᵗ Raw E) (fun g=>harm bad (table c g) p c)≤
 expectedValue ($ᵗ Raw E) (fun g=>bill fee (table c g) p):=by
 induction p using OracleComp.inductionOn generalizing c with
 | pure x=>simp only [harm,bill,visited,construct_pure,List.map_nil,List.sum_nil,le_refl]
 | query_bind i tail ih=>
   have add (g:Raw E):bill fee g ((Read E).query i >>= tail)=fee i+bill fee g (tail (g i)):=rfl
   simp only [add,expectedValue_add,expectedValue_const]
   cases old:c i with
   | some v=>
     have val (g:Raw E):(table c g) i=v:=by simp [table,old]
     simp only [harm,construct_query_bind,old,val]
     exact (ih v c).trans (le_add_self)
   | none=>
     simp only [harm,construct_query_bind,old,expectedValue_add,F5_2871.SecCoverage.mean_indicator]
     apply add_le_add (priced c i old)
     change expectedValue ($ᵗ Raw E) (fun x=>harm bad (table c x) (tail ((table c x) i)) (Function.update c i (some ((table c x) i))))≤_
     rw [opened E c i old (fun v g=>harm bad g (tail v) (Function.update c i (some v))),
         opened E c i old (fun v g=>bill fee g (tail v))]
     exact expectedValue_mono _ fun v=>ih v _

theorem reached {A:Type} {E:Finset Query} (bad:Raw E→E→Prop) (g:Raw E) (p:OracleComp (Read E) A) (c:Seen E)
 (hit:∃i∈visited g p,c i=none ∧ bad g i):1≤harm bad g p c:=by
 induction p using OracleComp.inductionOn generalizing c with
 | pure a=>obtain ⟨i,no,_,_⟩:=hit;cases no
 | query_bind i tail ih=>
   rcases hit with ⟨j,hj,hc,risk⟩
   change j∈i::visited g (tail (g i)) at hj
   simp only [harm,construct_query_bind]
   by_cases eq:j=i
   · subst j;rw [hc,if_pos risk];exact le_self_add
   · have tailHit: j∈visited g (tail (g i)):=List.mem_cons.mp hj |>.resolve_left eq
     split
     · exact ih (g i) c ⟨j,tailHit,hc,risk⟩
     · exact (ih (g i) _ ⟨j,tailHit,by simpa only [Function.update_of_ne eq] using hc,risk⟩).trans le_add_self

theorem event {A:Type} {E:Finset Query} (bad:Raw E→E→Prop) (fee:E→ENNReal) (priced:Price E bad fee)
 (p:OracleComp (Read E) A):
 Pr[fun g=>∃i∈visited g p,bad g i|$ᵗ Raw E]≤expectedValue ($ᵗ Raw E) (fun g=>bill fee g p):=by
 rw [←F5_2871.SecCoverage.mean_indicator]
 apply le_trans _ (budget bad fee priced p (fun _=>none))
 apply expectedValue_mono;intro g
 split
 · rename_i h;obtain ⟨i,hi,e⟩:=h;exact reached bad g p _ ⟨i,hi,rfl,e⟩
 · exact zero_le

#print axioms event
end
end ShrincsGolfCandidate.Caps2833.Security.Hazard
