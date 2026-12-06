import ShrincsGolfCandidate.Caps2833.Security.JournalMachine

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hazard
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open scoped ENNReal Classical
open private expectedValue_map same_mean from ShrincsGolfCandidate.Caps2833.Security.Ledger
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def charged (qs:List Query):ENNReal:=(Journal.wots qs:ENNReal)*ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ)

theorem sum_fee (qs:List Query):(qs.map fee).sum=charged qs:=by
 induction qs with
 | nil=>simp [charged,Journal.wots]
 | cons q qs ih=>
   rw [List.map_cons,List.sum_cons,ih]
   by_cases e:Fence.tag q=36
   · have yes:(Fence.tag q==36)=true:=beq_iff_eq.mpr e
     simp only [fee,if_pos e,charged,Journal.wots,List.filter_cons,yes,if_true,List.length_cons,Nat.cast_succ,add_mul,one_mul];ac_rfl
   · have no:(Fence.tag q==36)=false:=beq_eq_false_iff_ne.mpr e
     simp only [fee,if_neg e,charged,Journal.wots,List.filter_cons,no,Bool.false_eq_true,if_false,zero_add]

abbrev Outward (A:Type):=(Option A×List Query)×Cache Vertex

private theorem score {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (Q:Nat):
 bill (fun i:E=>fee i.val) g (whole E t p Q)=charged (eval g (whole E t p Q)).1.1.2:=by
 rw [whole,addresses,List.append_nil,←sum_fee,List.map_reverse,List.sum_reverse,List.map_map]
 rfl

theorem billed_eval {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat)
 (F:Outward A→ENNReal):
 expectedValue ($ᵗ Raw E) (fun g=>F (eval g (whole E t p Q)).1)=expectedValue (billed t (Journal.program E p Q)) (fun v=>F v.1):=by
 let program:=Journal.program E p Q
 have law:=Journal.law E t p Q
 simp only [whole_eq,←map_eq_pure_bind] at law
 have h:=same_mean law (fun v=>F v.1)
 rw [expectedValue_map] at h
 refine h.trans ?_
 rw [←show expectedValue (Prod.fst <$> (simulateQ (monitor t) program).run (fun _=>none,false)) F=_
     from expectedValue_map ..,monitor_projection,←billed_projection]
 exact expectedValue_map ..

/-- The probability of a protected digest collision at any SHA frame in
the actual memoized capped game is charged to its measured digest reads. -/
theorem digest_charged {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat):
 Pr[fun g:Raw E=>∃q∈(eval g (whole E t p Q)).1.1.2,Hydrate.digestRisk t (Hydrate.forestRoot t) (base E g) q|$ᵗ Raw E]
 ≤expectedValue (billed t (Journal.program E p Q)) (fun v=>charged v.1.1.2):=by
 apply le_trans _ ((digest_event t (whole E t p Q)).trans ?_)
 · apply probEvent_mono;intro g _ hit
   rcases hit with ⟨q,mem,risky⟩
   rw [whole,addresses,List.append_nil,List.mem_reverse,List.mem_map] at mem
   obtain ⟨i,hi,rfl⟩:=mem
   exact ⟨i,hi,risky⟩
 · simp only [score]
   exact (billed_eval E t p Q (fun v=>charged v.1.2)).le

#print axioms digest_charged
end
end ShrincsGolfCandidate.Caps2833.Security.Hazard
