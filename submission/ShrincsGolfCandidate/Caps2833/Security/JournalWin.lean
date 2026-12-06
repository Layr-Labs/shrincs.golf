import ShrincsGolfCandidate.Caps2833.Security.Journal

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecPlanting F5_2871.SecTransfer ProbeOrder ResidualCoins
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Output:=Out (Option Bool×List Query) Vertex

def event (k:JointCells.Keys) (o:Output):Prop:=o.2.2=true ∨ o.1.1.1=some true ∨ Salt.EitherHit k o.1.1.2

def actual (E:Finset Query) (t:Table Vertex) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat) (k:JointCells.Keys) (b:Words E):Prop:=
 KeySwitch.flag k (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)) QueryLimit.answer=true

private theorem keep (E:Finset Query) (all:structuredQueries⊆E) (k:JointCells.Keys) (xs:List Query):
 Salt.EitherHit k xs→Salt.EitherHit k ((xs.filter (·∈E)).reverse):=by
 rintro (⟨q,mem,x,eq⟩|⟨q,mem,m,eq⟩)
 · left;refine ⟨q,?_,x,eq⟩;rw [List.mem_reverse,List.mem_filter];refine ⟨mem,decide_eq_true (?_)⟩
   subst q;exact all ((mem_structuredQueries _).2 (by decide : 0<7))
 · right;refine ⟨q,?_,m,eq⟩;rw [List.mem_reverse,List.mem_filter];refine ⟨mem,decide_eq_true (?_)⟩
   subst q;exact all ((mem_structuredQueries _).2 (by decide : 0<7))

private theorem fixed [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (z:JointCells.Seeds)
 (plan:SharedCoins.Plan) (Q:Nat) (k:JointCells.Keys) (g:Raw E) (r:Output)
 (got:r∈support ((simulateQ (fixedMonitor t (asHash E g)) (program E (completeGame z plan) Q)).run (fun _=>none,false)))
 (yes:actual E t z plan Q k (projected E g)):event k r:=by
 by_cases fail:r.2.2=true
 · exact Or.inl fail
 right;have clean:r.2.2=false:=Bool.eq_false_of_not_eq_true fail
 let b:=projected E g
 let p:=completeGame z plan
 let h:=fullHash E t b
 let s:Cache Vertex:=⟨Fence.installed t,fun _=>none⟩
 have cor:s.Correct t (canonical t decodePublic (fun q=>(asHash E g q).1)):=⟨Fence.sound t,fun _ _ hn=>by contradiction⟩
 simp only [program,simulateQ_bind,StateT.run_bind,Fence.fixed,pure_bind] at got
 have val:r.1.1=run t (canonical t decodePublic (fun q=>(asHash E g q).1)) (record E (limited p Q) []):=
   (tracked_clean t (asHash E g) Fence.single Fence.kind _ s cor _ got clean).1
 rw [first_hash,hash_every E all,recorded,List.append_nil] at val
 rw [val]
 rcases Bool.or_eq_true_iff.mp yes with strong|probe
 · exact Or.inl (eligible E all t b z plan Q strong)
 · exact Or.inr (keep E all k _ (probes E all t b z plan Q k (of_decide_eq_true probe)))

attribute [local irreducible] actual program
/-- The measured physical win-or-private-key event is included in one joint
bad/accepted/probed event over the concrete capped blind program. Every
per-query price can now be evaluated on this single chronological trace. -/
theorem joint [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat) (k:JointCells.Keys):
 Pr[actual E t z plan Q k | $ᵗ Words E]≤Pr[event k | (simulateQ (monitor t) (program E (completeGame z plan) Q)).run (fun _=>none,false)] :=by
 rw [probEvent_def,←projected_law E,←probEvent_def,probEvent_map,probEvent_def (mx:=(simulateQ (monitor t) _).run _),←law E t _ Q,←probEvent_def,probEvent_bind_eq_expectedValue]
 let decision:=fun g:Raw E=>actual E t z plan Q k (projected E g)
 have ind:Pr[decision | $ᵗ Raw E]=expectedValue ($ᵗ Raw E) (fun g=>if decision g then (1:ENNReal) else 0):=by
   simp only [probEvent_eq_tsum_ite,expectedValue];apply tsum_congr;intro g;by_cases e:decision g <;>simp [e]
 rw [show (actual E t z plan Q k ∘ projected E)=decision from rfl,ind]
 apply expectedValue_mono;intro g
 by_cases yes:decision g
 · rw [if_pos yes]
   let μ:=((simulateQ (fixedMonitor t (asHash E g)) (program E (completeGame z plan) Q)).run (fun _=>none,false))
   calc (1:ENNReal)=Pr[fun _=>True | μ] :=by simp
        _≤_:=probEvent_mono (fun r member _=>fixed E all t z plan Q k g r member yes)
 · rw [if_neg yes];exact zero_le

#print axioms joint
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
