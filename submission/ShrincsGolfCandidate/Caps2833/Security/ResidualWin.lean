import ShrincsGolfCandidate.Caps2833.Security.ResidualFence

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Fence
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev projected (E:Finset Query) (g:Raw E):Words E:=fun i=>(g i).1
private def split (E:Finset Query): Raw E ≃ (Words E)×(E→Fin ChainSize) where
 toFun g:=(projected E g,fun e=>(g e).2)
 invFun p:=fun e=>(p.1 e,p.2 e)
 left_inv _:=rfl
 right_inv _:=rfl

theorem projected_law (E:Finset Query):𝒮[projected E <$> ($ᵗ Raw E)]=𝒮[$ᵗ Words E]:=by
 have equal:=evalSPMF_map_bijective_uniform_cross _ (split E) (split E).bijective
 calc _ = 𝒮[Prod.fst <$> ((split E) <$> ($ᵗ Raw E))] :=by rw [Functor.map_map];rfl
      _ = 𝒮[Prod.fst <$> ($ᵗ (Words E × (E→Fin ChainSize)))] :=by rw [evalSPMF_map,equal,←evalSPMF_map]
      _ = _ :=evalSPMF_map_fst_uniformSample_prod

def physicalWin (E:Finset Query) (t:Table Vertex) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat) (b:Words E):Prop:=
 QueryLimit.answer (evalWithAnswerFn (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t)))=true

def visible (o:Out (Option Bool) Vertex):Prop:=o.2.2=true ∨ o.1.1=some true

open private price_le from ShrincsGolfCandidate.Caps2833.Security.ResidualFence in
private theorem fixed_win [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat) (g:Raw E) (r:Out (Option Bool) Vertex)
 (got:r∈support ((simulateQ (fixedMonitor t (asHash E g)) (scopedGame E z plan Q)).run (fun _=>none,false)))
 (won:physicalWin E t z plan Q (projected E g)):visible r:=by
 by_cases fail:r.2.2=true
 · exact Or.inl fail
 right;have clean:r.2.2=false:=Bool.eq_false_of_not_eq_true fail
 let b:=projected E g
 let p:=completeGame z plan
 let h:=fullHash E t b
 let s:Cache Vertex:=⟨installed t,fun _=>none⟩
 have cor:s.Correct t (canonical t decodePublic (fun q=>(asHash E g q).1)):=⟨Fence.sound t,fun _ _ hn=>by contradiction⟩
 simp only [scopedGame,simulateQ_bind,StateT.run_bind,Fence.fixed,pure_bind] at got
 have result: r.1.1=run t (canonical t decodePublic (fun q=>(asHash E g q).1)) (limited (inside E p) Q):=
   (tracked_clean t (asHash E g) single kind _ s cor _ got clean).1
 rw [first_hash,hash_every E all,limit_run,inside_run] at result
 have full:=eligible E all t b z plan Q won
 rw [limit_run] at full
 by_cases cheap:price t h p≤Q
 · have affordable:= (price_le E t b p).trans cheap
   exact result.trans ((if_pos affordable).trans ((if_pos cheap).symm.trans full))
 · rw [if_neg cheap] at full;contradiction

attribute [local irreducible] physicalWin scopedGame evalWithAnswerFn
/-- Genuine successful capped forgery executions have the same residual law as
the memoized causal SHA simulator, and are included in its win-or-flag event. -/
theorem visible_win [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat):
 Pr[physicalWin E t z plan Q | $ᵗ Words E] ≤
 Pr[visible | (simulateQ (monitor t) (scopedGame E z plan Q)).run (fun _=>none,false)] :=by
 have proj:=projected_law E
 rw [probEvent_def,←proj,←probEvent_def,probEvent_map,probEvent_def (mx:=(simulateQ (monitor t) _).run _),←scoped_law E t z plan Q,←probEvent_def,probEvent_bind_eq_expectedValue]
 let decision:=fun g:Raw E=>physicalWin E t z plan Q (projected E g)
 have ind : Pr[decision | $ᵗ Raw E] = expectedValue ($ᵗ Raw E) (fun g=>if decision g then (1:ENNReal) else 0) :=by
   simp only [probEvent_eq_tsum_ite,expectedValue];apply tsum_congr;intro g
   by_cases e:decision g <;>simp [e]
 rw [show (physicalWin E t z plan Q ∘ projected E)=decision from rfl,ind]
 apply expectedValue_mono;intro g
 by_cases yes:physicalWin E t z plan Q (projected E g)
 · rw [if_pos yes]
   let μ:=((simulateQ (fixedMonitor t (asHash E g)) (scopedGame E z plan Q)).run (fun _=>none,false))
   calc (1:ENNReal)=Pr[fun _=>True | μ] :=by simp
        _≤_:=probEvent_mono (fun r member _=>fixed_win E all t z plan Q g r member yes)
 · rw [if_neg yes];exact zero_le

#print axioms visible_win
end
end ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
