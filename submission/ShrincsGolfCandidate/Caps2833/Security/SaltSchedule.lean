import ShrincsGolfCandidate.Caps2833.Security.SaltOpening
import ShrincsGolfCandidate.Caps2833.Security.SaltCache

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- A chronological request either reads one already-addressed raw SHA word
or searches a whole actual salted HMSG row to its first acceptance. -/
abbrev ScheduleSpec := HashSpec + ((Message×BitVec 256) →ₒ Option Nat)

def scheduleEval {A:Type} (h:Hash) (p:OracleComp ScheduleSpec A) : A :=
  OracleComp.construct id (fun q _ k=>match q with | .inl r=>k (h r) | .inr (m,x)=>k (costop h m x)) p

def withinRow (E:Finset Query):Prop:=∀m x i,i<2^25→wire m x i∈E

def replay (m:Message) (x:BitVec 256) (t:Advance.Answers) (c:ResidualCache) :=
  replayPrefix (wire m x) Advance.hmsgAccept (fun i=>(c (wire m x i)).getD (t (Fin.ofNat _ i))) (2^25) 0 c

/-- The state is the actual full SHA cache, not a row-local copy. -/
def online {A:Type} (E:Finset Query) (p:OracleComp ScheduleSpec A) : ResidualCache→ProbComp (A×ResidualCache) :=
 OracleComp.construct (fun a c=>pure (a,c)) (fun q _ next c=>match q with
 | .inl r=>if r∈E then (HashSpec.randomOracle r).run c >>= fun v=>next v.1 v.2
            else next ((c r).getD 0) c
 | .inr (m,x)=> ($ᵗ Advance.Answers) >>= fun t=>let v:=replay m x t c; next v.1 v.2) p


/-- Deferred decisions for an arbitrary adaptive sequence of interleaved SHA
reads and physical signing scans. Repeated reads and interrupted or repeated
signing searches retain the same cached words even in the final continuation. -/
theorem schedule_law {A B:Type} (E:Finset Query) (inside:withinRow E)
 (p:OracleComp ScheduleSpec A) (c:ResidualCache) (k:A→Hash→ProbComp B) :
  𝒮[($ᵗ Words E) >>= fun b=>let h:=F5_2871.SecTransfer.extend E c b;k (scheduleEval h p) h]=
  𝒮[online E p c >>= fun v=>($ᵗ Words E) >>= fun b=>k v.1 (F5_2871.SecTransfer.extend E v.2 b)] := by
   induction p using OracleComp.inductionOn generalizing c with
   | pure x=>simp only [scheduleEval,online,construct_pure,pure_bind];rfl
   | query_bind q tail ih=>
     cases q with
     | inl req=>
       by_cases mem:req∈E
       · simp only [scheduleEval,online,construct_query_bind,mem,if_true,bind_assoc]
         refine (F5_2871.SecTransfer.extend_sample_query E c req mem (fun y h=>k (scheduleEval h (tail y)) h)).trans ?_
         apply evalSPMF_bind_congr' ((HashSpec.randomOracle req).run c)
         rintro ⟨y,c'⟩;exact ih y c'
       · simp only [scheduleEval,online,construct_query_bind,mem,if_false]
         have zero (b:Words E):F5_2871.SecTransfer.extend E c b req=(c req).getD 0:=by
           simp only [F5_2871.SecTransfer.extend,dif_neg mem]
         simp only [zero];exact ih _ c
     | inr arg=>
       rcases arg with ⟨m,x⟩
       simp only [scheduleEval,online,construct_query_bind,bind_assoc]
       refine (open_prefix E m x c (inside m x) (fun j h=>k (scheduleEval h (tail j)) h)).trans ?_
       apply evalSPMF_bind_congr' ($ᵗ Advance.Answers)
       intro t;exact ih (replay m x t c).1 (replay m x t c).2

#print axioms schedule_law
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecPlantedTransfer F5_2871.SecFinalTransfer
open Advance (Answer Answers Counter hmsgAccept)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

instance goodExists : Nonempty Good := ⟨0,by unfold hmsgAccept; rfl⟩

private theorem flatten {A:Type} (k:Answers→ProbComp A) :
  𝒮[($ᵗ (Answers×Good)) >>= fun p=>k ((rowEquiv p).1)] = 𝒮[($ᵗ Answers) >>= k] := by
   have h:𝒮[(fun p=>(rowEquiv p).1) <$> ($ᵗ (Answers×Good))]=𝒮[$ᵗ Answers] := by
     calc _ = 𝒮[Prod.fst <$> (rowEquiv <$> ($ᵗ (Answers×Good)))] := by rw [Functor.map_map]
          _ = _ := by
             rw [evalSPMF_map,evalSPMF_map_bijective_uniform_cross _ rowEquiv rowEquiv.bijective,
               ←evalSPMF_map,evalSPMF_map_fst_uniformSample_prod]
   have eq:=congrArg (fun μ=>μ >>= fun v=>𝒮[k v]) h
   simpa only [←evalSPMF_bind,bind_map_left] using eq

def installed (m:Memo) (a:Answers) (v:Good):Answers:=overlay m (transplant m (swapRow a v).1)

/-- The physically consulted HMSG row after installing an independently drawn
accepted digest has exactly its correct conditional law on the current memo.
The external continuation may inspect the entire row. -/
theorem installed_law {A:Type} (m:Memo) (k:Answers→ProbComp A) :
  𝒮[($ᵗ (Answers×Good)) >>=fun v=>k (installed m v.1 v.2)]=
      𝒮[($ᵗ Answers) >>=fun a=>k (overlay m a)] := by
  refine (flatten (fun a=>k (overlay m (transplant m a)))).trans ?_
  have eq:=congrArg (fun μ=>μ >>= fun a=>𝒮[k a]) (transplant_law m)
  simpa only [←evalSPMF_bind,bind_map_left,Function.comp_def] using eq

theorem installed_first (m:Memo) (a:Answers) (v:Good) : first (installed m a v)=first (overlay m a) := by
   unfold installed
   apply first_same
   apply overlay_accept
   exact fun i=>(transplant_accept m (swapRow a v).1 i).trans (swapRow_accept a v i)

theorem installed_good (m:Memo) (a:Answers) (v:Good) (k:Counter)
 (firstK:first (installed m a v)=some k) (fresh:m k=none):
 installed m a v k=v.val := by
  have old:first (overlay m (swapRow a v).1)=some k :=
    (first_same (overlay_accept m (transplant_accept m (swapRow a v).1))).symm.trans firstK
  have safe:¬conflict m (swapRow a v).1:=by
    rintro ⟨j,hj,hseen⟩;rw [old] at hj;cases Option.some.inj hj;rw [fresh] at hseen;contradiction
  have match_:installed m a v=pledged m a v:=by unfold installed pledged blindRow;rw [if_neg safe]
  exact match_ ▸ pledged_winner m a v k (match_ ▸ firstK)

#print axioms installed_law
#print axioms installed_good
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end
