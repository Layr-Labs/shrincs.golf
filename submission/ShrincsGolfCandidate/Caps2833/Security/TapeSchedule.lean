import ShrincsGolfCandidate.Caps2833.Security.PledgedOnline
import ShrincsGolfCandidate.Caps2833.Security.PaidNumeric

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecPlantedTransfer
open Advance (Answer Answers)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Donation:=Answers×Good
abbrev TapeSpec:=TwoTapes.S Donation Answer

def tapeProgram {A:Type} (E:Finset Query) (p:OracleComp ScheduleSpec A) : ResidualCache→OracleComp TapeSpec (A×ResidualCache) :=
 OracleComp.construct (fun a c=>pure (a,c)) (fun q _ next c=>match q with
 | .inl r=>if r∈E then match c r with
        | some y=>next y c
        | none=>TapeSpec.query (.inr ()) >>=fun y=>next y (c.cacheQuery r y)
      else next ((c r).getD 0) c
 | .inr (m,x)=>TapeSpec.query (.inl ()) >>=fun a=>
      let out:=installRow m x c (installed (rowMemo m x c) a.1 a.2)
      next out.1 out.2) p

def drawBoth {X Y A:Type} [SampleableType X] [SampleableType Y] (p:OracleComp (TwoTapes.S X Y) A) : ProbComp A :=
 OracleComp.construct pure (fun q _ next=>match q with
   | .inl ()=> ($ᵗ X) >>= next
   | .inr ()=> ($ᵗ Y) >>= next) p

attribute [local irreducible] installed rowMemo installRow
/-- Each new ordinary SHA address takes exactly one raw sample; repeat reads
take none. A true signing search uses exactly one independent row and accepted
donor, even when the search fails or its winner was previously read. -/
theorem tape_law {A:Type} (E:Finset Query) (p:OracleComp ScheduleSpec A) (c:ResidualCache):
 𝒮[drawBoth (tapeProgram E p c)]=𝒮[allotted E p c] := by
   induction p using OracleComp.inductionOn generalizing c with
   | pure a=>simp only [tapeProgram,allotted,drawBoth,construct_pure]
   | query_bind q tail ih=>
     cases q with
     | inl req=>
       by_cases mem:req∈E
       · have right:allotted E (ScheduleSpec.query (.inl req) >>= tail) c =
             ((HashSpec.randomOracle req).run c >>=fun v=>allotted E (tail v.1) v.2):=by
             simp only [allotted,construct_query_bind,mem,if_true]
         rw [right,randomOracle.run_eq]
         cases known:c req with
         | some y=>
           simp only [tapeProgram,construct_query_bind,mem,if_true,known,pure_bind]
           exact ih y c
         | none=>
           simp only [tapeProgram,construct_query_bind,mem,if_true,known,bind_assoc,pure_bind,drawBoth]
           apply evalSPMF_bind_congr' ($ᵗ Answer)
           intro y;exact ih y (c.cacheQuery req y)
       · simp only [tapeProgram,allotted,construct_query_bind,mem,if_false];exact ih _ _
     | inr pair=>
       rcases pair with ⟨m,x⟩
       simp only [tapeProgram,allotted,construct_query_bind,drawBoth]
       apply evalSPMF_bind_congr' ($ᵗ Donation)
       intro a;exact ih _ _

#print axioms tape_law
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
