import ShrincsGolfCandidate.Caps2833.Security.SaltSchedule
import ShrincsGolfCandidate.Caps2833.Security.SaltRepeat

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecPlantedTransfer F5_2871.SecFinalTransfer
open Advance (Answer Answers Counter hmsgAccept)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def rowMemo (m:Message) (x:Answer) (c:ResidualCache) : Memo :=fun i=>c (wire m x i.val)

def installRow (m:Message) (x:Answer) (c:ResidualCache) (a:Answers) : Option Nat×ResidualCache :=
 replayPrefix (wire m x) hmsgAccept (fun i=>a (Fin.ofNat _ i)) (2^25) 0 c

theorem replay_overlay (m:Message) (x:Answer) (c:ResidualCache) (a:Answers):
 replay m x a c=installRow m x c (overlay (rowMemo m x c) a) := by
   apply replayPrefix_congr
   intro i _ small
   have lt:i<2^25:=by simpa only [Nat.zero_add] using small
   have same:(Fin.ofNat (2^25) i:Counter).val=i:=Nat.mod_eq_of_lt lt
   simp only [overlay,rowMemo]
   exact congrArg (fun k:Nat=>(c (wire m x k)).getD (a (Fin.ofNat _ i))) same.symm

/-- Every scan receives an independent accepted value. A paid winner disclosed
before signing is detected separately; all ordinary nonconflicting first
winners literally come from these samples. -/
def allotted {A:Type} (E:Finset Query) (p:OracleComp ScheduleSpec A) : ResidualCache→ProbComp (A×ResidualCache) :=
 OracleComp.construct (fun a c=>pure (a,c)) (fun q _ next c=>match q with
 | .inl r=>if r∈E then (HashSpec.randomOracle r).run c >>= fun v=>next v.1 v.2
            else next ((c r).getD 0) c
 | .inr (m,x)=>($ᵗ (Answers×Good)) >>= fun draws=>
   let a:=installed (rowMemo m x c) draws.1 draws.2
   let out:=installRow m x c a
   next out.1 out.2) p

attribute [local irreducible] installed rowMemo overlay replayPrefix installRow
theorem allot_law {A:Type} (E:Finset Query) (p:OracleComp ScheduleSpec A) (c:ResidualCache):
 𝒮[allotted E p c]=𝒮[online E p c] := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a=>simp only [allotted,online,construct_pure]
  | query_bind q tail ih=>
    cases q with
    | inl req=>
      by_cases exists_:req∈E <;>simp only [allotted,online,construct_query_bind,exists_,if_true,if_false]
      · apply evalSPMF_bind_congr' ((HashSpec.randomOracle req).run c)
        rintro ⟨y,c'⟩;exact ih y c'
      · exact ih _ _
    | inr pair=>
      rcases pair with ⟨m,x⟩
      let step:=fun a:Answers=>installRow m x c a
      let k:=fun a:Answers=>allotted E (tail (step a).1) (step a).2
      let next:=fun a:Answers=>online E (tail (step a).1) (step a).2
      have agree (a:Answers):𝒮[k a]=𝒮[next a]:=ih (step a).1 (step a).2
      have law:=installed_law (rowMemo m x c) next
      have shifted:=evalSPMF_bind_congr' ($ᵗ (Answers×Good))
        (ob₁:=fun a=>k (installed (rowMemo m x c) a.1 a.2))
        (ob₂:=fun a=>next (installed (rowMemo m x c) a.1 a.2))
        (fun a=>agree _)
      change 𝒮[($ᵗ (Answers×Good)) >>=fun a=>k (installed (rowMemo m x c) a.1 a.2)]=
        𝒮[($ᵗ Answers) >>= fun a=>online E (tail (replay m x a c).1) (replay m x a c).2]
      simp only [replay_overlay]
      exact shifted.trans law

#print axioms allot_law
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
