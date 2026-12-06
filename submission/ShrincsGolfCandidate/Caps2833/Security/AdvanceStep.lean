import ShrincsGolfCandidate.Caps2833.Security.AdvanceState
import ShrincsGolfCandidate.Caps2833.Security.AtomicGame

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.SaltAccount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open F5_2871.SecPlanting F5_2871.SecFinalTransfer
open Advance (Answer Answers hmsgAccept Entry Addresses escrow deposit)
open CacheWalk AdaptiveBalance
open scoped Classical ENNReal
open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.F5_2871.BlindCore
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def drawNew:ProbComp (Advance.Row×Good):=do let r←Advance.draw;let v←$ᵗ Good;pure (r,v)
def drawOld (x:Answer):ProbComp (Advance.Row×Good):=do let a←$ᵗ Answers;let v←$ᵗ Good;pure ((x,a),v)
def after (s:State) (m:Message) (fresh:Bool) (r:Advance.Row×Good):Transition (Answer×Option Nat) State:=
 let x:=r.1.1;let a:=r.1.2;let v:=r.2
 ⟨(x,(installRow m x s.cache (installed (rowMemo m x s.cache) a v)).1),signed s m x a v,
    fresh && decide (prior s.cache m x a v),0⟩
def readRaw (s:State) (q:Query) (y:Answer):Transition Answer State:=⟨y,raw s q y,false,if form q then Advance.charge else 0⟩
def step (E:Finset Query):(q:AtomicSpec.Domain)→State→ProbComp (Transition (AtomicSpec.Range q) State)
 | .inl r,s=>if r∈E then match s.cache r with
     | some v=>pure ⟨v,s,false,0⟩
     | none=>readRaw s r <$> ($ᵗ Answer)
    else pure ⟨(s.cache r).getD 0,s,false,0⟩
 | .inr m,s=>match s.seeds m with
     | none=>after s m true <$> drawNew
     | some x=>after s m false <$> drawOld x

theorem closed (E:Finset Query) (q:AtomicSpec.Domain) (s:State) (yes:Covers s):
 ∀o∈support (step E q s),Covers o.state:=by
 intro o ran
 cases q with
 | inl req=>
   by_cases inside:req∈E
   · cases old:s.cache req with
     | some x=>simp only [step,inside,if_true,old,mem_support_pure_iff] at ran;subst o;exact yes
     | none=>simp only [step,inside,if_true,old,support_map] at ran
             obtain ⟨v,_,rfl⟩:=ran;exact covers_raw s yes req v
   · simp only [step,inside,if_false,mem_support_pure_iff] at ran;subst o;exact yes
 | inr m=>
   cases old:s.seeds m <;>simp only [step,old,support_map] at ran <;>obtain ⟨⟨⟨x,a⟩,v⟩,_,rfl⟩:=ran <;>exact covers_signed s yes m x a v

private theorem payoff_map {A B:Type} (p:ProbComp A) (f:A→B) (v:B→ENNReal):
 expectedValue (f <$> p) v=expectedValue p (fun a=>v (f a)) :=by
 simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure]

private theorem already (s:State) (y:Answer) :
 let p:ProbComp (Transition Answer State):=pure ⟨y,s,false,0⟩
 Pr[fun t=>t.flagged=true | p]+expectedValue p (fun o=>escrow o.state.ledger)≤
 expectedValue p (fun o=>o.fee)+escrow s.ledger := by simp [expectedValue_pure]

theorem one (E:Finset Query) (q:AtomicSpec.Domain) (s:State) (valid:Covers s):
 Pr[fun o=>o.flagged=true | step E q s]+expectedValue (step E q s) (fun o=>escrow o.state.ledger)≤
    expectedValue (step E q s) (fun o=>o.fee)+escrow s.ledger := by
   cases q with
   | inl req=>
     by_cases inside:req∈E
     · cases old:s.cache req with
       | some v=>simp only [step,inside,if_true,old];exact already s v
       | none=>
         simp only [step,inside,if_true,old,probEvent_map,Function.comp_def,readRaw,probEvent_false,zero_add]
         by_cases sha:form req=true
         · simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure,readRaw,raw,sha,if_true,
             Advance.escrow,List.map_cons,List.sum_cons,OracleComp.EvalDist.expectedValue_add,expectedValue_const]
           exact add_le_add Advance.raw_charge le_rfl
         · simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure,readRaw,raw,sha,Bool.false_eq_true,if_false,expectedValue_const,zero_add]
           exact le_rfl
     · simp only [step,inside,if_false];exact already s _
   | inr m=>
     have bill:=split_bill m s.ledger
     cases seed:s.seeds m with
     | some x=>
       simp only [step,seed,probEvent_map,Function.comp_def,after,Bool.false_and,probEvent_false,zero_add,
         payoff_map,signed,expectedValue_const]
       rw [←bill];exact le_add_self
     | none=>
       simp only [step,seed,probEvent_map,Function.comp_def,after,Bool.true_and,decide_eq_true_eq,
         payoff_map,signed,expectedValue_const,zero_add]
       have cov:∀q a,Addresses m q→s.cache q=some a→(q,hmsgAccept a)∈owed m s.ledger:=by
         intro q a addr hit; exact (List.mem_filter.mpr ⟨valid m seed q a addr hit,decide_eq_true addr⟩)
       change Pr[fun r:Advance.Row×Good=>prior s.cache m r.1.1 r.1.2 r.2 | drawNew]+escrow (kept m s.ledger)≤escrow s.ledger
       exact (add_le_add (first_bill s.cache m (owed m s.ledger) cov) le_rfl).trans_eq bill

/-- At every adaptive history, the probability of *any* prequeried nonce
winner is paid only by fresh public reads of the physical HMSG tag. -/
theorem session_bill {A:Type} (E:Finset Query) (p:OracleComp AtomicSpec A):
 Pr[fun out=>out.flagged=true | play (step E) p start]≤
     expectedValue (play (step E) p start) (fun out=>out.fees):=by
   simpa [start,Advance.escrow] using budget (step E) Covers (fun s=>escrow s.ledger) (closed E) (one E) p start initial

#print axioms session_bill
end
end ShrincsGolfCandidate.Caps2833.Security.SaltAccount
