import ShrincsGolfCandidate.Caps2833.Security.SaltLedger

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.AdaptiveBalance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open private expectedValue_bind expectedValue_pure expectedValue_const from ShrincsGolfCandidate.F5_2871.BlindCore
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure Transition (X S:Type) where
 result:X
 state:S
 flagged:Bool
 fee:ENNReal

structure Trace (A S:Type) where
 result:A
 state:S
 flagged:Bool
 fees:ENNReal

def join {A X S:Type} (t:Transition X S) (v:Trace A S):Trace A S :=
 ⟨v.result,v.state,t.flagged || v.flagged,t.fee+v.fees⟩

def play {I:Type} {D:OracleSpec I} {A S:Type} (step:(q:D.Domain)→S→ProbComp (Transition (D.Range q) S))
 (p:OracleComp D A) : S→ProbComp (Trace A S) :=
 OracleComp.construct (fun a s=>pure ⟨a,s,false,0⟩)
   (fun q _ k s=>step q s >>=fun next=>join next <$> k next.result next.state) p

/-- An adaptive continuation may choose its next action after seeing any previous
reply. A step spends prior escrow and is billed only the fees on its own path.
Fees can depend on the response and differ even between equal query domains. -/
theorem budget {I:Type} {D:OracleSpec I} {A S:Type} (step:(q:D.Domain)→S→ProbComp (Transition (D.Range q) S))
 (valid:S→Prop) (escrow:S→ENNReal)
 (closed:∀q s,valid s→∀o∈support (step q s),valid o.state)
 (one:∀q s,valid s→Pr[fun o=>o.flagged=true | step q s]+expectedValue (step q s) (fun o=>escrow o.state)≤
                      expectedValue (step q s) (fun o=>o.fee)+escrow s)
 (p:OracleComp D A) (s:S) (good:valid s):
 Pr[fun z=>z.flagged=true | play step p s]≤expectedValue (play step p s) (fun z=>z.fees)+escrow s := by
   induction p using OracleComp.inductionOn generalizing s with
   | pure a=>simp [play,construct_pure,expectedValue_pure]
   | query_bind q t ih=>
     let next:=step q s
     let rest:=fun o:Transition (D.Range q) S=>play step (t o.result) o.state
     change Pr[fun z=>z.flagged=true | next >>=fun o=>join o <$> rest o]≤
       expectedValue (next >>=fun o=>join o <$> rest o) (fun z=>z.fees)+escrow s
     rw [probEvent_bind_eq_expectedValue,expectedValue_bind]
     calc
      _ ≤ expectedValue next (fun o=>expectedValue (rest o) (fun z=>z.fees)+escrow o.state+if o.flagged then 1 else 0) := by
          apply expectedValue_mono_of_support
          intro o h;rw [probEvent_map]
          cases hit:o.flagged with
          | true=>simp only [hit,ite_true];exact probEvent_le_one.trans le_add_self
          | false=>simp only [hit,Bool.false_eq_true,if_false,add_zero,join,Function.comp_def,Bool.false_or]
                   exact ih o.result _ (closed q s good o h)
      _=expectedValue next (fun o=>expectedValue (rest o) (fun z=>z.fees))+
           (Pr[fun o=>o.flagged=true | next]+expectedValue next (fun o=>escrow o.state)) := by
          simp only [OracleComp.EvalDist.expectedValue_add,expectedValue_ite_one];ac_rfl
      _≤expectedValue next (fun o=>expectedValue (rest o) (fun z=>z.fees))+
           (expectedValue next (fun o=>o.fee)+escrow s):=add_le_add le_rfl (one q s good)
      _=_:=by
          simp only [map_eq_pure_bind,expectedValue_bind,expectedValue_pure,join,OracleComp.EvalDist.expectedValue_add,expectedValue_const]
          ac_rfl

#print axioms budget
end
end ShrincsGolfCandidate.Caps2833.Security.AdaptiveBalance
