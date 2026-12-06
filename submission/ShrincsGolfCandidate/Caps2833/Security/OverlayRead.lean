import ShrincsGolfCandidate.Caps2833.Security.ForestCalls

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf OracleComp OracleSpec Logical F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

open private addressed from ShrincsGolfCandidate.F5_2871.SecTransfer in
/-- The public address check rules out a claim about a different planted site,
including headers with unused bits outside their actual encoding. -/
theorem request_iff (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (a:Address) (q:E) :
 (circuit E s F).request g a=some q ↔ address q.val=a ∧ publicWire s F (earlier g a) a=some q.val := by
  classical
  change ((inTable E (publicWire s F) (earlier g a) a).filter (fun x=>decide (address x.val=a)))=some q ↔ _
  rw [Option.filter_eq_some_iff]
  cases eq:publicWire s F (earlier g a) a with
  | none=>simp [inTable,eq]
  | some t=>
    by_cases h:t∈E <;>simp [inTable,eq,h,and_comm,Subtype.ext_iff]
    intro _ e;exact h (e ▸ q.property)

open private site_some from ShrincsGolfCandidate.F5_2871.SecTransfer in
/-- Exact ordinary oracle answer at any physical query in the finite closure.
Misses retain the original table's value at that very request. -/
theorem painted_value (E:Finset Query) (s:StartFn) (F:Generator) (g:Words Address) (base:Words E) (q:E) :
 painted E s F g base q.val = if publicWire s F (earlier g (address q.val)) (address q.val)=some q.val
    then g (address q.val) else base q := by
  classical
  let C:=circuit E s F
  by_cases hit:publicWire s F (earlier g (address q.val)) (address q.val)=some q.val
  · rw [if_pos hit];exact C.extend_at E ((request_iff E s F g _ q).mpr ⟨rfl,hit⟩)
  · rw [if_neg hit]
    have absent:C.site g q=none:=by
      cases e:C.site g q with
      | none=>rfl
      | some a=>
        obtain ⟨aa,b⟩:=(request_iff E s F g a q).mp ((site_some C).mp e)
        exact False.elim (hit (aa ▸ b))
    simp only [painted,F5_2871.SecTransfer.extend,QueryCache.empty_apply,Option.getD_none,dif_pos q.property]
    change (C.site g q).elim (base q) g=base q
    rw [absent];rfl

#print axioms request_iff
#print axioms painted_value
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
