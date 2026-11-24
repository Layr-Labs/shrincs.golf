import ShrincsGolfCandidate.ShrincsSecurityClassifiedGuessing

/-! Record a private-key query hit as part of the common ideal winning event. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPrivateCoupled
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsPrivateGuessing
set_option backward.isDefEq.respectTransparency false

private theorem step {α : Type} (key : SecretKey) (p : OracleComp SplitWorld α) (c : Cache)
    (event : α × Cache → Prop) :
    Pr[event | (simulateQ (ordinary true key) p).run c] ≤
      Pr[fun x => event (x.1,x.2.1) ∨ x.2.2 = true | (simulateQ (monitored false key) p).run (c,false)] := by
  classical
  rw [← ShrincsPrivateHop.erase_event true key p c event]
  let good (x : α × Cache × Bool) := event (x.1,x.2.1) ∧ x.2.2 = false
  let bad (x : α × Cache × Bool) := x.2.2 = true
  let run (merged : Bool) := (simulateQ (monitored merged key) p).run (c,false)
  have decomp (b : Bool) : Pr[fun x => event (x.1,x.2.1) ∨ bad x | run b] = Pr[good | run b] + Pr[bad | run b] := by
    rw [probEvent_eq_tsum_ite,probEvent_eq_tsum_ite,probEvent_eq_tsum_ite,←ENNReal.tsum_add]
    apply tsum_congr
    rintro ⟨a,c',flag⟩
    cases flag <;> by_cases ev : event (a,c') <;> simp [good,bad,ev]
  have good_eq : Pr[good | run true] = Pr[good | run false] := by
    rw [probEvent_eq_tsum_ite,probEvent_eq_tsum_ite]
    apply tsum_congr
    rintro ⟨a,c',flag⟩
    cases flag <;> simp [good,run,ShrincsPrivateHop.good_output]
  have beq : Pr[bad | run true] = Pr[bad | run false] := (bad_probability_eq key p c).symm
  refine (probEvent_mono'' (mx:=run true) (p:=fun x => event (x.1,x.2.1)) (q:=fun x => event (x.1,x.2.1) ∨ bad x) (fun r hr => Or.inl hr)).trans_eq ?_
  exact (decomp true).trans ((congrArg₂ (·+·) good_eq beq).trans (decomp false).symm)

theorem averaged {α : Type} (p : OracleComp SplitWorld α) (c : Cache) (event : α × Cache → Prop) :
    Pr[event | (($ᵗ SecretKey) >>= fun k => (simulateQ (ordinary true k) p).run c)] ≤
      Pr[fun x => event (x.1,x.2.1) ∨ x.2.2 = true |
        (($ᵗ SecretKey) >>= fun k => (simulateQ (monitored false k) p).run (c,false))] := by
  rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum (fun k => mul_le_mul' le_rfl (step k p c event))

end ShrincsGolfCandidate.ShrincsSecurityPrivateCoupled
#print axioms ShrincsGolfCandidate.ShrincsSecurityPrivateCoupled.averaged
