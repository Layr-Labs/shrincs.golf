import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Rv Images Helpers
set_option maxRecDepth 8000

/-- Bounded deterministic postprocessing adds no queries to the raw program. -/
theorem append_run {α β : Type} (image : Image) (st : MachineState)
    (p : OracleComp HashSpec α) (f : α → β)
    (P : MachineState → α → Prop) (R : MachineState → β → Prop)
    (core : SimRun image st p 10500000000 (fun t x c => P t x ∧ c.cycles+1000<CYCLE_LIMIT))
    (endpt : ∀ t x, P t x → ∃ u n c, Steps image t n c u ∧ n≤600 ∧ c≤600 ∧ R u (f x)) :
    SimRun image st (p >>= fun x => pure (f x)) (10500000000+600)
      (fun t y c => R t y ∧ c.cycles+1<CYCLE_LIMIT) := by
  have oneRun (t : MachineState) (x : α) (h : P t x) :
      SimRun image t (pure (f x)) 600 (fun u y c => R u y ∧ c.cycles≤600) := by
    obtain ⟨u,n,c,run,hn,hc,ok⟩ := endpt t x h
    refine (SimRun.of_steps_val (f x) run).conseq hn ?_
    intro z y co h _
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨ok,hc⟩
  refine (SimRun.bind (ideal₂:=fun x => pure (f x)) (P₂:=fun _ _ _ u y c => R u y ∧ c.cycles≤600)
      core (fun t x _ h _ => oneRun t x h.1)).conseq le_rfl ?_
  rintro t y c ⟨_,_,c₁,c₂,⟨_,hc₁⟩,_,⟨hr,hc₂⟩,_,rfl⟩ _
  exact ⟨hr,by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Wct5.Machine.BipSignAdapter
