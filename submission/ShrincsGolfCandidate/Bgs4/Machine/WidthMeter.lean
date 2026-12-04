import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectObserve
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base

private theorem ordinary_cycles {im : Image} {s t n c} (run : Steps im s n c t) : n≤c := by
  induction run with
  | refl => rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have hf := WidthProject.positive_cycles i
    omega

theorem Walk.metered {im : Image} {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {P : Post α}
    (h : Walk im s p P) : Walk im s p (fun t a c => P t a c ∧ c.steps≤c.cycles ∧ 130*c.calls≤c.cycles) := by
  induction h with
  | done post => exact .done ⟨post,le_rfl,le_rfl⟩
  | block st _ ih =>
    apply Walk.block st
    apply ih.conseq
    rintro t a c ⟨hp,hs,hc⟩
    have k := ordinary_cycles st
    exact ⟨hp,by simp only [plain,ExecCost.add];omega,by simp only [plain,ExecCost.add];omega⟩
  | @query _ q _ _ op tag valid arg _ ih =>
    apply Walk.query op tag valid arg
    intro raw
    apply (ih raw).conseq
    rintro t a c ⟨hp,hs,hc⟩
    have blocks : 0<q.blocks := by change 0<q.1+1;omega
    exact ⟨hp,by simp only [hashCost,ExecCost.add];omega,by simp only [hashCost,ExecCost.add];omega⟩

theorem Run.realize_cycles {img : Image} {s : MachineState} {α : Type} {p : OracleComp HashSpec α}
    {P : Post α} {m K : Nat} (run : Run img s p m P)
    (cost : ∀ t a c,P t a c → c.steps≤m → c.cycles≤K) :
    SimRun img s (trans p) (2*K) (fun t a c => (∃ d,P t a d) ∧ c.steps≤2*K ∧ c.cycles≤2*K) := by
  have h := Walk.metered run
  have limit := h.conseq (Q:=fun t a c => (∃ d,P t a d) ∧ c.steps≤2*K ∧ c.cycles≤2*K) (by
    rintro t a real ⟨⟨d,hp,hd,rel⟩,hs,hc⟩
    have k := cost t a d hp hd
    have cy := rel.cycles
    have ca := rel.calls
    exact ⟨⟨d,hp⟩,by omega,by omega⟩)
  exact Walk.sim limit _ (fun _ _ _ h => h.2.1)
#print axioms Run.realize_cycles
end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
