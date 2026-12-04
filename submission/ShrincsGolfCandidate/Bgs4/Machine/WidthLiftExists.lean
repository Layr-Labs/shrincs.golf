import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftMirror

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base OracleComp OracleSpec
set_option maxHeartbeats 400000

theorem Mirror.then_exists {old : Image} [M : Mirror old] {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : Post α} {Q : MachineState → α → ExecCost → MachineState → Prop}
    (hr : Run M.im s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps≤m → ∃ u,Steps old t k cyc u ∧ Q t a c u) :
    Run M.im s ideal (m+k)
      (fun u a c => ∃ t c',P t a c' ∧ c'.steps≤m ∧ Q t a c' u ∧ c=c'.add ⟨k,cyc,0,0⟩) := by
  have hb := hr.bind (ideal₂:=fun a => pure a)
    (P₂:=fun t a c u b d => Q t a c u ∧ b=a ∧ d=⟨k,cyc,0,0⟩)
    (fun t a c hp hc => by
      obtain ⟨u,steps,q⟩ := hs t a c hp hc
      exact (Mirror.of_steps_val a steps).conseq le_rfl (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _;exact ⟨q,rfl,rfl⟩))
  rw [bind_pure] at hb
  apply hb.conseq le_rfl
  rintro u b d ⟨t,a,c,e,hp,bd,⟨q,rfl,rfl⟩,_,rfl⟩ _
  exact ⟨t,c,hp,bd,q,rfl⟩

#print axioms Mirror.then_exists
end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
