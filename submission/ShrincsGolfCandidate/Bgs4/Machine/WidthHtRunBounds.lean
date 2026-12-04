import ShrincsGolfCandidate.Bgs4.Machine.WidthHtTreeEntry
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base
def BRun {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (k c : Nat) (post : MachineState → α → Prop) :=
  SimRun VImage s p k (fun t a cost => post t a ∧ cost.cycles≤c)
namespace BRun
theorem weaken {α s p k c k' c'} {P Q : MachineState→α→Prop} (hr : BRun s p k c P)
    (hk : k≤k') (hc : c≤c') (hq : ∀ t a,P t a→Q t a) : BRun s p k' c' Q := by
  exact hr.conseq hk fun t a _ ⟨hp,cy⟩ _ => ⟨hq t a hp,le_trans cy hc⟩
theorem widen {α s p k c k' c'} {P : MachineState→α→Prop} (hr : BRun s p k c P)
    (hk : k≤k') (hc : c≤c') : BRun s p k' c' P := hr.weaken hk hc fun _ _ h=>h
theorem steps {α s t k c} (rs : Steps VImage s k c t) (a : α) {P : MachineState→α→Prop} (hp : P t a) :
    BRun s (pure a) k c P := by
  refine (SimRun.of_steps_val a rs).conseq le_rfl ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _;exact ⟨hp,le_rfl⟩
theorem thenSteps {α s t p k c n d} {P : MachineState→α→Prop} (rs : Steps VImage s k c t)
    (hr : BRun t p n d P) : BRun s p (k+n) (c+d) P := by
  refine (SimRun.steps_then rs hr).conseq le_rfl ?_
  rintro _ _ _ ⟨cost,⟨hp,cy⟩,_,rfl⟩ _;exact ⟨hp,Nat.add_le_add_left cy c⟩
theorem bind {α β s p} {q : α→OracleComp HashSpec β} {k c n d} {P : MachineState→α→Prop} {Q : MachineState→β→Prop}
    (hr : BRun s p k c P) (next : ∀t a,P t a→BRun t (q a) n d Q) : BRun s (p >>= q) (k+n) (c+d) Q := by
  refine (SimRun.bind hr (fun t a _ ⟨hp,_⟩ _ => next t a hp)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,⟨_,c1⟩,_,⟨hq,c2⟩,_,rfl⟩ _;exact ⟨hq,Nat.add_le_add c1 c2⟩
end BRun
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
