import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLift
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base OracleComp OracleSpec
set_option maxHeartbeats 500000

class Mirror (old : Image) where
  im : Image
  steps : ∀ {s t : MachineState} {k c : Nat},Steps old s k c t → Steps im s k c t

abbrev physical (old : Image) [M : Mirror old] : Image := M.im

class Gate (old : Image) [Mirror old] (pc : Word) : Prop where
  exec (s : MachineState) (q : Query) (loc : s.pc=pc) (tag : s.getReg .x5=0#64)
    (valid : hashArgumentsValid s=true) (arg : hashInput s=q) :
    Run (physical old) s (qQuery q) 1
      (fun t a c => t=writeHash s a ∧ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩)

theorem Mirror.steps_then {old : Image} [M : Mirror old] {s t k cyc} {α : Type} {p : OracleComp HashSpec α} {m} {P : Post α}
    (step : Steps old s k cyc t) (h : Run M.im t p m P) :
    Run M.im s p (k+m) (fun u a c => ∃ c',P u a c' ∧ c'.steps≤m ∧ c=(ExecCost.mk k cyc 0 0).add c') :=
  Run.steps_then (M.steps step) h

theorem Mirror.of_steps_val {old : Image} [M : Mirror old] {s t k cyc} {α : Type} (a : α) (step : Steps old s k cyc t) :
    Run M.im s (pure a) k (fun u b d => u=t ∧ b=a ∧ d=⟨k,cyc,0,0⟩) := Run.of_steps_val a (M.steps step)

theorem Mirror.of_steps {old : Image} [M : Mirror old] {s t k cyc} (step : Steps old s k cyc t) :
    Run M.im s (pure ()) k (fun u _ d => u=t ∧ d=⟨k,cyc,0,0⟩) := Run.of_steps (M.steps step)

theorem Mirror.then_steps {old : Image} [M : Mirror old] {s} {α : Type} {p : OracleComp HashSpec α} {m k cyc : Nat} {P : Post α}
    {f : MachineState → MachineState} (h : Run M.im s p m P)
    (step : ∀ t a c,P t a c → c.steps≤m → Steps old t k cyc (f t)) :
    Run M.im s p (m+k) (fun u a c => ∃ t c',P t a c' ∧ c'.steps≤m ∧ u=f t ∧ c=c'.add ⟨k,cyc,0,0⟩) :=
  Run.then_steps h (fun t a c hp hs => M.steps (step t a c hp hs))

end ShrincsGolfCandidate.Bgs4.Machine.WidthLift
