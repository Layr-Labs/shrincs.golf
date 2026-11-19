import ShrincsGolfCandidate.ShrincsSignAuthLoop

/-! Explicit aggregate costs for the compiled authentication loop. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthCost
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthIteration ShrincsSignAuthSelect ShrincsSignAuthLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Trace where
  state : MachineState
  steps : Nat
  cycles : Nat

def walk : Nat → MachineState → OracleComp HashSpec Trace
  | 0, s => pure ⟨s, 0, 0⟩
  | n+1, s => do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsSignAuthHashFrame.pairQuery (selected s))
      let rest ← walk n (afterIteration s answer)
      pure ⟨rest.state, 973 + cost s + rest.steps, cost s + 1272 + rest.cycles⟩

/-- The loop charges exactly one compression per iteration, plus its ordinary work. -/
theorem run_eq_walk (n fuel : Nat) (s : MachineState) :
    run n fuel s = (do
      let t ← walk n s
      (fun r : Execution => r.charge t.cycles n) <$>
        execute ShrincsMachine.signImage (fuel-t.steps) t.state) := by
  induction n generalizing fuel s with
  | zero => simp [run, walk, charge_zero]
  | succ n ih =>
      simp only [run, walk, ih, bind_assoc, pure_bind, map_bind, Functor.map_map,
        charge_charge, Nat.sub_sub, Nat.add_comm]

/-- Bounds hold for every deterministic hash function, not just test fixtures. -/
theorem walk_bounds (hash : Hash) (n : Nat) (s : MachineState) :
    (evalWithAnswerFn hash (walk n s)).steps ≤ 1097*n ∧
    (evalWithAnswerFn hash (walk n s)).cycles ≤ 1396*n := by
  induction n generalizing s with
  | zero => simp [walk, evalWithAnswerFn_pure]
  | succ n ih =>
      simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have h := ih (afterIteration s
        (evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
          (ShrincsSignAuthHashFrame.pairQuery (selected s)))))
      have hc := cost_bounds s
      exact ⟨by omega, by omega⟩

theorem thirteen_bounds (hash : Hash) (s : MachineState) :
    (evalWithAnswerFn hash (walk 13 s)).steps ≤ 14261 ∧
    (evalWithAnswerFn hash (walk 13 s)).cycles ≤ 18148 := walk_bounds hash 13 s

theorem walk_invariant (hash : Hash) (n base level : Nat) (s : MachineState)
    (hlen : level+n ≤ 13) (h : ShrincsSignAuthInvariant.Invariant base level s) :
    ShrincsSignAuthInvariant.Invariant base (level+n)
      (evalWithAnswerFn hash (walk n s)).state := by
  induction n generalizing level s with
  | zero => simpa only [walk, evalWithAnswerFn_pure, Nat.add_zero] using h
  | succ n ih =>
      simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
        (ShrincsSignAuthHashFrame.pairQuery (selected s)))
      have hs := ShrincsSignAuthInvariant.next_invariant base level s answer (by omega) h
      have ht := ih (level+1) (afterIteration s answer) (by omega) hs
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-- All thirteen compiled iterations, with their total charges separated from
an arbitrary continuation at the authentication-loop exit. -/
theorem execute_thirteen_trace (fuel base : Nat) (s : MachineState)
    (hfuel : 14261 ≤ fuel) (hsize : base+208 ≤ 6000) (halign : base % 8 = 0)
    (hinv : ShrincsSignAuthInvariant.Invariant base 0 s) :
    execute ShrincsMachine.signImage fuel s = (do
      let t ← walk 13 s
      (fun r : Execution => r.charge t.cycles 13) <$>
        execute ShrincsMachine.signImage (fuel-t.steps) t.state) := by
  rw [execute_thirteen fuel base s hfuel hsize halign hinv, run_eq_walk]

theorem thirteen_trace_exit (hash : Hash) (base : Nat) (s : MachineState)
    (hinv : ShrincsSignAuthInvariant.Invariant base 0 s) :
    (evalWithAnswerFn hash (walk 13 s)).state.pc = 10148 :=
  (ShrincsSignAuthInvariant.finished base _
    (walk_invariant hash 13 base 0 s (by decide) hinv)).1

end ShrincsGolfCandidate.ShrincsSignAuthCost
#print axioms ShrincsGolfCandidate.ShrincsSignAuthCost.run_eq_walk
#print axioms ShrincsGolfCandidate.ShrincsSignAuthCost.thirteen_bounds

#print axioms ShrincsGolfCandidate.ShrincsSignAuthCost.execute_thirteen_trace
#print axioms ShrincsGolfCandidate.ShrincsSignAuthCost.thirteen_trace_exit
