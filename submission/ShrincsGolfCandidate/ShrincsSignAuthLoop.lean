import ShrincsGolfCandidate.ShrincsSignAuthInvariant

/-! The compiled authentication loop as thirteen explicit oracle queries.
Remaining interpreter fuel and all charges are retained in the continuation.
-/
namespace ShrincsGolfCandidate.ShrincsSignAuthLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthIteration ShrincsSignAuthSelect ShrincsSignAuthInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def run : Nat → Nat → MachineState → OracleComp HashSpec Execution
  | 0, fuel, s => execute ShrincsMachine.signImage fuel s
  | n+1, fuel, s => do
      let answer ← OracleSpec.query (spec := HashSpec) (ShrincsSignAuthHashFrame.pairQuery (selected s))
      (fun r : Execution => r.charge (cost s + 1272) 1) <$>
        run n (fuel - (973 + cost s)) (afterIteration s answer)

private theorem entry_eq (s : MachineState) (hp : s.pc = 9652)
    (hsp : s.getReg .x2 = 16775840) : ShrincsSignAuthLoad.entry.toState s 9652 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [ShrincsSignAuthLoad.entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

theorem cost_bounds (s : MachineState) : 123 ≤ cost s ∧ cost s ≤ 124 := by
  unfold cost
  split <;> omega

/-- Enough fuel for the slower branch at every remaining level suffices. -/
theorem execute_loop (n fuel base level : Nat) (s : MachineState)
    (hfuel : 1097*n ≤ fuel) (hlevels : level+n ≤ 13)
    (hsize : base+208 ≤ 6000) (halign : base % 8 = 0)
    (hinv : Invariant base level s) :
    execute ShrincsMachine.signImage fuel s = run n fuel s := by
  induction n generalizing fuel level s with
  | zero => rfl
  | succ n ih =>
      have hl : level < 13 := by omega
      have hs := safe_at_level base level s hl hinv hsize halign
      have hc := cost_bounds s
      have hp : s.pc = 9652 := by simpa [show level ≠ 13 by omega] using hinv.pc
      have hsplit : fuel - (973 + cost s) + 973 + cost s = fuel := by omega
      have hone := execute_iteration s hs.1 hs.2 (fuel - (973 + cost s))
      rw [entry_eq s hp hinv.stack, hsplit] at hone
      rw [hone]
      unfold run
      congr 1
      funext answer
      rw [ih (fuel - (973 + cost s)) (level+1) (afterIteration s answer)
        (by omega) (by omega) (next_invariant base level s answer hl hinv)]

theorem execute_thirteen (fuel base : Nat) (s : MachineState)
    (hfuel : 14261 ≤ fuel) (hsize : base+208 ≤ 6000) (halign : base % 8 = 0)
    (hinv : Invariant base 0 s) :
    execute ShrincsMachine.signImage fuel s = run 13 fuel s :=
  execute_loop 13 fuel base 0 s hfuel (by decide) hsize halign hinv

end ShrincsGolfCandidate.ShrincsSignAuthLoop
#print axioms ShrincsGolfCandidate.ShrincsSignAuthLoop.execute_thirteen
