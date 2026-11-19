import ShrincsGolfCandidate.ShrincsSignXmssAuthInvariant

/-! The compiled authentication loop as nine explicit oracle queries.
Remaining interpreter fuel and all charges are retained in the continuation.
-/
namespace ShrincsGolfCandidate.ShrincsSignXmssAuthLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthIteration ShrincsSignAuthSelect ShrincsSignXmssAuthInvariant
open ShrincsSignAuthLoop (run cost_bounds)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem entry_eq (s : MachineState) (hp : s.pc = 9652)
    (hsp : s.getReg .x2 = 16775840) : ShrincsSignAuthLoad.entry.toState s 9652 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> simp_all [ShrincsSignAuthLoad.entry, SymState.toState, SymState.init,
      RegFile.init, RegFile.get, RegFile.set, E.eval, MachineState.getReg]
  · exact hp.symm

/-- Enough fuel for the slower branch at every remaining level suffices. -/
theorem execute_loop (n fuel base level : Nat) (s : MachineState)
    (hfuel : 1097*n ≤ fuel) (hlevels : level+n ≤ 9)
    (hsize : base+144 ≤ 6000) (halign : base % 8 = 0)
    (hinv : Invariant base level s) :
    execute ShrincsMachine.signImage fuel s = run n fuel s := by
  induction n generalizing fuel level s with
  | zero => rfl
  | succ n ih =>
      have hl : level < 9 := by omega
      have hs := safe_at_level base level s hl hinv hsize halign
      have hc := cost_bounds s
      have hp : s.pc = 9652 := by simpa [show level ≠ 9 by omega] using hinv.pc
      have hsplit : fuel - (973 + cost s) + 973 + cost s = fuel := by omega
      have hone := execute_iteration s hs.1 hs.2 (fuel - (973 + cost s))
      rw [entry_eq s hp hinv.stack, hsplit] at hone
      rw [hone]
      unfold run
      congr 1
      funext answer
      rw [ih (fuel - (973 + cost s)) (level+1) (afterIteration s answer)
        (by omega) (by omega) (next_invariant base level s answer hl hinv)]

theorem execute_nine (fuel base : Nat) (s : MachineState)
    (hfuel : 9873 ≤ fuel) (hsize : base+144 ≤ 6000) (halign : base % 8 = 0)
    (hinv : Invariant base 0 s) :
    execute ShrincsMachine.signImage fuel s = run 9 fuel s :=
  execute_loop 9 fuel base 0 s hfuel (by decide) hsize halign hinv

end ShrincsGolfCandidate.ShrincsSignXmssAuthLoop
#print axioms ShrincsGolfCandidate.ShrincsSignXmssAuthLoop.execute_nine
