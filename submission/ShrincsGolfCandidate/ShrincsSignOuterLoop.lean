import ShrincsGolfCandidate.ShrincsSignIteration

/-! Execute all 35 endpoint-generating chains of a signing XMSS leaf. -/
namespace ShrincsGolfCandidate.ShrincsSignOuterLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignIteration (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def run (hash : Hash) (depth : Fin 10) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if i < 35 then run hash depth n (i+1) (ShrincsSignIteration.result hash depth s) else s

theorem execute_loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant depth i s) (hp : s.pc = 8940) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12945*n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash depth n i s))).charge (17729*n) (16*n) := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    rw [show fuel+12945*(n+1) = (fuel+12945*n)+12945 by omega,
      ShrincsSignIteration.execute_iteration hash depth s j hs hp (fuel+12945*n)]
    change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12945*n)
      (ShrincsSignIteration.result hash depth s))).charge 17729 16 = _
    rw [run, if_pos hi]
    cases n with
    | zero =>
      simp only [run, Nat.mul_zero, Nat.add_zero]
    | succ n =>
      have hpc : (ShrincsSignIteration.result hash depth s).pc = 8940 := by
        rw [ShrincsSignIteration.next_pc hash depth s j hs, ShrincsSignEndpoint.nextPc, if_neg]
        have hj : j.val = i := rfl
        omega
      rw [ih (i+1) _ (by omega) (ShrincsSignIteration.next_invariant hash depth s j hs) hpc fuel, charge_charge]
      rw [show 17729 + 17729*(n+1) = 17729*(n+1+1) by omega,
        show 16+16*(n+1) = 16*(n+1+1) by omega]

theorem end_invariant (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant depth i s) :
    Invariant depth (i+n) (run hash depth n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [run, if_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (ShrincsSignIteration.next_invariant hash depth s ⟨i,hi⟩ hs)

theorem exit_pc (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n = 35) (hs : Invariant depth i s) :
    (run hash depth n i s).pc = 9200 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [run, if_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [ShrincsSignIteration.next_pc hash depth s ⟨i,hi⟩ hs, ShrincsSignEndpoint.nextPc, if_pos (by dsimp; omega)]
    | succ n =>
      exact ih (i+1) _ (by omega) (by omega) (ShrincsSignIteration.next_invariant hash depth s ⟨i,hi⟩ hs)

theorem execute_thirty_five (hash : Hash) (depth : Fin 10) (s : MachineState)
    (hs : Invariant depth 0 s) (hp : s.pc = 8940) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+453075) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash depth 35 0 s))).charge 620515 560 :=
  execute_loop hash depth 35 0 s (by decide) hs hp fuel

end ShrincsGolfCandidate.ShrincsSignOuterLoop
#print axioms ShrincsGolfCandidate.ShrincsSignOuterLoop.execute_thirty_five
#print axioms ShrincsGolfCandidate.ShrincsSignOuterLoop.exit_pc
