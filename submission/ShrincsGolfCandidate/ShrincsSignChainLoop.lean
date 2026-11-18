import ShrincsGolfCandidate.ShrincsSignChainStep

/-! All fifteen hashes in a signing XMSS leaf's WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsSignChainLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsSignChainStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def answer (hash : Hash) (depth : Fin 10) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsSignChainHelper.frame depth).toState ((ShrincsSignChainCall.callHash depth).toState s))))

def run (hash : Hash) (depth : Fin 10) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if i < 15 then run hash depth n (i+1) (next depth s (answer hash depth s)) else s

structure Invariant (depth : Fin 10) (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignChainHelper.stack depth)
  counter : s.getReg .x24 = BitVec.ofNat 64 i
  limit : s.getReg .x21 = 15

theorem next_invariant (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 15)
    (hs : Invariant depth i.val s) :
    Invariant depth (i.val+1) (next depth s (answer hash depth s)) :=
  ⟨next_stack depth s _, next_counter depth s _ i hs.counter,
    (next_limit depth s _).trans hs.limit⟩

theorem execute_loop (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant depth i s) (hp : s.pc = 9000) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+807*n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash depth n i s))).charge (1106*n) n := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 15 := by omega
    let j : Fin 15 := ⟨i,hi⟩
    rw [show fuel+807*(n+1) = (fuel+807*n)+807 by omega,
      execute_step s depth hp hs.stack (fuel+807*n)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
    change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+807*n)
      (next depth s (answer hash depth s)))).charge 1106 1 = _
    rw [run, if_pos hi]
    cases n with
    | zero =>
      simp only [run, Nat.mul_zero, Nat.add_zero]
    | succ n =>
      have hpc : (next depth s (answer hash depth s)).pc = 9000 := by
        rw [next_pc depth s _ j hs.counter hs.limit, ShrincsSignChainStep.nextPc, if_neg]
        have hj : j.val = i := rfl
        omega
      rw [ih (i+1) _ (by omega) (next_invariant hash depth s j hs) hpc fuel, charge_charge]
      rw [show 1106 + 1106*(n+1) = 1106*(n+1+1) by omega,
        show 1+(n+1) = n+1+1 by omega]

theorem end_invariant (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant depth i s) :
    Invariant depth (i+n) (run hash depth n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, if_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_invariant hash depth s ⟨i,hi⟩ hs)

theorem exit_pc (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n = 15) (hs : Invariant depth i s) :
    (run hash depth n i s).pc = 9064 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, if_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [next_pc depth s _ ⟨i,hi⟩ hs.counter hs.limit, ShrincsSignChainStep.nextPc, if_pos (by dsimp; omega)]
    | succ n =>
      exact ih (i+1) _ (by omega) (by omega) (next_invariant hash depth s ⟨i,hi⟩ hs)

theorem execute_fifteen (hash : Hash) (depth : Fin 10) (s : MachineState)
    (hs : Invariant depth 0 s) (hp : s.pc = 9000) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12105) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash depth 15 0 s))).charge 16590 15 :=
  execute_loop hash depth 15 0 s (by decide) hs hp fuel

end ShrincsGolfCandidate.ShrincsSignChainLoop
#print axioms ShrincsGolfCandidate.ShrincsSignChainLoop.execute_fifteen
#print axioms ShrincsGolfCandidate.ShrincsSignChainLoop.exit_pc
