import ShrincsGolfCandidate.ShrincsKeygenChainStep

/-! Exact execution and costs for all fifteen key-generation chain hashes. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsKeygenChainStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def answer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsKeygenChainHelper.frame.res.toState (callHash.res.toState s))))

def run (hash : Hash) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 15 then run hash n (i+1) (next s ⟨i, h⟩ (answer hash s)) else s

structure Invariant (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16770000
  counter : s.getReg .x23 = BitVec.ofNat 64 i
  limit : s.getReg .x20 = 15

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 15) :
    Invariant (i.val+1) (next s i (answer hash s)) :=
  ⟨next_stack s i _, next_counter s i _, next_limit s i _⟩

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant i s) (hp : s.pc = 4740) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+807*n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (run hash n i s))).charge (1106*n) n := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 15 := by omega
    let j : Fin 15 := ⟨i, hi⟩
    rw [show fuel+807*(n+1) = (fuel+807*n)+807 by omega,
      execute_step s j hp hs.stack hs.counter hs.limit (fuel+807*n)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
    change (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+807*n)
      (next s j (answer hash s)))).charge 1106 1 = _
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run, Nat.mul_zero, Nat.add_zero]
      rfl
    | succ n =>
      have hpc : (next s j (answer hash s)).pc = 4740 := by
        rw [next_pc, ShrincsKeygenChainStep.nextPc, if_neg]
        have hj : j.val = i := rfl
        omega
      rw [ih (i+1) _ (by omega) (next_invariant hash s j) hpc fuel, charge_charge]
      rw [show 1106 + 1106*(n+1) = 1106*(n+1+1) by omega,
        show 1+(n+1) = n+1+1 by omega]

theorem end_invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant i s) : Invariant (i+n) (run hash n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_invariant hash s ⟨i, hi⟩)

theorem exit_pc (hash : Hash) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n = 15) : (run hash n i s).pc = 4804 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 15 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [next_pc, ShrincsKeygenChainStep.nextPc, if_pos (by dsimp; omega)]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem execute_fifteen (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (hp : s.pc = 4740) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12105) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (run hash 15 0 s))).charge 16590 15 :=
  execute_loop hash 15 0 s (by decide) hs hp fuel

end ShrincsGolfCandidate.ShrincsKeygenChainLoop
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainLoop.execute_fifteen
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainLoop.exit_pc
