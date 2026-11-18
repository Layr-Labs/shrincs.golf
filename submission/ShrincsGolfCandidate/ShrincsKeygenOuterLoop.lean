import ShrincsGolfCandidate.ShrincsKeygenIteration

/-! Exact execution and costs for all thirty-five key-generation WOTS chains. -/
namespace ShrincsGolfCandidate.ShrincsKeygenOuterLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsKeygenIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def run (hash : Hash) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 35 then run hash n (i+1) (next hash s ⟨i, h⟩) else s

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant i s) (hp : s.pc = 4680) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12945*n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (run hash n i s))).charge (17729*n) (16*n) := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i, hi⟩
    rw [show fuel+12945*(n+1) = (fuel+12945*n)+12945 by omega,
      execute_iteration hash s j hs hp (fuel+12945*n)]
    change (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12945*n)
      (next hash s j))).charge 17729 16 = _
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run, Nat.mul_zero, Nat.add_zero]
      rfl
    | succ n =>
      have hpc : (next hash s j).pc = 4680 := by
        rw [next_pc, if_neg]
        have hj : j.val = i := rfl
        omega
      rw [ih (i+1) _ (by omega) (next_invariant hash s j hs) hpc fuel, charge_charge]
      rw [show 17729 + 17729*(n+1) = 17729*(n+1+1) by omega,
        show 16+16*(n+1) = 16*(n+1+1) by omega]

theorem end_invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant i s) : Invariant (i+n) (run hash n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_invariant hash s ⟨i, hi⟩ hs)

theorem exit_pc (hash : Hash) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n = 35) : (run hash n i s).pc = 4940 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [next_pc, if_pos (by dsimp; omega)]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem execute_thirty_five (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (hp : s.pc = 4680) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+453075) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (run hash 35 0 s))).charge 620515 560 :=
  execute_loop hash 35 0 s (by decide) hs hp fuel

end ShrincsGolfCandidate.ShrincsKeygenOuterLoop
#print axioms ShrincsGolfCandidate.ShrincsKeygenOuterLoop.execute_thirty_five
#print axioms ShrincsGolfCandidate.ShrincsKeygenOuterLoop.exit_pc
