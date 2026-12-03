import ShrincsGolfCandidate.ShrincsSignForsSiblingIteration

/-! Generate the thirteen authentication nodes of one signing FORS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingLoop
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSiblingIteration (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def total (cost : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => cost i+total cost n (i+1)

def stepCost (i : Nat) : Nat := ShrincsSignForsTreeExecution.steps i+(if i < 15 then 12 else 5)
def cycleCost (i : Nat) : Nat := ShrincsSignForsTreeExecution.cycles i+(if i < 15 then 12 else 5)
def blockCost (i : Nat) : Nat := ShrincsSignForsTreeExecution.blocks i

def run (hash : Hash) (tree : Fin 8) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 16 then
      run hash tree n (i+1) (ShrincsSignForsSiblingIteration.result hash tree ⟨i,h⟩ s)
    else s

theorem execute_loop (hash : Hash) (tree : Fin 8) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 16) (hs : Invariant tree i s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+total stepCost n i) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash tree n i s))).charge
        (total cycleCost n i) (total blockCost n i) := by
  induction n generalizing i s fuel with
  | zero => simp only [total, run, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 16 := by omega
    let j : Fin 16 := ⟨i,hi⟩
    have hit := ShrincsSignForsSiblingIteration.execute_iteration hash tree j s hs
      (fuel+total stepCost n (i+1))
    have hsteps : fuel+total stepCost (n+1) i =
        (fuel+total stepCost n (i+1))+ShrincsSignForsTreeExecution.steps j.val+
          ShrincsSignForsSiblingStore.count j := by
      simp only [total, stepCost, ShrincsSignForsSiblingStore.count, j]
      omega
    rw [hsteps, hit]
    rw [run, dif_pos hi,
      ih (i+1) _ (by omega) (ShrincsSignForsSiblingIteration.next_invariant hash tree j s hs) fuel,
      charge_charge]
    rfl

theorem end_invariant (hash : Hash) (tree : Fin 8) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 16) (hs : Invariant tree i s) :
    Invariant tree (i+n) (run hash tree n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 16 := by omega
    rw [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (ShrincsSignForsSiblingIteration.next_invariant hash tree ⟨i,hi⟩ s hs)

theorem exit_pc (hash : Hash) (tree : Fin 8) (s : MachineState) (hs : Invariant tree 0 s) :
    (run hash tree 16 0 s).pc = 4892 := by
  have h := (end_invariant hash tree 16 0 s (by decide) hs).pc
  simpa only [Nat.zero_add, show ¬ (16 < 16) by decide, if_false] using h

theorem path_costs : total stepCost 16 0 = 173389619 ∧ total cycleCost 16 0 = 232169730 ∧
    total blockCost 16 0 = 196589 := by decide

theorem execute_thirteen (hash : Hash) (tree : Fin 8) (s : MachineState)
    (hs : Invariant tree 0 s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+173389619) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash tree 16 0 s))).charge
        232169730 196589 := by
  have h := execute_loop hash tree 16 0 s (by decide) hs fuel
  simpa only [path_costs.1, path_costs.2.1, path_costs.2.2] using h

end ShrincsGolfCandidate.ShrincsSignForsSiblingLoop
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingLoop.execute_thirteen
