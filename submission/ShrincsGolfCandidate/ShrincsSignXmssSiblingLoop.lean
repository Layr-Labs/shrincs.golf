import ShrincsGolfCandidate.ShrincsSignXmssSiblingIteration

/-! Generate the nine authentication nodes of one signing XMSS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignXmssSiblingIteration (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def total (cost : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => cost i+total cost n (i+1)

def stepCost (i : Nat) : Nat := ShrincsSignTreeExecution.steps i+(if i < 8 then 40 else 33)
def cycleCost (i : Nat) : Nat := ShrincsSignTreeExecution.cycles i+(if i < 8 then 40 else 33)
def blockCost (i : Nat) : Nat := ShrincsSignTreeExecution.blocks i

def run (hash : Hash) (tree : Fin 5) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 9 then
      run hash tree n (i+1) (ShrincsSignXmssSiblingIteration.result hash tree ⟨i,h⟩ s)
    else s

theorem execute_loop (hash : Hash) (tree : Fin 5) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 9) (hs : Invariant tree i s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+total stepCost n i) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash tree n i s))).charge
        (total cycleCost n i) (total blockCost n i) := by
  induction n generalizing i s fuel with
  | zero => simp only [total, run, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 9 := by omega
    let j : Fin 9 := ⟨i,hi⟩
    have hit := ShrincsSignXmssSiblingIteration.execute_iteration hash tree j s hs
      (fuel+total stepCost n (i+1))
    have hsteps : fuel+total stepCost (n+1) i =
        (fuel+total stepCost n (i+1))+ShrincsSignTreeExecution.steps j.val+
          ShrincsSignXmssSiblingStore.count j := by
      simp only [total, stepCost, ShrincsSignXmssSiblingStore.count, j]
      omega
    rw [hsteps, hit]
    rw [run, dif_pos hi,
      ih (i+1) _ (by omega) (ShrincsSignXmssSiblingIteration.next_invariant hash tree j s hs) fuel,
      charge_charge]
    rfl

theorem end_invariant (hash : Hash) (tree : Fin 5) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 9) (hs : Invariant tree i s) :
    Invariant tree (i+n) (run hash tree n i s) := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 9 := by omega
    rw [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (ShrincsSignXmssSiblingIteration.next_invariant hash tree ⟨i,hi⟩ s hs)

theorem exit_pc (hash : Hash) (tree : Fin 5) (s : MachineState) (hs : Invariant tree 0 s) :
    (run hash tree 9 0 s).pc = 6448 := by
  have h := (end_invariant hash tree 9 0 s (by decide) hs).pc
  simpa only [Nat.zero_add, show ¬ (9 < 9) by decide, if_false] using h

theorem path_costs : total stepCost 9 0 = 236147347 ∧ total cycleCost 9 0 = 323391774 ∧
    total blockCost 9 0 = 291772 := by decide

theorem execute_nine (hash : Hash) (tree : Fin 5) (s : MachineState)
    (hs : Invariant tree 0 s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236147347) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash tree 9 0 s))).charge
        323391774 291772 := by
  have h := execute_loop hash tree 9 0 s (by decide) hs fuel
  simpa only [path_costs.1, path_costs.2.1, path_costs.2.2] using h

end ShrincsGolfCandidate.ShrincsSignXmssSiblingLoop
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingLoop.execute_nine
