import ShrincsGolfCandidate.ShrincsWotsChainInvariant

/-! Repeated execution of the compiled WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainStep ShrincsWotsChainInvariant
open ShrincsForsAuthCost (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def answer (hash : Hash) (s : MachineState) (i : Fin 15) : BitVec 256 :=
  hash (query s i)
def nextState (hash : Hash) (s : MachineState) (i : Fin 15) : MachineState :=
  next s i (answer hash s i)

def run (hash : Hash) : Nat → Nat → MachineState → Trace
  | 0, _, s => ⟨s, 0, 0⟩
  | n+1, i, s =>
    if h : i < 15 then
      let j : Fin 15 := ⟨i, h⟩
      let rest := run hash n (i+1) (nextState hash s j)
      ⟨rest.state, advanceCost j+802+rest.steps, 1101+advanceCost j+rest.cycles⟩
    else ⟨s, 0, 0⟩

theorem costs (i : Fin 15) : advanceCost i ≤ 5 := by
  unfold advanceCost
  split <;> omega

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) (h : i+n ≤ 15) :
    (run hash n i s).steps ≤ 807*n ∧ (run hash n i s).cycles ≤ 1106*n := by
  induction n generalizing i s with
  | zero => simp [run]
  | succ n ih =>
    have hi : i < 15 := by omega
    have hr := ih (i+1) (nextState hash s ⟨i, hi⟩) (by omega)
    have hc := costs ⟨i, hi⟩
    simp only [run, dif_pos hi]
    exact ⟨by omega, by omega⟩

private theorem execute_one (hash : Hash) (s : MachineState) (i : Fin 15)
    (hs : Invariant i.val s) (hp : s.pc = 5624) (fuel : Nat) (hf : 807 ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(advanceCost i+802)) (nextState hash s i))).charge (1101+advanceCost i) 1 := by
  have hc := costs i
  have he := execute_step s i (fuel-(advanceCost i+802))
  rw [start_eq s i hs hp, show fuel-(advanceCost i+802)+advanceCost i+802 = fuel by omega] at he
  rw [he]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  rfl

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant i s) (hp : s.pc = 5624)
    (fuel : Nat) (hf : 807*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(run hash n i s).steps) (run hash n i s).state)).charge
        (run hash n i s).cycles n := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.sub_zero, charge_zero]
  | succ n ih =>
    have hi : i < 15 := by omega
    let j : Fin 15 := ⟨i, hi⟩
    have hc := costs j
    rw [execute_one hash s j hs hp fuel (by omega)]
    simp only [run, dif_pos hi]
    by_cases hn : n = 0
    · subst n
      dsimp only [run]
      rfl
    · have hp' : (nextState hash s j).pc = 5624 := by
        rw [nextState, next_pc]
        unfold ShrincsWotsChainAdvance.nextPc
        rw [if_neg]
        have hj : j.val = i := rfl
        omega
      have hr := ih (i+1) (nextState hash s j) (by omega)
        (next_invariant s j _) hp' (fuel-(advanceCost j+802)) (by omega)
      rw [hr, charge_charge]
      rw [Nat.sub_sub]
      rw [show 1+n = n+1 by omega]

theorem invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 15) (hs : Invariant i s) :
    Invariant (i+n) (run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa [run] using hs
  | succ n ih =>
    have hi : i < 15 := by omega
    have hr := ih (i+1) (nextState hash s ⟨i, hi⟩) (by omega)
      (next_invariant s ⟨i, hi⟩ _)
    simp only [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem full_chain_bounds (hash : Hash) (s : MachineState) (i : Fin 15) :
    (run hash (15-i.val) i.val s).steps ≤ 12105 ∧
    (run hash (15-i.val) i.val s).cycles ≤ 16590 := by
  have hi := i.isLt
  have hb := bounds hash (15-i.val) i.val s (by omega)
  constructor <;> omega

theorem execute_full_chain (hash : Hash) (s : MachineState) (i : Fin 15)
    (hs : Invariant i.val s) (hp : s.pc = 5624) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12105) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+12105-(run hash (15-i.val) i.val s).steps)
        (run hash (15-i.val) i.val s).state)).charge
        (run hash (15-i.val) i.val s).cycles (15-i.val) := by
  have hi := i.isLt
  exact execute_loop hash (15-i.val) i.val s (by omega) hs hp (fuel+12105) (by omega)

end ShrincsGolfCandidate.ShrincsWotsChainLoop
#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoop.execute_loop

#print axioms ShrincsGolfCandidate.ShrincsWotsChainLoop.execute_full_chain
