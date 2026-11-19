import ShrincsGolfCandidate.ShrincsSignForsSigningIteration

/-! Execute all ten FORS signing trees before recovering the FORS public key. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSigningLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSigningIteration (Ready)
open ShrincsSignForsSiblingLoop (total)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def stepCost (i : Nat) : Nat := 22118724+803+(if i < 9 then 49 else 33)
def cycleCost (i : Nat) : Nat := 29462164+(1102+(if i < 9 then 52 else 33))
def blockCost (_ : Nat) : Nat := 24561

def run (hash : Hash) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 10 then
      run hash n (i+1) (ShrincsSignForsSigningIteration.result hash ⟨i,h⟩ s)
    else s

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 10) (hs : ∀ hi : i < 10, Ready ⟨i,hi⟩ s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+total stepCost n i) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash n i s))).charge
        (total cycleCost n i) (total blockCost n i) := by
  induction n generalizing i s fuel with
  | zero => simp only [total, run, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 10 := by omega
    let j : Fin 10 := ⟨i,hi⟩
    have hit := ShrincsSignForsSigningIteration.execute_iteration hash j s (hs hi)
      (fuel+total stepCost n (i+1))
    have hsteps : fuel+total stepCost (n+1) i =
        (fuel+total stepCost n (i+1))+22118724+803+ShrincsSignForsSecretStore.steps j := by
      simp only [total, stepCost, ShrincsSignForsSecretStore.steps, j]
      omega
    have hnext (hj : i+1 < 10) :
        Ready ⟨i+1,hj⟩ (ShrincsSignForsSigningIteration.result hash j s) :=
      ShrincsSignForsSigningIteration.next_ready hash ⟨i,by omega⟩ s
    rw [hsteps, hit, run, dif_pos hi, ih (i+1) _ (by omega) hnext fuel, charge_charge]
    rfl

theorem exit_pc (hash : Hash) (n i : Nat) (s : MachineState) (hn : 0 < n) (h : i+n = 10) :
    (run hash n i s).pc = 5780 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 10 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [ShrincsSignForsSigningIteration.result_pc, ShrincsSignForsSecretStore.stop,
        if_neg (by dsimp; omega)]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem exit_stack (hash : Hash) (n i : Nat) (s : MachineState) (hn : 0 < n) (h : i+n ≤ 10) :
    (run hash n i s).getReg .x2 = 16776128 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 10 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      exact (ShrincsSignForsSecretStore.constants ⟨i,hi⟩ _).1
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem costs : total stepCost 10 0 = 221195744 ∧ total cycleCost 10 0 = 294633161 ∧
    total blockCost 10 0 = 245610 := by decide

theorem execute_ten (hash : Hash) (s : MachineState) (hs : Ready 0 s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+221195744) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash 10 0 s))).charge
        294633161 245610 := by
  have h := execute_loop hash 10 0 s (by decide) (fun _ => hs) fuel
  simpa only [costs.1, costs.2.1, costs.2.2] using h

end ShrincsGolfCandidate.ShrincsSignForsSigningLoop
#print axioms ShrincsGolfCandidate.ShrincsSignForsSigningLoop.execute_ten
