import ShrincsGolfCandidate.ShrincsSignForsSigningIteration

/-! Execute all ten FORS signing trees before recovering the FORS public key. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSigningLoop
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSigningIteration (Ready)
open ShrincsSignForsSiblingLoop (total)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def stepCost (i : Nat) : Nat := 44297014+172+(if i < 7 then 20 else 5)
def cycleCost (i : Nat) : Nat := 103077125+(471+(if i < 7 then 23 else 5))
def blockCost (_ : Nat) : Nat := 196590

def run (hash : Hash) : Nat → Nat → MachineState → MachineState
  | 0, _, s => s
  | n+1, i, s => if h : i < 8 then
      run hash n (i+1) (ShrincsSignForsSigningIteration.result hash ⟨i,h⟩ s)
    else s

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 8) (hs : ∀ hi : i < 8, Ready ⟨i,hi⟩ s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+total stepCost n i) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash n i s))).charge
        (total cycleCost n i) (total blockCost n i) := by
  induction n generalizing i s fuel with
  | zero => simp only [total, run, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 8 := by omega
    let j : Fin 8 := ⟨i,hi⟩
    have hit := ShrincsSignForsSigningIteration.execute_iteration hash j s (hs hi)
      (fuel+total stepCost n (i+1))
    have hsteps : fuel+total stepCost (n+1) i =
        (fuel+total stepCost n (i+1))+44297014+172+ShrincsSignForsSecretStore.steps j := by
      simp only [total, stepCost, ShrincsSignForsSecretStore.steps, j]
      omega
    have hnext (hj : i+1 < 8) :
        Ready ⟨i+1,hj⟩ (ShrincsSignForsSigningIteration.result hash j s) :=
      ShrincsSignForsSigningIteration.next_ready hash ⟨i,by omega⟩ s
    rw [hsteps, hit, run, dif_pos hi, ih (i+1) _ (by omega) hnext fuel, charge_charge]
    rfl

theorem exit_pc (hash : Hash) (n i : Nat) (s : MachineState) (hn : 0 < n) (h : i+n = 8) :
    (run hash n i s).pc = 4840 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 8 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      simp only [run]
      rw [ShrincsSignForsSigningIteration.result_pc, ShrincsSignForsSecretStore.stop,
        if_neg (by dsimp; omega)]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem exit_stack (hash : Hash) (n i : Nat) (s : MachineState) (hn : 0 < n) (h : i+n ≤ 8) :
    (run hash n i s).getReg .x2 = 16776128 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 8 := by omega
    rw [run, dif_pos hi]
    cases n with
    | zero =>
      exact (ShrincsSignForsSecretStore.constants ⟨i,hi⟩ _).1
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem costs : total stepCost 8 0 = 354377633 ∧ total cycleCost 8 0 = 824620934 ∧
    total blockCost 8 0 = 1572720 := by decide

theorem execute_ten (hash : Hash) (s : MachineState) (hs : Ready 0 s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+354377633) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash 8 0 s))).charge
        824620934 1572720 := by
  have h := execute_loop hash 8 0 s (by decide) (fun _ => hs) fuel
  simpa only [costs.1, costs.2.1, costs.2.2] using h

end ShrincsGolfCandidate.ShrincsSignForsSigningLoop
#print axioms ShrincsGolfCandidate.ShrincsSignForsSigningLoop.execute_ten
