import ShrincsGolfCandidate.ShrincsSignWotsInvariant

/-! Execution and resource bounds for all 35 WOTS signing elements. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsInvariant (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

structure Trace where
  state : MachineState
  steps : Nat
  cycles : Nat
  blocks : Nat

def run (hash : Hash) : Nat → Nat → MachineState → Trace
  | 0, _, s => ⟨s,0,0,0⟩
  | n+1, i, s =>
    if hi : i < 35 then
      let j : Fin 35 := ⟨i,hi⟩
      if hd : (s.getByte (BitVec.ofNat 64 (16776424+j.val))).toNat ≤ 15 then
        let t := ShrincsSignWotsIteration.result hash s j hd
        let rest := run hash n (i+1) t
        ⟨rest.state, ShrincsSignWotsIteration.steps s j hd+rest.steps,
          ShrincsSignWotsIteration.cycles s j hd+rest.cycles,
          ShrincsSignWotsIteration.blocks s j hd+rest.blocks⟩
      else ⟨s,0,0,0⟩
    else ⟨s,0,0,0⟩

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) :
    (run hash n i s).steps ≤ 12949*n ∧ (run hash n i s).cycles ≤ 17733*n ∧
      (run hash n i s).blocks ≤ 16*n := by
  induction n generalizing i s with
  | zero => simp only [run, Nat.mul_zero, le_refl, and_self]
  | succ n ih =>
    rw [run]
    split
    · rename_i hi
      dsimp only
      split
      · rename_i hd
        have hr := ih (i+1) (ShrincsSignWotsIteration.result hash s ⟨i,hi⟩ hd)
        have hc := ShrincsSignWotsIteration.bounds s ⟨i,hi⟩ hd
        dsimp only
        exact ⟨by omega,by omega,by omega⟩
      · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant i s) : Invariant (i+n) (run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [run, dif_pos hi, dif_pos hd]
    have hr := ih (i+1) (ShrincsSignWotsIteration.result hash s ⟨i,hi⟩ hd) (by omega)
      (ShrincsSignWotsInvariant.next hash s ⟨i,hi⟩ hd hs)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : Invariant i s) (hp : s.pc = 6700)
    (fuel : Nat) (hf : 12949*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel-(run hash n i s).steps) (run hash n i s).state)).charge
        (run hash n i s).cycles (run hash n i s).blocks := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.sub_zero, charge_zero]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    have hd := hs.digits j
    dsimp only [j] at hd
    have hc := ShrincsSignWotsIteration.bounds s j hd
    have he := ShrincsSignWotsIteration.execute_iteration hash s j hd hp hs.stack hs.counter
      hs.base hs.limit hs.pointer hs.alignment (fuel-ShrincsSignWotsIteration.steps s j hd)
    rw [show fuel-ShrincsSignWotsIteration.steps s j hd+ShrincsSignWotsIteration.steps s j hd = fuel by omega] at he
    rw [he]
    simp only [run, dif_pos hi, dif_pos hd]
    by_cases hz : n = 0
    · subst n
      simp only [run, Nat.add_zero, j]
    · have hp' : (ShrincsSignWotsIteration.result hash s j hd).pc = 6700 := by
        rw [ShrincsSignWotsIteration.result_pc]
        change (if i = 34 then 6840#64 else 6700#64) = 6700
        exact if_neg (by omega)
      have hr := ih (i+1) (ShrincsSignWotsIteration.result hash s j hd) (by omega)
        (ShrincsSignWotsInvariant.next hash s j hd hs) hp'
        (fuel-ShrincsSignWotsIteration.steps s j hd) (by omega)
      rw [hr, charge_charge, Nat.sub_sub]

theorem pc (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n = 35) (hn : 0 < n) (hs : Invariant i s) : (run hash n i s).state.pc = 6840 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [run, dif_pos hi, dif_pos hd]
    by_cases hz : n = 0
    · subst n
      simp only [run]
      rw [ShrincsSignWotsIteration.result_pc]
      change (if i = 34 then 6840#64 else 6700#64) = 6840
      exact if_pos (by omega)
    · exact ih (i+1) _ (by omega) (by omega)
        (ShrincsSignWotsInvariant.next hash s ⟨i,hi⟩ hd hs)

theorem execute_all (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (hp : s.pc = 6700) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+453215) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+453215-(run hash 35 0 s).steps) (run hash 35 0 s).state)).charge
        (run hash 35 0 s).cycles (run hash 35 0 s).blocks :=
  execute_loop hash 35 0 s (by decide) hs hp (fuel+453215) (by omega)

theorem all_bounds (hash : Hash) (s : MachineState) :
    (run hash 35 0 s).steps ≤ 453215 ∧ (run hash 35 0 s).cycles ≤ 620655 ∧
      (run hash 35 0 s).blocks ≤ 560 := bounds hash 35 0 s

end ShrincsGolfCandidate.ShrincsSignWotsLoop
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLoop.execute_all
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLoop.all_bounds
