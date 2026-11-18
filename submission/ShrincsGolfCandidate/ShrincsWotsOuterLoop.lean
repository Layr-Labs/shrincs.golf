import ShrincsGolfCandidate.ShrincsWotsOuterInvariant

/-! Composition of all compiled WOTS chain-recovery iterations. -/
namespace ShrincsGolfCandidate.ShrincsWotsOuterLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsIteration ShrincsWotsLoadedChain ShrincsWotsOuterInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

structure Trace where
  state : MachineState
  steps : Nat
  cycles : Nat
  blocks : Nat

def run (hash : Hash) : (n i : Nat) → (s : MachineState) → Invariant i s → Trace
  | 0, _, s, _ => ⟨s, 0, 0, 0⟩
  | n+1, i, s, hs =>
    if hi : i < 35 then
      let j : Fin 35 := ⟨i, hi⟩
      let hd := hs.digits j
      let rest := run hash n (i+1) (next hash s j hd) (next_invariant hash s j hs)
      ⟨rest.state, (trace hash s j hd).steps+42+rest.steps,
        (trace hash s j hd).cycles+42+rest.cycles, 15-(digit s j hd).val+rest.blocks⟩
    else ⟨s, 0, 0, 0⟩

theorem iteration_bounds (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (trace hash s i hd).steps+42 ≤ 12147 ∧ (trace hash s i hd).cycles+42 ≤ 16632 := by
  have h := ShrincsWotsChainExecution.body_bounds hash (loaded s i) (digit s i hd)
  change (trace hash s i hd).steps ≤ 12105 ∧ (trace hash s i hd).cycles ≤ 16590 at h
  constructor <;> omega

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s)
    (h : i+n ≤ 35) :
    (run hash n i s hs).steps ≤ 12147*n ∧
    (run hash n i s hs).cycles ≤ 16632*n ∧ (run hash n i s hs).blocks ≤ 15*n := by
  induction n generalizing i s with
  | zero => simp [run]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i, hi⟩
    have hr := ih (i+1) (next hash s j (hs.digits j)) (next_invariant hash s j hs) (by omega)
    have ht := iteration_bounds hash s j (hs.digits j)
    simp only [run, dif_pos hi]
    dsimp only [j] at hr ht
    exact ⟨by omega, by omega, by omega⟩

private theorem execute_one (hash : Hash) (s : MachineState) (i : Fin 35)
    (hs : Invariant i.val s) (hp : s.pc = 5588) (fuel : Nat) (hf : 12147 ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-((trace hash s i (hs.digits i)).steps+42)) (next hash s i (hs.digits i)))).charge
        ((trace hash s i (hs.digits i)).cycles+42) (15-(digit s i (hs.digits i)).val) := by
  have he := execute_iteration hash s i hs.signatureBound hs.signatureAlign (hs.digits i)
    hs.lastHash hs.chainLimit hs.endpoints hs.count (fuel-12147)
  rw [entry_eq s i hs hp, Nat.sub_add_cancel hf] at he
  have ht := (iteration_bounds hash s i (hs.digits i)).1
  rw [show fuel-12147+12105-(trace hash s i (hs.digits i)).steps =
    fuel-((trace hash s i (hs.digits i)).steps+42) by omega] at he
  exact he

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s)
    (h : i+n ≤ 35) (hp : s.pc = 5588) (fuel : Nat) (hf : 12147*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(run hash n i s hs).steps) (run hash n i s hs).state)).charge
        (run hash n i s hs).cycles (run hash n i s hs).blocks := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.sub_zero, charge_zero]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i, hi⟩
    have ht := iteration_bounds hash s j (hs.digits j)
    rw [execute_one hash s j hs hp fuel (by omega)]
    simp only [run, dif_pos hi]
    by_cases hn : n = 0
    · subst n
      dsimp only [run]
      rfl
    · have hp' : (next hash s j (hs.digits j)).pc = 5588 := by
        rw [ShrincsWotsIteration.next_pc]
        unfold ShrincsWotsEndpoint.nextPc
        rw [if_neg]
        have hj : j.val = i := rfl
        omega
      have hr := ih (i+1) (next hash s j (hs.digits j)) (next_invariant hash s j hs)
        (by omega) hp' (fuel-((trace hash s j (hs.digits j)).steps+42)) (by omega)
      rw [hr, charge_charge, Nat.sub_sub]

theorem loop_exit (hash : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s)
    (h : i+n = 35) (hn : n ≠ 0) : (run hash n i s hs).state.pc = 5236 := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    have hi : i < 35 := by omega
    simp only [run, dif_pos hi]
    cases n with
    | zero =>
      change (next hash s ⟨i, hi⟩ (hs.digits ⟨i, hi⟩)).pc = 5236
      rw [ShrincsWotsIteration.next_pc]
      have hi34 : i = 34 := by omega
      simp [ShrincsWotsEndpoint.nextPc, hi34]
    | succ n => exact ih (i+1) _ (next_invariant hash s ⟨i, hi⟩ hs) (by omega) (by omega)

theorem full_bounds (hash : Hash) (s : MachineState) (hs : Invariant 0 s) :
    (run hash 35 0 s hs).steps ≤ 425145 ∧
    (run hash 35 0 s hs).cycles ≤ 582120 ∧ (run hash 35 0 s hs).blocks ≤ 525 :=
  bounds hash 35 0 s hs (by decide)

theorem execute_all (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (hp : s.pc = 5588) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+425145) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+425145-(run hash 35 0 s hs).steps) (run hash 35 0 s hs).state)).charge
        (run hash 35 0 s hs).cycles (run hash 35 0 s hs).blocks :=
  execute_loop hash 35 0 s hs (by decide) hp (fuel+425145) (by omega)

end ShrincsGolfCandidate.ShrincsWotsOuterLoop
#print axioms ShrincsGolfCandidate.ShrincsWotsOuterLoop.execute_loop

#print axioms ShrincsGolfCandidate.ShrincsWotsOuterLoop.execute_all
