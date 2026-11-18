import ShrincsGolfCandidate.ShrincsForsLoopExecution

/-! The completed FORS loop calls the hash of its ten stored roots. -/
namespace ShrincsGolfCandidate.ShrincsForsRootsCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLoopExecution ShrincsForsLoopInvariant ShrincsForsTreeAdvance
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem run_pc (hash : Hash) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n ≤ 10) (hs : Invariant i s) :
    (run hash n i s).state.pc = if i+n = 10 then 5152 else 4920 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 10 := by omega
    rw [run_succ hash n i s hi]
    by_cases hz : n = 0
    · subst n
      change (next hash s ⟨i, hi⟩).pc = _
      rw [next_pc hash s ⟨i, hi⟩ hs.limit]
      by_cases he : i = 9
      · subst i
        rfl
      · rw [if_neg he, if_neg (by omega)]
    · have hr := ih (i+1) (next hash s ⟨i, hi⟩) (by omega) (by omega)
        (next_invariant hash s ⟨i, hi⟩ hs)
      change (run hash n (i+1) (next hash s ⟨i, hi⟩)).state.pc = _
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem ten_pc (hash : Hash) (s : MachineState) (hs : Invariant 0 s) :
    (run hash 10 0 s).state.pc = 5152 := by
  simpa using run_pc hash 10 0 s (by decide) (by decide) hs

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776288) }

shrincs_block callRoots := pathRun {} ShrincsMachine.verifyImage 6908 20 5152 entry

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 5152) 11 11 (callRoots.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 6908 s _ _ _ _ callRoots
    (by simp [callRoots.res, Oblig.holds])).1

theorem arguments (s : MachineState) :
    (callRoots.res.toState s).pc = 6908 ∧
    (callRoots.res.toState s).getReg .x1 = 5196 ∧
    (callRoots.res.toState s).getReg .x10 = 16777064 ∧
    (callRoots.res.toState s).getReg .x11 = 16776424 ∧
    (callRoots.res.toState s).getReg .x12 = 160 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem entry_eq (s : MachineState) (hp : s.pc = 5152)
    (hsp : s.getReg .x2 = 16776288) : entry.toState s 5152 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_call (s : MachineState) (hp : s.pc = 5152)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+11) s =
      (fun r : Execution => r.charge 11 0) <$>
        execute ShrincsMachine.verifyImage fuel (callRoots.res.toState s) := by
  have he := (call_steps s).execute fuel
  rw [entry_eq s hp hsp] at he
  exact he

theorem execute_to_roots (hash : Hash) (s : MachineState)
    (hs : Invariant 0 s) (hp : s.pc = 4920) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+151401) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+151390-(run hash 10 0 s).steps)
        (callRoots.res.toState (run hash 10 0 s).state))).charge
        ((run hash 10 0 s).cycles+11) 140 := by
  rw [show fuel+151401 = (fuel+11)+151390 by omega, execute_ten hash s hs hp]
  have hb := (ten_bounds hash s).1
  have hsp := (invariant hash 10 0 s (by decide) hs).stack
  rw [show fuel+11+151390-(run hash 10 0 s).steps =
    (fuel+151390-(run hash 10 0 s).steps)+11 by omega,
    execute_call _ (ten_pc hash s hs) hsp, evalWithAnswerFn_map, charge_charge]

end ShrincsGolfCandidate.ShrincsForsRootsCall
#print axioms ShrincsGolfCandidate.ShrincsForsRootsCall.ten_pc
#print axioms ShrincsGolfCandidate.ShrincsForsRootsCall.execute_call

#print axioms ShrincsGolfCandidate.ShrincsForsRootsCall.execute_to_roots
