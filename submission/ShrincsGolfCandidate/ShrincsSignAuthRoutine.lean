import ShrincsGolfCandidate.ShrincsSignAuthCaller

/-! The complete thirteen-level authentication routine under any hash function. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthRoutine
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthCost ShrincsSignAuthInvariant ShrincsSignAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 7096) (hsp : s.getReg .x2 = 16776128) (hlevels : s.getReg .x13 = 16)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+256 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+17594) s) =
      let t := evalWithAnswerFn hash (walk 16 (ShrincsSignAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.signImage (fuel+17552-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+42) 16 := by
  let start := ShrincsSignAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 16 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+17594) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+17552-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+42) 16
  have hs := setup_invariant base s hptr
  have hi : Invariant base 16 t.state := walk_invariant hash 16 base 0 start (by decide) hs
  have hb : t.steps ≤ 17552 := (thirteen_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+17552-t.steps)
  have hf : fuel+17567-t.steps = (fuel+17552-t.steps)+15 := by omega
  rw [show fuel+17594 = (fuel+17567)+27 by omega,
    ShrincsSignAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_thirteen_trace (fuel+17567) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.signImage (fuel+17567-t.steps) t.state)).charge t.cycles 16).charge 27 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 27 + (t.cycles + 15) = t.cycles + 42 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 16 (ShrincsSignAuthSetup.setup.res.toState s))
    t.steps+42 ≤ 17594 ∧ t.cycles+42 ≤ 22378 := by
  have h := thirteen_bounds hash (ShrincsSignAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsSignAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.execute_routine

#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.routine_bounds
