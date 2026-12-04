import ShrincsGolfCandidate.ShrincsForsAuthCaller

/-! The complete thirteen-level authentication routine under any hash function. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthRoutine
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsAuthCost ShrincsForsAuthInvariant ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 5072) (hsp : s.getReg .x2 = 16776288) (hlevels : s.getReg .x13 = 16)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+256 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+17562) s) =
      let t := evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.verifyImage (fuel+17536-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+26) 16 := by
  let start := ShrincsForsAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 16 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+17562) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
      (fuel+17536-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+26) 16
  have hs := setup_invariant base s hptr
  have hi : Invariant base 16 t.state := walk_invariant hash 16 base 0 start (by decide) hs
  have hb : t.steps ≤ 17536 := (thirteen_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+17536-t.steps)
  have hf : fuel+17543-t.steps = (fuel+17536-t.steps)+7 := by omega
  rw [show fuel+17562 = (fuel+17543)+19 by omega,
    ShrincsForsAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_thirteen_trace (fuel+17543) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.verifyImage (fuel+17543-t.steps) t.state)).charge t.cycles 16).charge 19 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 19 + (t.cycles + 7) = t.cycles + 26 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState s))
    t.steps+26 ≤ 17562 ∧ t.cycles+26 ≤ 22346 := by
  have h := thirteen_bounds hash (ShrincsForsAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoutine.execute_routine

#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoutine.routine_bounds
