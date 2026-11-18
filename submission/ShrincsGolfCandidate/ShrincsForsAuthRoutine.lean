import ShrincsGolfCandidate.ShrincsForsAuthCaller

/-! The complete thirteen-level authentication routine under any hash function. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthRoutine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsAuthCost ShrincsForsAuthInvariant ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6000) (hsp : s.getReg .x2 = 16776288) (hlevels : s.getReg .x13 = 13)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+208 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+14290) s) =
      let t := evalWithAnswerFn hash (walk 13 (ShrincsForsAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.verifyImage (fuel+14248-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+42) 13 := by
  let start := ShrincsForsAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 13 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+14290) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
      (fuel+14248-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+42) 13
  have hs := setup_invariant base s hptr
  have hi : Invariant base 13 t.state := walk_invariant hash 13 base 0 start (by decide) hs
  have hb : t.steps ≤ 14248 := (thirteen_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+14248-t.steps)
  have hf : fuel+14263-t.steps = (fuel+14248-t.steps)+15 := by omega
  rw [show fuel+14290 = (fuel+14263)+27 by omega,
    ShrincsForsAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_thirteen_trace (fuel+14263) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.verifyImage (fuel+14263-t.steps) t.state)).charge t.cycles 13).charge 27 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 27 + (t.cycles + 15) = t.cycles + 42 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 13 (ShrincsForsAuthSetup.setup.res.toState s))
    t.steps+42 ≤ 14290 ∧ t.cycles+42 ≤ 18177 := by
  have h := thirteen_bounds hash (ShrincsForsAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsForsAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoutine.execute_routine

#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoutine.routine_bounds
