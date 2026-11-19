import ShrincsGolfCandidate.ShrincsSignAuthCaller

/-! The complete thirteen-level authentication routine under any hash function. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthRoutine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthCost ShrincsSignAuthInvariant ShrincsSignAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 9296) (hsp : s.getReg .x2 = 16776128) (hlevels : s.getReg .x13 = 13)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+208 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+14303) s) =
      let t := evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.signImage (fuel+14261-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+42) 13 := by
  let start := ShrincsSignAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 13 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+14303) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+14261-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+42) 13
  have hs := setup_invariant base s hptr
  have hi : Invariant base 13 t.state := walk_invariant hash 13 base 0 start (by decide) hs
  have hb : t.steps ≤ 14261 := (thirteen_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+14261-t.steps)
  have hf : fuel+14276-t.steps = (fuel+14261-t.steps)+15 := by omega
  rw [show fuel+14303 = (fuel+14276)+27 by omega,
    ShrincsSignAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_thirteen_trace (fuel+14276) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.signImage (fuel+14276-t.steps) t.state)).charge t.cycles 13).charge 27 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 27 + (t.cycles + 15) = t.cycles + 42 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))
    t.steps+42 ≤ 14303 ∧ t.cycles+42 ≤ 18190 := by
  have h := thirteen_bounds hash (ShrincsSignAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsSignAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.execute_routine

#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.routine_bounds
