import ShrincsGolfCandidate.ShrincsSignAuthCaller

/-! The complete thirteen-level authentication routine under any hash function. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthRoutine
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthCost ShrincsSignAuthInvariant ShrincsSignAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6888) (hsp : s.getReg .x2 = 16776128) (hlevels : s.getReg .x13 = 13)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+208 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+14287) s) =
      let t := evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.signImage (fuel+14261-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+26) 13 := by
  let start := ShrincsSignAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 13 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+14287) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+14261-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+26) 13
  have hs := setup_invariant base s hptr
  have hi : Invariant base 13 t.state := walk_invariant hash 13 base 0 start (by decide) hs
  have hb : t.steps ≤ 14261 := (thirteen_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+14261-t.steps)
  have hf : fuel+14268-t.steps = (fuel+14261-t.steps)+7 := by omega
  rw [show fuel+14287 = (fuel+14268)+19 by omega,
    ShrincsSignAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_thirteen_trace (fuel+14268) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.signImage (fuel+14268-t.steps) t.state)).charge t.cycles 13).charge 19 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 19 + (t.cycles + 7) = t.cycles + 26 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))
    t.steps+26 ≤ 14287 ∧ t.cycles+26 ≤ 18174 := by
  have h := thirteen_bounds hash (ShrincsSignAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsSignAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.execute_routine

#print axioms ShrincsGolfCandidate.ShrincsSignAuthRoutine.routine_bounds
