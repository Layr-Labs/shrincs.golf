import ShrincsGolfCandidate.ShrincsXmssAuthLoop

/-! Complete nine-level XMSS authentication-path execution. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthRoutine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsAuthCost (walk walk_bounds run_eq_walk)
open ShrincsForsAuthIteration ShrincsForsAuthSelect
open ShrincsXmssAuthInvariant ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem nine_bounds (hash : Hash) (s : MachineState) :
    (evalWithAnswerFn hash (walk 9 s)).steps ≤ 9864 ∧
    (evalWithAnswerFn hash (walk 9 s)).cycles ≤ 12555 := walk_bounds hash 9 s

theorem walk_invariant (hash : Hash) (n base level : Nat) (s : MachineState)
    (hlen : level+n ≤ 9) (h : Invariant base level s) :
    Invariant base (level+n) (evalWithAnswerFn hash (walk n s)).state := by
  induction n generalizing level s with
  | zero => simpa only [walk, evalWithAnswerFn_pure, Nat.add_zero] using h
  | succ n ih =>
    simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
      (ShrincsForsAuthHashFrame.pairQuery (selected s)))
    have hs := next_invariant base level s answer (by omega) h
    have ht := ih (level+1) (afterIteration s answer) (by omega) hs
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem execute_nine_trace (fuel base : Nat) (s : MachineState)
    (hfuel : 9864 ≤ fuel) (hsize : base+144 ≤ 6000) (halign : base % 8 = 0)
    (hinv : Invariant base 0 s) :
    execute ShrincsMachine.verifyImage fuel s = (do
      let t ← walk 9 s
      (fun r : Execution => r.charge t.cycles 9) <$>
        execute ShrincsMachine.verifyImage (fuel-t.steps) t.state) := by
  rw [ShrincsXmssAuthLoop.execute_nine fuel base s hfuel hsize halign hinv, run_eq_walk]

theorem execute_routine (hash : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6000) (hsp : s.getReg .x2 = 16776288) (hlevels : s.getReg .x13 = 9)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base)
    (hsize : base+144 ≤ 6000) (halign : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+9906) s) =
      let t := evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))
      (evalWithAnswerFn hash
        (execute ShrincsMachine.verifyImage (fuel+9864-t.steps) (epilogue.res.toState t.state))).charge
          (t.cycles+42) 9 := by
  let start := ShrincsXmssAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn hash (walk 9 start)
  change evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+9906) s) =
    (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
      (fuel+9864-t.steps) (epilogue.res.toState t.state))).charge (t.cycles+42) 9
  have hs := setup_invariant base s hptr
  have hi : Invariant base 9 t.state := walk_invariant hash 9 base 0 start (by decide) hs
  have hb : t.steps ≤ 9864 := (nine_bounds hash start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+9864-t.steps)
  have hf : fuel+9879-t.steps = (fuel+9864-t.steps)+15 := by omega
  rw [show fuel+9906 = (fuel+9879)+27 by omega,
    ShrincsXmssAuthSetup.execute_setup s hpc hsp hlevels, evalWithAnswerFn_map,
    execute_nine_trace (fuel+9879) base start (by omega) hsize halign hs]
  simp (config := { zeta := false, zetaDelta := false }) only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash
    (execute ShrincsMachine.verifyImage (fuel+9879-t.steps) t.state)).charge t.cycles 9).charge 27 0 = _
  rw [hf, he, evalWithAnswerFn_map]
  simp only [charge_charge, Nat.zero_add, Nat.add_zero]
  rw [show 27 + (t.cycles + 15) = t.cycles + 42 by omega]

theorem routine_bounds (hash : Hash) (s : MachineState) :
    let t := evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))
    t.steps+42 ≤ 9906 ∧ t.cycles+42 ≤ 12597 := by
  have h := nine_bounds hash (ShrincsXmssAuthSetup.setup.res.toState s)
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsXmssAuthRoutine
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthRoutine.execute_routine
