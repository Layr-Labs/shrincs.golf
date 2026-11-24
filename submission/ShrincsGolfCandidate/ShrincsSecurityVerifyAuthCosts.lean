import ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix
import ShrincsGolfCandidate.ShrincsForsTreeExecution
import ShrincsGolfCandidate.ShrincsXmssAuthExecution

/-! Raw fixed-answer call counts for both compiled authentication path lengths. -/
namespace ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsForsAuthCost (walk)
open ShrincsForsAuthExit (epilogue execute_exit)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local irreducible] execute

theorem query_bind {α : Type} (h : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) = 1+calls h (k (h q)) := rfl

theorem walk_calls (h : Hash) (n : Nat) (s : MachineState) : calls h (walk n s) = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [walk,query_bind,calls_bind,ih]
    change 1+(n+0)=n+1
    omega

section
open ShrincsForsAuthInvariant
open ShrincsForsAuthCost (walk_invariant execute_thirteen_trace thirteen_bounds)
theorem fors (h : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6000) (hsp : s.getReg .x2 = 16776288) (hlevels : s.getReg .x13 = 13)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hsize : base+208 ≤ 6000) (halign : base % 8 = 0) :
    let t := evalWithAnswerFn h (walk 13 (ShrincsForsAuthSetup.setup.res.toState s))
    calls h (execute ShrincsMachine.verifyImage (fuel+14290) s) = 13+calls h (execute ShrincsMachine.verifyImage (fuel+14248-t.steps) (epilogue.res.toState t.state)) := by
  let start := ShrincsForsAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn h (walk 13 start)
  change calls h (execute ShrincsMachine.verifyImage (fuel+14290) s) = 13+calls h (execute ShrincsMachine.verifyImage (fuel+14248-t.steps) (epilogue.res.toState t.state))
  have hs := setup_invariant base s hptr
  have hi : Invariant base 13 t.state := walk_invariant h 13 base 0 start (by decide) hs
  have hb : t.steps ≤ 14248 := (thirteen_bounds h start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+14248-t.steps)
  rw [show fuel+14290=(fuel+14263)+27 by omega,ShrincsForsAuthSetup.execute_setup s hpc hsp hlevels,calls_map,
    execute_thirteen_trace (fuel+14263) base start (by omega) hsize halign hs,calls_bind,walk_calls,calls_map]
  change 13+calls h (execute ShrincsMachine.verifyImage (fuel+14263-t.steps) t.state) = _
  rw [show fuel+14263-t.steps = fuel+14248-t.steps+15 by omega,he,calls_map]
end

section
open ShrincsXmssAuthInvariant
open ShrincsXmssAuthRoutine (walk_invariant nine_bounds execute_nine_trace)
theorem xmss (h : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6000) (hsp : s.getReg .x2 = 16776288) (hlevels : s.getReg .x13 = 9)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hsize : base+144 ≤ 6000) (halign : base % 8 = 0) :
    let t := evalWithAnswerFn h (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))
    calls h (execute ShrincsMachine.verifyImage (fuel+9906) s) = 9+calls h (execute ShrincsMachine.verifyImage (fuel+9864-t.steps) (epilogue.res.toState t.state)) := by
  let start := ShrincsXmssAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn h (walk 9 start)
  change calls h (execute ShrincsMachine.verifyImage (fuel+9906) s) = 9+calls h (execute ShrincsMachine.verifyImage (fuel+9864-t.steps) (epilogue.res.toState t.state))
  have hs := setup_invariant base s hptr
  have hi : Invariant base 9 t.state := walk_invariant h 9 base 0 start (by decide) hs
  have hb : t.steps ≤ 9864 := (nine_bounds h start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+9864-t.steps)
  rw [show fuel+9906=(fuel+9879)+27 by omega,ShrincsXmssAuthSetup.execute_setup s hpc hsp hlevels,calls_map,
    execute_nine_trace (fuel+9879) base start (by omega) hsize halign hs,calls_bind,walk_calls,calls_map]
  change 9+calls h (execute ShrincsMachine.verifyImage (fuel+9879-t.steps) t.state) = _
  rw [show fuel+9879-t.steps = fuel+9864-t.steps+15 by omega,he,calls_map]
end

end ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts.fors
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts.xmss
