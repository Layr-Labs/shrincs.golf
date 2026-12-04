import ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix
import ShrincsGolfCandidate.ShrincsSignForsRecovery
import ShrincsGolfCandidate.ShrincsSignXmssRecovery

/-! Raw fixed-answer call counts for both compiled authentication path lengths. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSignAuthCost (walk)
open ShrincsSignAuthExit (epilogue execute_exit)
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
open ShrincsSignAuthInvariant
open ShrincsSignAuthCost (walk_invariant execute_thirteen_trace thirteen_bounds)
theorem fors (h : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6868) (hsp : s.getReg .x2 = 16776128) (hlevels : s.getReg .x13 = 13)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hsize : base+208 ≤ 6000) (halign : base % 8 = 0) :
    let t := evalWithAnswerFn h (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))
    calls h (execute ShrincsMachine.signImage (fuel+14287) s) = 13+calls h (execute ShrincsMachine.signImage (fuel+14261-t.steps) (epilogue.res.toState t.state)) := by
  let start := ShrincsSignAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn h (walk 13 start)
  change calls h (execute ShrincsMachine.signImage (fuel+14287) s) = 13+calls h (execute ShrincsMachine.signImage (fuel+14261-t.steps) (epilogue.res.toState t.state))
  have hs := setup_invariant base s hptr
  have hi : Invariant base 13 t.state := walk_invariant h 13 base 0 start (by decide) hs
  have hb : t.steps ≤ 14261 := (thirteen_bounds h start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+14261-t.steps)
  rw [show fuel+14287=(fuel+14268)+19 by omega,ShrincsSignAuthSetup.execute_setup s hpc hsp hlevels,calls_map,
    execute_thirteen_trace (fuel+14268) base start (by omega) hsize halign hs,calls_bind,walk_calls,calls_map]
  change 13+calls h (execute ShrincsMachine.signImage (fuel+14268-t.steps) t.state) = _
  rw [show fuel+14268-t.steps = fuel+14261-t.steps+7 by omega,he,calls_map]
end

section
open ShrincsSignXmssAuthInvariant
open ShrincsSignXmssAuthRoutine (walk_invariant nine_bounds execute_nine_trace)
theorem xmss (h : Hash) (fuel base : Nat) (s : MachineState)
    (hpc : s.pc = 6868) (hsp : s.getReg .x2 = 16776128) (hlevels : s.getReg .x13 = 9)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hsize : base+144 ≤ 6000) (halign : base % 8 = 0) :
    let t := evalWithAnswerFn h (walk 9 (ShrincsSignXmssAuthSetup.setup.res.toState s))
    calls h (execute ShrincsMachine.signImage (fuel+9899) s) = 9+calls h (execute ShrincsMachine.signImage (fuel+9873-t.steps) (epilogue.res.toState t.state)) := by
  let start := ShrincsSignXmssAuthSetup.setup.res.toState s
  let t := evalWithAnswerFn h (walk 9 start)
  change calls h (execute ShrincsMachine.signImage (fuel+9899) s) = 9+calls h (execute ShrincsMachine.signImage (fuel+9873-t.steps) (epilogue.res.toState t.state))
  have hs := setup_invariant base s hptr
  have hi : Invariant base 9 t.state := walk_invariant h 9 base 0 start (by decide) hs
  have hb : t.steps ≤ 9873 := (nine_bounds h start).1
  have he := execute_exit t.state (finished base t.state hi).1 hi.stack (fuel+9873-t.steps)
  rw [show fuel+9899=(fuel+9880)+19 by omega,ShrincsSignXmssAuthSetup.execute_setup s hpc hsp hlevels,calls_map,
    execute_nine_trace (fuel+9880) base start (by omega) hsize halign hs,calls_bind,walk_calls,calls_map]
  change 9+calls h (execute ShrincsMachine.signImage (fuel+9880-t.steps) t.state) = _
  rw [show fuel+9880-t.steps = fuel+9873-t.steps+7 by omega,he,calls_map]
end

end ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts.fors
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts.xmss
