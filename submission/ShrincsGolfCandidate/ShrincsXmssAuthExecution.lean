import ShrincsGolfCandidate.ShrincsXmssAuthCaller
import ShrincsGolfCandidate.ShrincsXmssAuthCall

/-! Authentication-path execution from the WOTS compression return. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthCost (walk Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def called (s : MachineState) : MachineState := ShrincsXmssAuthCall.callAuth.res.toState s
def trace (hash : Hash) (s : MachineState) : Trace :=
  evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState (called s)))
def returned (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsForsAuthExit.epilogue.res.toState (trace hash s).state

theorem auth_pointer (s : MachineState) (base : Nat)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base) :
    (called s).getReg .x12 = BitVec.ofNat 64 (base+560) := by
  change s.getReg .x27+560 = _
  rw [hp]
  change BitVec.ofNat 64 base + BitVec.ofNat 64 560 = _
  rw [← BitVec.ofNat_add]

theorem execute_auth (hash : Hash) (s : MachineState) (base fuel : Nat)
    (hpc : s.pc = 5280) (hsp : s.getReg .x2 = 16776288)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base)
    (hb : base+704 ≤ 6000) (ha : base % 8 = 0) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+9915) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+9864-(trace hash s).steps) (returned hash s))).charge
        ((trace hash s).cycles+51) 9 := by
  have hc := (ShrincsXmssAuthCall.call_steps s).execute (fuel+9906)
  rw [ShrincsXmssAuthCall.entry_eq s hpc hsp] at hc
  rw [show fuel+9915 = (fuel+9906)+9 by omega, hc, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+9906) (called s))).charge 9 0 = _
  rw [ShrincsXmssAuthRoutine.execute_routine hash fuel (base+560) (called s)
    (by rfl) (by rfl) (by rfl) (auth_pointer s base hp) (by omega) (by omega)]
  simp only [charge_charge, Nat.zero_add]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+9864-(trace hash s).steps) (returned hash s))).charge
      (9+((trace hash s).cycles+42)) 9 = _
  rw [show 9+((trace hash s).cycles+42) = (trace hash s).cycles+51 by omega]

theorem returned_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hp : s.getReg .x27 = BitVec.ofNat 64 base) : (returned hash s).pc = 5316 :=
  ShrincsXmssAuthCaller.caller_pc hash (called s) (base+560) (auth_pointer s base hp) rfl

theorem bounds (hash : Hash) (s : MachineState) :
    (trace hash s).steps+51 ≤ 9915 ∧ (trace hash s).cycles+51 ≤ 12606 := by
  have h := ShrincsXmssAuthRoutine.nine_bounds hash (ShrincsXmssAuthSetup.setup.res.toState (called s))
  change (trace hash s).steps ≤ 9864 ∧ (trace hash s).cycles ≤ 12555 at h
  constructor <;> omega

end ShrincsGolfCandidate.ShrincsXmssAuthExecution
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthExecution.execute_auth
