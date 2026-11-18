import ShrincsGolfCandidate.ShrincsSignPairHelper
import ShrincsGolfCandidate.ShrincsSignXmssEpilogue

/-! Internal-node hashing and function return after both child calls complete. -/
namespace ShrincsGolfCandidate.ShrincsSignPairExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPairHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem call_entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 8640)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (ShrincsSignPairCall.entry depth).toState s 8640 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem helper_entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 7832)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth))
    (hr : s.getReg .x1 = 9248)
    (ha : s.getReg .x10 = BitVec.ofNat 64 (stack depth+608))
    (hi : s.getReg .x11 = BitVec.ofNat 64 (stack depth+32))
    (hn : s.getReg .x12 = 32) (hd : s.getReg .x13 = 0) :
    (ShrincsSignPairHelper.entry depth).toState s 7832 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | exact ha.symm | exact hi.symm | exact hn.symm | exact hd.symm | rfl
  · exact hp.symm

theorem helper_entry (s : MachineState) (depth : Fin 10) :
    (ShrincsSignPairHelper.entry depth).toState ((ShrincsSignPairCall.result depth).toState s) 7832 =
      (ShrincsSignPairCall.result depth).toState s := by
  rcases ShrincsSignPairCall.helper_arguments s depth with ⟨hp,hsp,hr,ha,hi,hn,hd⟩
  exact helper_entry_eq _ depth hp hsp hr ha hi hn hd

def called (depth : Fin 10) (s : MachineState) : MachineState :=
  (ShrincsSignPairCall.result depth).toState s
def answer (hash : Hash) (depth : Fin 10) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsSignPairHelper.frame depth).toState (called depth s))))
def hashed (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignPairHelper.returned depth (called depth s) (answer hash depth s)

theorem execute_hash (hash : Hash) (depth : Fin 10) (s : MachineState) (hp : s.pc = 8640)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1024) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (hashed hash depth s))).charge 1323 1 := by
  have hc := (ShrincsSignPairCall.call_steps s depth).execute (fuel+951)
  rw [call_entry_eq s depth hp hsp] at hc
  have hh := ShrincsSignPairHelper.execute_helper depth (called depth s) fuel
  unfold called at hh
  rw [helper_entry] at hh
  rw [show fuel+1024 = (fuel+951)+73 by omega, hc, evalWithAnswerFn_map, hh]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rfl

theorem hashed_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (hashed hash depth s).pc = 9248 := by fin_cases depth <;> rfl

theorem hashed_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (hashed hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) := by fin_cases depth <;> rfl

def result (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignXmssEpilogue.epilogue.res.toState (hashed hash depth s)

theorem execute_pair (hash : Hash) (depth : Fin 10) (s : MachineState) (hp : s.pc = 8640)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1036) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge 1335 1 := by
  rw [show fuel+1036 = (fuel+12)+1024 by omega, execute_hash hash depth s hp hsp (fuel+12),
    (ShrincsSignXmssEpilogue.steps (hashed hash depth s) depth (hashed_pc hash depth s) (hashed_stack hash depth s)).execute fuel,
    evalWithAnswerFn_map, charge_charge]
  rfl

end ShrincsGolfCandidate.ShrincsSignPairExecution
#print axioms ShrincsGolfCandidate.ShrincsSignPairExecution.execute_pair
