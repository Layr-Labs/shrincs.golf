import ShrincsGolfCandidate.ShrincsKeygenPairCall

/-! Internal-node hashing and function return after both child calls complete. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem call_entry_eq (s : MachineState) (height : Fin 9) (hp : s.pc = 4224)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack height)) :
    (ShrincsKeygenPairCall.entry height).toState s 4224 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def called (height : Fin 9) (s : MachineState) : MachineState :=
  (ShrincsKeygenPairCall.result height).toState s
def answer (hash : Hash) (height : Fin 9) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsKeygenPairHelper.frame height).toState (called height s))))
def hashed (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  ShrincsKeygenPairHelper.returned height (called height s) (answer hash height s)

theorem execute_hash (hash : Hash) (height : Fin 9) (s : MachineState) (hp : s.pc = 4224)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack height)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+255) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (hashed hash height s))).charge 554 1 := by
  have hc := (ShrincsKeygenPairCall.call_steps s height).execute (fuel+238)
  rw [call_entry_eq s height hp hsp] at hc
  have hh := ShrincsKeygenPairHelper.execute_helper height (called height s) fuel
  unfold called at hh
  rw [ShrincsKeygenPairCall.helper_entry] at hh
  rw [show fuel+255 = (fuel+238)+17 by omega, hc, evalWithAnswerFn_map, hh]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rfl

theorem hashed_pc (hash : Hash) (height : Fin 9) (s : MachineState) :
    (hashed hash height s).pc = 4496 := by fin_cases height <;> rfl

theorem hashed_stack (hash : Hash) (height : Fin 9) (s : MachineState) :
    (hashed hash height s).getReg .x2 = BitVec.ofNat 64 (stack height) := by fin_cases height <;> rfl

private theorem epilogue_code : CodeAt ShrincsMachine.keygenImage 4496 ShrincsKeygenLeafExecution.epilogueCode := by
  unfold CodeAt ShrincsKeygenLeafExecution.epilogueCode
  decide

theorem epilogue_steps (s : MachineState) (height : Fin 9) (hp : s.pc = 4496)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack height)) :
    Steps ShrincsMachine.keygenImage s 11 11 (ShrincsKeygenLeafExecution.epilogue.res.toState s) := by
  apply symRun_sound ShrincsKeygenLeafExecution.epilogue epilogue_code s hp
  fin_cases height <;>
    simp [Result.obligs, Oblig.all_iff, ShrincsKeygenLeafExecution.epilogue.res, Oblig.holds,
      Addr.eval, E.eval, hsp, stack, accessValid, rangeValid, MEMORY_BYTES]

def result (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  ShrincsKeygenLeafExecution.epilogue.res.toState (hashed hash height s)

theorem execute_pair (hash : Hash) (height : Fin 9) (s : MachineState) (hp : s.pc = 4224)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack height)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+266) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (result hash height s))).charge 565 1 := by
  rw [show fuel+266 = (fuel+11)+255 by omega, execute_hash hash height s hp hsp (fuel+11),
    (epilogue_steps (hashed hash height s) height (hashed_pc hash height s) (hashed_stack hash height s)).execute fuel,
    evalWithAnswerFn_map, charge_charge]
  rfl

end ShrincsGolfCandidate.ShrincsKeygenPairExecution
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairExecution.execute_pair
