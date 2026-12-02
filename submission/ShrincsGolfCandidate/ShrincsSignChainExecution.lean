import ShrincsGolfCandidate.ShrincsSignSecretPreserved

/-! Generate one secret and execute its complete fifteen-hash signing leaf chain. -/
namespace ShrincsGolfCandidate.ShrincsSignChainExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def setupCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1130 |>.take 3
shrincs_block setup := symRun {} setupCode 8616 3
private theorem setup_code : CodeAt ShrincsMachine.signImage 8616 setupCode := by
  unfold CodeAt setupCode
  decide

theorem setup_steps (s : MachineState) (depth : Fin 10) (hp : s.pc = 8616)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    Steps ShrincsMachine.signImage s 3 3 (setup.res.toState s) := by
  apply symRun_sound setup setup_code s hp
  fin_cases depth <;>
    simp [Result.obligs, Oblig.all_iff, setup.res, Oblig.holds, Addr.eval,
      E.eval, hsp, stack, accessValid, rangeValid, MEMORY_BYTES]

def secretAnswer (hash : Hash) (depth : Fin 10) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsSignSecretHelper.frame depth).toState ((ShrincsSignSecretCall.callHash depth).toState s))))
def secretResult (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignSecretCall.returned depth s (secretAnswer hash depth s)
def chainStart (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  setup.res.toState (secretResult hash depth s)
def result (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignChainLoop.run hash depth 15 0 (chainStart hash depth s)

theorem secret_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (secretResult hash depth s).pc = 8616 := by
  fin_cases depth <;> rfl

theorem secret_stack (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (secretResult hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) := by
  fin_cases depth <;> rfl

theorem secret_limit (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (secretResult hash depth s).getReg .x21 = s.getReg .x21 := by
  fin_cases depth <;> rfl

theorem initialized (hash : Hash) (depth : Fin 10) (s : MachineState) (hl : s.getReg .x21 = 15) :
    ShrincsSignChainLoop.Invariant depth 0 (chainStart hash depth s) :=
  have h2 (t : MachineState) : (setup.res.toState t).getReg .x2 = t.getReg .x2 := rfl
  have h24 (t : MachineState) : (setup.res.toState t).getReg .x24 = BitVec.ofNat 64 0 := rfl
  have h21 (t : MachineState) : (setup.res.toState t).getReg .x21 = t.getReg .x21 := rfl
  ⟨(h2 _).trans (secret_stack hash depth s), h24 _,
    (h21 _).trans ((secret_limit hash depth s).trans hl)⟩

theorem execute_chain (hash : Hash) (depth : Fin 10) (s : MachineState) (hp : s.pc = 8568)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (hl : s.getReg .x21 = 15) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12911) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge 17695 16 := by
  rw [show fuel+12911 = (fuel+12108)+803 by omega,
    ShrincsSignSecretCall.execute_call s depth hp hsp]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12108)
    (secretResult hash depth s))).charge 1102 1 = _
  rw [show fuel+12108 = (fuel+12105)+3 by omega,
    (setup_steps (secretResult hash depth s) depth (secret_pc hash depth s)
      (secret_stack hash depth s)).execute, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+12105)
    (chainStart hash depth s))).charge 3 0).charge 1102 1 = _
  rw [ShrincsSignChainLoop.execute_fifteen hash depth _ (initialized hash depth s hl) rfl fuel,
    charge_charge, charge_charge]
  rfl

theorem exit_pc (hash : Hash) (depth : Fin 10) (s : MachineState) (hl : s.getReg .x21 = 15) :
    (result hash depth s).pc = 8692 :=
  ShrincsSignChainLoop.exit_pc hash depth 15 0 _ (by decide) (by decide) (initialized hash depth s hl)

theorem result_stack (hash : Hash) (depth : Fin 10) (s : MachineState) (hl : s.getReg .x21 = 15) :
    (result hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) :=
  (ShrincsSignChainLoop.end_invariant hash depth 15 0 _ (by decide) (initialized hash depth s hl)).stack

theorem start_preserved (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    (chainStart hash depth s).getReg (ShrincsSignChainPreserved.reg r) =
      s.getReg (ShrincsSignChainPreserved.reg r) := by
  have h (t : MachineState) : (setup.res.toState t).getReg (ShrincsSignChainPreserved.reg r) =
      t.getReg (ShrincsSignChainPreserved.reg r) := by fin_cases r <;> rfl
  exact (h _).trans (ShrincsSignSecretPreserved.returned_preserved depth s _ r)

theorem result_preserved (hash : Hash) (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    (result hash depth s).getReg (ShrincsSignChainPreserved.reg r) =
      s.getReg (ShrincsSignChainPreserved.reg r) :=
  (ShrincsSignChainPreserved.loop_preserved hash depth 15 0 _ r).trans (start_preserved hash depth s r)

end ShrincsGolfCandidate.ShrincsSignChainExecution
#print axioms ShrincsGolfCandidate.ShrincsSignChainExecution.execute_chain
#print axioms ShrincsGolfCandidate.ShrincsSignChainExecution.result_preserved
