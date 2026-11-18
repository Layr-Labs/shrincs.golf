import ShrincsGolfCandidate.ShrincsSignRandomizerFrame

/-! Store the randomizer and construct the signing message-digest query. -/
namespace ShrincsGolfCandidate.ShrincsSignDigestFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c 16776128)).set .x31 (.c 16776552) }
shrincs_block prepare := pathRun {} ShrincsMachine.signImage 0 3000 4568 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 4568) 1234 1234 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

theorem prepare_fetch (s : MachineState) :
    fetch ShrincsMachine.signImage (prepare.res.toState s) = some (.base .ECALL) :=
  (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).2.2 rfl

theorem execute_hash_frame (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+1235) (entry.toState s 4568) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput (prepare.res.toState s))
      (fun r : Execution => r.charge 1834 2) <$>
        execute ShrincsMachine.signImage fuel (writeHash (prepare.res.toState s) answer)) := by
  have h0 : (prepare.res.toState s).getReg .x5 = 0 := rfl
  have h10 : (prepare.res.toState s).getReg .x10 = 16776424 := rfl
  have h11 : (prepare.res.toState s).getReg .x11 = 128 := rfl
  have h12 : (prepare.res.toState s).getReg .x12 = 16776208 := rfl
  have hv : hashArgumentsValid (prepare.res.toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    decide
  have hb : (hashInput (prepare.res.toState s)).blocks = 2 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+1235 = (fuel+1)+1234 by omega, (prepare_steps s).execute,
    execute_hash _ (prepare_fetch s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def answer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (hashInput (prepare.res.toState s)))
def result (hash : Hash) (s : MachineState) : MachineState :=
  writeHash (prepare.res.toState s) (answer hash s)

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 5164 := rfl

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 := rfl

end ShrincsGolfCandidate.ShrincsSignDigestFrame
#print axioms ShrincsGolfCandidate.ShrincsSignDigestFrame.execute_hash_frame
