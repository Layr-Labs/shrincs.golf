import ShrincsGolfCandidate.ShrincsKeygenCompressHelper

/-! Execution of a complete key-generation WOTS leaf, including return. -/
namespace ShrincsGolfCandidate.ShrincsKeygenLeafExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

shrincs_block setup := pathRun {} ShrincsMachine.keygenImage 4680 30 4272
  (ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩)

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4272)
      18 18 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 4680 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

theorem initialized (s : MachineState) : ShrincsKeygenIteration.Invariant 0 (setup.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def chains (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenOuterLoop.run hash 35 0 (setup.res.toState s)

def callEntry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16770000) }
shrincs_block callCompress := pathRun {} ShrincsMachine.keygenImage 5036 20 4940 callEntry

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (callEntry.toState s 4940) 13 13 (callCompress.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 5036 s _ _ _ _ callCompress
    (by simp [callCompress.res, Oblig.holds])).1

private theorem call_entry_eq (s : MachineState) (hp : s.pc = 4940) (hsp : s.getReg .x2 = 16770000) :
    callEntry.toState s 4940 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem helper_entry (s : MachineState) :
    ShrincsKeygenCompressHelper.helperEntry.toState (callCompress.res.toState s) 5036 =
      callCompress.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r; cases r <;> rfl

def compressAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsKeygenCompressHelper.frame.res.toState (callCompress.res.toState s))))
def compressResult (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenCompressHelper.returned (callCompress.res.toState s) (compressAnswer hash s)
def compressed (hash : Hash) (s : MachineState) : MachineState := compressResult hash (chains hash s)

theorem execute_compress (hash : Hash) (s : MachineState) (hp : s.pc = 4940)
    (hsp : s.getReg .x2 = 16770000) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+7972) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (compressResult hash s))).charge 10971 10 := by
  have hc := (call_steps s).execute (fuel+7959)
  rw [call_entry_eq s hp hsp] at hc
  have hh := ShrincsKeygenCompressHelper.execute_helper (callCompress.res.toState s) fuel
  rw [helper_entry] at hh
  rw [show fuel+7972 = (fuel+7959)+13 by omega, hc, evalWithAnswerFn_map, hh]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  rfl

theorem chains_pc (hash : Hash) (s : MachineState) : (chains hash s).pc = 4940 :=
  ShrincsKeygenOuterLoop.exit_pc hash 35 0 _ (by decide) (by decide)

theorem chains_stack (hash : Hash) (s : MachineState) : (chains hash s).getReg .x2 = 16770000 :=
  (ShrincsKeygenOuterLoop.end_invariant hash 35 0 _ (by decide) (initialized s)).stack

theorem execute_compressed (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+461065)
      ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4272)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (compressed hash s))).charge 631504 570 := by
  unfold compressed
  rw [show fuel+461065 = ((fuel+7972)+453075)+18 by omega, (setup_steps s).execute,
    evalWithAnswerFn_map, ShrincsKeygenOuterLoop.execute_thirty_five hash _ (initialized s) rfl (fuel+7972)]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+7972)
    (chains hash s))).charge 620515 560).charge 18 0 = _
  rw [execute_compress hash (chains hash s) (chains_pc hash s) (chains_stack hash s) fuel,
    charge_charge, charge_charge]

def epilogueCode : List (BitVec 32) := ShrincsMachine.keygenImage.code.drop 224 |>.take 11
shrincs_block epilogue := symRun {} epilogueCode 4992 11

private theorem epilogue_code : CodeAt ShrincsMachine.keygenImage 4992 epilogueCode := by
  unfold CodeAt epilogueCode
  decide

theorem epilogue_steps (s : MachineState) (hp : s.pc = 4992) (hsp : s.getReg .x2 = 16770000) :
    Steps ShrincsMachine.keygenImage s 11 11 (epilogue.res.toState s) := by
  apply symRun_sound epilogue epilogue_code s hp
  simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

def result (hash : Hash) (s : MachineState) : MachineState :=
  epilogue.res.toState (compressed hash s)

theorem execute_leaf (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+461076)
      ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4272)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (result hash s))).charge 631515 570 := by
  rw [show fuel+461076 = (fuel+11)+461065 by omega, execute_compressed hash s (fuel+11),
    (epilogue_steps (compressed hash s) rfl rfl).execute fuel, evalWithAnswerFn_map, charge_charge]
  rfl

end ShrincsGolfCandidate.ShrincsKeygenLeafExecution
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafExecution.execute_leaf
