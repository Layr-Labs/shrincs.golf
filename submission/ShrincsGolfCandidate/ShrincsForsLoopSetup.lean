import ShrincsGolfCandidate.ShrincsForsExecution

/-! Initialization of the ten-tree loop after digest decoding. -/
namespace ShrincsGolfCandidate.ShrincsForsLoopSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsLoopInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def entry : SymState :=
  { SymState.init with regs := ((RegFile.init.set .x2 (.c 16776288)).set .x20 (.c 0)).set .x21 (.c 0) }
shrincs_block setup := pathRun {} ShrincsMachine.verifyImage 4920 10 4896 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (entry.toState s 4896) 6 6 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.verifyImage 4920 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

theorem setup_invariant (s : MachineState) : Invariant 0 (setup.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem decoded_entry (s : MachineState) (a : BitVec 256) :
    entry.toState (ShrincsForsLeafContext.decoded s a) 4896 = ShrincsForsLeafContext.decoded s a := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl

theorem execute_decoded (hash : Hash) (s : MachineState) (a : BitVec 256) (fuel : Nat) :
    let t := setup.res.toState (ShrincsForsLeafContext.decoded s a)
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+154022)
      (ShrincsForsLeafContext.decoded s a)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+151390-(ShrincsForsLoopExecution.run hash 10 0 t).steps)
        (ShrincsForsExecution.result hash t))).charge
        ((ShrincsForsLoopExecution.run hash 10 0 t).cycles+3531) 143 := by
  intro t
  have he := (setup_steps (ShrincsForsLeafContext.decoded s a)).execute (fuel+154016)
  rw [decoded_entry] at he
  rw [show fuel+154022 = (fuel+154016)+6 by omega, he, evalWithAnswerFn_map,
    ShrincsForsExecution.execute_fors hash t (setup_invariant _) rfl fuel, charge_charge]
  rw [show 6 + ((ShrincsForsLoopExecution.run hash 10 0 t).cycles+3525) =
    (ShrincsForsLoopExecution.run hash 10 0 t).cycles+3531 by omega]

def digestAnswer (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (ShrincsRawOracle.request (.publicHash (.hmsg
      (ShrincsCompact.signatureWire.symm sig).randomness ShrincsMachine.publicSeed
      (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList))))

def loopStart (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : MachineState :=
  setup.res.toState (ShrincsForsLeafContext.decoded (ShrincsLoadedInputs.loaded message pk sig)
    (digestAnswer hash message pk sig))

/-- Startup, digest parsing, all FORS trees, and the final roots hash for every loaded input. -/
theorem execute_loaded (hash : Hash) (message : Message) (pk : PublicKey)
    (sig : Bytes 5776) (fuel : Nat) :
    let t := loopStart hash message pk sig
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+156815)
      (ShrincsLoadedInputs.loaded message pk sig)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+151390-(ShrincsForsLoopExecution.run hash 10 0 t).steps)
        (ShrincsForsExecution.result hash t))).charge
        ((ShrincsForsLoopExecution.run hash 10 0 t).cycles+6953) 145 := by
  intro t
  rw [show fuel+156815 = (fuel+154022)+2793 by omega,
    ShrincsVerifyDigest.execute_prefix]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+154022)
    (ShrincsForsLeafContext.decoded (ShrincsLoadedInputs.loaded message pk sig)
      (digestAnswer hash message pk sig)))).charge 3422 2 = _
  rw [execute_decoded, charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+151390-(ShrincsForsLoopExecution.run hash 10 0 t).steps)
    (ShrincsForsExecution.result hash t))).charge
    (3422+((ShrincsForsLoopExecution.run hash 10 0 t).cycles+3531)) 145 = _
  rw [show 3422+((ShrincsForsLoopExecution.run hash 10 0 t).cycles+3531) =
    (ShrincsForsLoopExecution.run hash 10 0 t).cycles+6953 by omega]

end ShrincsGolfCandidate.ShrincsForsLoopSetup
#print axioms ShrincsGolfCandidate.ShrincsForsLoopSetup.execute_decoded

#print axioms ShrincsGolfCandidate.ShrincsForsLoopSetup.execute_loaded
