import ShrincsGolfCandidate.ShrincsHypertreeTerminal

/-! The startup code saves the HALT stub address for the verifier's return. -/
namespace ShrincsGolfCandidate.ShrincsVerifyReturnAddress
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem prepared_return (s : MachineState) :
    (ShrincsVerifyEntry.prepare.res.toState s).getMem 16777208#64 = 4104 := by
  have h : readMem {} ⟨none, 16777208⟩ ShrincsVerifyEntry.prepare.res.st.mem =
      some (.c 4104, []) := by rfl
  exact Result.toState_getMem_of_read ShrincsVerifyEntry.prepare.res s h (by simp [Oblig.all])

theorem digest_return (s : MachineState) (a : BitVec 256) :
    (ShrincsVerifyDigest.afterDigest s a).getMem 16777208#64 = 4104 := by
  change ((((ShrincsVerifyEntry.prepare.res.toState s).setMem 16776304#64
    (a.extractLsb' 0 64)).setMem 16776312#64 (a.extractLsb' 64 64)).setMem
    16776320#64 (a.extractLsb' 128 64) |>.setMem
    16776328#64 (a.extractLsb' 192 64)).getMem 16777208#64 = 4104
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using prepared_return s

theorem decoded_return (s : MachineState) (a : BitVec 256) :
    (ShrincsForsLeafContext.decoded s a).getMem 16777208#64 = 4104 := by
  have h : readMem {} ⟨none, 16777208⟩ ShrincsVerifyDigest.decodeDigest.res.st.mem =
      some (.ld (.c 16777208), []) := by rfl
  exact (Result.toState_getMem_of_read ShrincsVerifyDigest.decodeDigest.res
    (ShrincsVerifyDigest.afterDigest s a) h (by simp [Oblig.all])).trans (digest_return s a)

theorem setup_saved (s : MachineState) :
    (ShrincsForsLoopSetup.setup.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := rfl

theorem loop_return (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (ShrincsForsLoopSetup.loopStart hash message pk sig).getMem 16777208#64 = 4104 :=
  (setup_saved _).trans (decoded_return _ _)

end ShrincsGolfCandidate.ShrincsVerifyReturnAddress
#print axioms ShrincsGolfCandidate.ShrincsVerifyReturnAddress.loop_return
