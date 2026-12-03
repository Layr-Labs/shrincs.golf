import ShrincsGolfCandidate.ShrincsSecuritySignTotals
import ShrincsGolfCandidate.ShrincsSecuritySignForsGenerationCosts
import ShrincsGolfCandidate.ShrincsSignLayerEntry
import ShrincsGolfCandidate.ShrincsSecurityKeygenCosts

/-! Fixed-oracle pointwise query-count comparison for signing, at the contract's actual loaded input and public entry point. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignMachine
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSignLoadedInputs (loaded)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

abbrev price (h : Hash) (sk : SecretKey) (msg : Message) := 1860602+(287743*4+ShrincsSecuritySignDigits.final (ShrincsSignRawXmssField.message h sk msg 4))

private theorem input_eq (s : MachineState) (hp : s.pc=4096) (hsp : s.getReg .x2=16777216) : ShrincsSignEntry.entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem machine (h : Hash) (sk : SecretKey) (msg : Message) :
    price h sk msg ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .sign (sk,msg)) := by
  let s := loaded sk msg
  let t := ShrincsSignForsRecovery.recovery h (ShrincsSignForsRecovery.afterGeneration h s)
  let u := ShrincsSignForsRecovery.result h s
  let fuel := CYCLE_LIMIT-2805939128
  have ht := (ShrincsSignForsRecoveryLoop.ten_bounds h (ShrincsSignForsRecovery.prepare.res.toState (ShrincsSignForsRecovery.afterGeneration h s))).1
  change t.steps ≤ 147328 at ht
  have hf := ShrincsSecuritySignForsGenerationCosts.entry h s (fuel+1182574880)
  have hs := ShrincsSecuritySignTotals.layers h sk msg 5 0 u (by decide) (by decide) (by decide) (ShrincsSignLayerEntry.invariant h s) (ShrincsSignLayerSemanticEntry.first h sk msg) (fuel+147328-t.steps)
  change 1860602+calls h (execute ShrincsMachine.signImage (fuel+1182574880+147328-t.steps) u) ≤ _ at hf
  rw [show fuel+1182574880+147328-t.steps=(fuel+147328-t.steps)+236514972*5+20 by omega,
    show fuel+1182574880+1623364248=CYCLE_LIMIT by change CYCLE_LIMIT-2805939128+1182574880+1623364248=CYCLE_LIMIT; decide] at hf
  have hp : s.pc=4096 := by simp [s,loaded,initialState,inputBuffers,MachineState.pc_writeBytesAsWords,initialMachine]
  rw [input_eq s hp rfl] at hf
  rw [ShrincsSecurityKeygenCosts.machine_calls]
  exact (Nat.add_le_add_left hs 1860602).trans hf

end ShrincsGolfCandidate.ShrincsSecuritySignMachine
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignMachine.machine
