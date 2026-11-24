import ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts
import ShrincsGolfCandidate.ShrincsSecuritySignLayerCosts
import ShrincsGolfCandidate.ShrincsSignWotsLayerEndpoints

/-! A nonterminal signed layer recovers its WOTS and XMSS public key, charging the complementary chain steps, one endpoint compression, and nine climb hashes. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignRecoveryCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecuritySignAuthCosts (query_bind)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSignLayerNext (current)
open ShrincsSignLayerInvariant (Signed)
open ShrincsSignLayerRecovery (prepared branched wots auth)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000
attribute [local irreducible] execute

private theorem compression_eq (s : MachineState) (hp : s.pc=6152) (hsp : s.getReg .x2=16776128) :
    ShrincsSignWotsRootCompression.entry.toState s 6152 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem root (h : Hash) (s : MachineState) (k : Fin 4) (hp : s.pc=6152) (hsp : s.getReg .x2=16776128)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*k.val)) (fuel : Nat) :
    calls h (execute ShrincsMachine.signImage (fuel+17915) s) =
    10+calls h (execute ShrincsMachine.signImage (fuel+9873-(ShrincsSignXmssRecovery.trace h s).steps)
      (ShrincsSignLayerNext.result (ShrincsSignXmssRecovery.result h s))) := by
  have hc := ShrincsSignWotsRootCompression.execute_compression s (fuel+20+9915)
  rw [compression_eq s hp hsp] at hc
  rw [show fuel+17915=(fuel+20+9915)+7980 by omega,hc,query_bind,calls_map]
  change 1+calls h (execute ShrincsMachine.signImage (fuel+20+9915) (ShrincsSignXmssRecovery.called h s)) = _
  rw [ShrincsSecuritySignAuthCosts.xmss h (fuel+20) (3040+704*k.val) _ rfl rfl rfl (ShrincsSignXmssRecovery.called_pointer h s (current k) hptr) (by fin_cases k <;> decide) (by fin_cases k <;> decide)]
  change 1+(9+calls h (execute ShrincsMachine.signImage (fuel+20+9873-(ShrincsSignXmssRecovery.trace h s).steps) (ShrincsSignXmssRecovery.result h s))) = _
  have hb := (ShrincsSignXmssAuthRoutine.nine_bounds h (ShrincsSignXmssAuthSetup.setup.res.toState (ShrincsSignXmssRecovery.called h s))).1
  change (ShrincsSignXmssRecovery.trace h s).steps ≤ 9873 at hb
  have hr := (ShrincsSignLayerControl.advance_steps (ShrincsSignXmssRecovery.result h s) (ShrincsSignXmssRecovery.result_pc h s (current k) hptr) (ShrincsSignXmssRecovery.result_stack h s (current k) hptr)).execute
    (fuel+9873-(ShrincsSignXmssRecovery.trace h s).steps)
  rw [show fuel+20+9873-(ShrincsSignXmssRecovery.trace h s).steps=fuel+9873-(ShrincsSignXmssRecovery.trace h s).steps+20 by omega,hr,calls_map,←Nat.add_assoc]
  rfl

theorem recovery (h : Hash) (k : Fin 4) (s : MachineState) (hs : Signed (current k) s) (fuel : Nat) :
    let m := ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)
    sum (fun i => 15-digits m i) 35 0 + 10 + calls h (execute ShrincsMachine.signImage
      (fuel+425250-(wots h k s).steps+9873-(auth h k s).steps) (ShrincsSignLayerRecovery.result h k s)) ≤ calls h (execute ShrincsMachine.signImage (fuel+443360) s) := by
  intro m
  have hbranch := (ShrincsSignLayerControl.branch_steps s (current k) hs.pc hs.layerIndex).execute (fuel+17915+425250+193)
  rw [show fuel+443360=(fuel+17915+425250+193)+2 by omega,hbranch,calls_map]
  have hd := ShrincsSignWotsRecoveryDecode.execute_prepare (branched k s) (ShrincsSignLayerRecovery.branched_pc k s)
    (ShrincsSignLayerInvariant.branch _ s hs.toContext).stack (fuel+17915+425250)
  change _ ≤ calls h (execute ShrincsMachine.signImage (fuel+17915+425250+193) (branched k s))
  rw [hd,calls_map]
  have hmsg : ShrincsSignWotsDigitValues.message (branched k s) = ShrincsSignForsCompressionMessage.message s := by fin_cases k <;> rfl
  have hb (j : Fin 35) : ((prepared k s).getByte (BitVec.ofNat 64 (16776344+j.val))).toNat = digits m j := by
    have hsteps := ShrincsSignWotsRecoveryDigitValues.steps (branched k s) j
    rw [hmsg] at hsteps; exact hsteps
  have hinv := ShrincsSignLayerRecovery.prepared_invariant k s hs
  have hw := ShrincsSecuritySignWotsCosts.recover_loop h 35 0 (prepared k s) (digits m) hinv rfl (by decide) hb (fuel+17915+425250) (by omega)
  have hr := root h (wots h k s).state k (ShrincsSignWotsRecoveryLoop.pc h 35 0 _ (by decide) (by decide) hinv)
    (ShrincsSignLayerRecovery.wots_context h k s hs).stack (ShrincsSignLayerRecovery.wots_pointer h k s hs) (fuel+425250-(wots h k s).steps)
  have ht := (ShrincsSignWotsRecoveryLoop.all_bounds h (prepared k s)).1
  change (wots h k s).steps ≤ 425250 at ht
  change sum (fun j => 15-digits m j) 35 0 + calls h (execute ShrincsMachine.signImage (fuel+17915+425250-(wots h k s).steps) (wots h k s).state) ≤ _ at hw
  rw [show fuel+17915+425250-(wots h k s).steps=(fuel+425250-(wots h k s).steps)+17915 by omega,hr,←Nat.add_assoc] at hw
  exact hw
end ShrincsGolfCandidate.ShrincsSecuritySignRecoveryCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignRecoveryCosts.recovery
