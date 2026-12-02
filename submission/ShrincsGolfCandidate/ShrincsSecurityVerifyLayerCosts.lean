import ShrincsGolfCandidate.ShrincsSecurityVerifyWotsCosts
import ShrincsGolfCandidate.ShrincsSecurityVerifyAuthCosts

namespace ShrincsGolfCandidate.ShrincsSecurityVerifyLayerCosts
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecurityVerifyAuthCosts (query_bind)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsLayerExecution (compressed returned)
open ShrincsLayerChains (trace prepared)
open ShrincsForsAuthStep (currentNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 350000
attribute [local irreducible] calls execute

abbrev price (m : ShrincsSha2.Node) := sum (fun j => 15 - digits m j) 35 0+10

private theorem auth (h : Hash) (s : MachineState) (base fuel : Nat)
    (hpc : s.pc=5280) (hsp : s.getReg .x2=16776288) (hp : s.getReg .x27=BitVec.ofNat 64 base)
    (hb : base+704 ≤ 6000) (ha : base%8=0) :
    calls h (execute ShrincsMachine.verifyImage (fuel+9915) s) = 9+calls h (execute ShrincsMachine.verifyImage (fuel+9864-(ShrincsXmssAuthExecution.trace h s).steps) (ShrincsXmssAuthExecution.returned h s)) := by
  have hc := (ShrincsXmssAuthCall.call_steps s).execute (fuel+9906)
  rw [ShrincsXmssAuthCall.entry_eq s hpc hsp] at hc
  rw [show fuel+9915=(fuel+9906)+9 by omega,hc,calls_map]
  exact ShrincsSecurityVerifyAuthCosts.xmss h fuel (base+560) (ShrincsXmssAuthExecution.called s) rfl rfl rfl (ShrincsXmssAuthExecution.auth_pointer s base hp) (by omega) (by omega)

private theorem chains (h : Hash) (s : MachineState) (i : Fin 5) (hs : ShrincsLayerInvariant.Invariant i.val s) (hp : s.pc=5348) (fuel : Nat) :
    calls h (execute ShrincsMachine.verifyImage (fuel+425337) s) =
      sum (fun j => 15-digits (ShrincsBytes.unpack (currentNode s)) j) 35 0 + calls h (execute ShrincsMachine.verifyImage (fuel+425145-(trace h s i).steps) (trace h s i).state) := by
  have hp' := (ShrincsLayerPrepare.prepare_steps s i).execute (fuel+425145)
  rw [ShrincsLayerInvariant.entry_eq s i hs hp] at hp'
  rw [show fuel+425337=(fuel+425145)+192 by omega,hp',calls_map]
  exact ShrincsSecurityVerifyWotsCosts.outer h 35 0 (prepared s i) (ShrincsLayerPrepare.outer_invariant s i) (ShrincsLayerPrepare.parameters s i).1 (by decide) (digits (ShrincsBytes.unpack (currentNode s))) (ShrincsWotsDigitRefinement.layer_steps s i) _ (by omega)

theorem layer (h : Hash) (s : MachineState) (i : Fin 5) (hs : ShrincsLayerInvariant.Invariant i.val s) (hp : s.pc=5348) (fuel : Nat) (hf : 443230 ≤ fuel) :
    calls h (execute ShrincsMachine.verifyImage fuel s) = price (ShrincsBytes.unpack (currentNode s)) + calls h (execute ShrincsMachine.verifyImage (fuel-(ShrincsLayerIteration.trace h s i).steps) (ShrincsLayerIteration.trace h s i).state) := by
  let w := trace h s i
  let c := compressed h s i
  let a := ShrincsXmssAuthExecution.trace h c
  have hw : w.steps≤425145 := (ShrincsLayerChains.bounds h s i).1
  have hav := (ShrincsXmssAuthExecution.bounds h c).1
  change a.steps+51≤9915 at hav
  let f := fuel-443230+8+4863
  have hc := chains h s i hs hp (f+9915+3107)
  rw [show f+9915+3107+425337=fuel by dsimp [f]; omega] at hc
  rw [hc]
  change _+calls h (execute ShrincsMachine.verifyImage (f+9915+3107+425145-w.steps) w.state) = _
  have hi := ShrincsLayerChains.exit_invariant h s i
  rw [show f+9915+3107+425145-w.steps=(f+425145-w.steps+9915)+3107 by omega,
    ShrincsWotsCompressExecution.execute_compress _ (ShrincsLayerChains.exit_pc h s i) hi.stack hi.endpoints,query_bind,calls_map]
  change _+(1+calls h (execute ShrincsMachine.verifyImage (f+425145-w.steps+9915) c)) = _
  rw [auth h c (2480+704*i.val) _ (ShrincsWotsCompressReturn.return_pc _ _) (ShrincsWotsCompressReturn.return_stack _ _) (ShrincsLayerExecution.compressed_pointer h s i) (by have := i.isLt; omega) (by omega)]
  change _+(1+(9+calls h (execute ShrincsMachine.verifyImage (f+425145-w.steps+9864-a.steps) (returned h s i)))) = _
  rw [show f+425145-w.steps+9864-a.steps=fuel-(w.steps+a.steps+3358)+8 by dsimp [f]; omega,ShrincsLayerInvariant.execute_advance,calls_map]
  unfold price
  rw [←Nat.add_assoc 1 9,←Nat.add_assoc]
  rfl
end ShrincsGolfCandidate.ShrincsSecurityVerifyLayerCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyLayerCosts.layer
