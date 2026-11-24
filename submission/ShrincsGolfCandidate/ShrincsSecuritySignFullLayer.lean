import ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames
import ShrincsGolfCandidate.ShrincsSecuritySignRecoveryCosts
import ShrincsGolfCandidate.ShrincsSecuritySignDigits
namespace ShrincsGolfCandidate.ShrincsSecuritySignFullLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSecurityFixedCosts (calls)
open ShrincsSignLayerSigning (trace)
open ShrincsSignLayerNext (current)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSecuritySignDigits (final)
set_option maxRecDepth 16384
set_option maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] execute calls sum digits

theorem fuel_le (h : Hash) (s : MachineState) (x y : Nat) (hxy : x≤y) : calls h (execute ShrincsMachine.signImage x s) ≤ calls h (execute ShrincsMachine.signImage y s) := by
  have hm := ShrincsSecurityExecutionCalls.mono h ShrincsMachine.signImage x (y-x) s
  rwa [Nat.sub_add_cancel hxy] at hm

private theorem add_prices (a b c d e f : Nat) (hs : 287173+a+d≤e) (hr : b+10+c≤d) (hab : a+b=560) (hfc : f≤c) : 287743+f≤e := by omega

private theorem fuel_floor (fuel w v a : Nat) (hw : w≤453215) (hv : v≤425250) (ha : a≤9873) : fuel≤fuel+453215-w+425250-v+9873-a := by omega

theorem intermediate (h : Hash) (k : Fin 4) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant (current k) s) (fuel : Nat) :
    287743+calls h (execute ShrincsMachine.signImage fuel (ShrincsSignLayerRecovery.result h k (trace h (current k) s).state)) ≤ calls h (execute ShrincsMachine.signImage (fuel+237044116) s) := by
  generalize hwdef : trace h (current k) s = w
  generalize hvdef : ShrincsSignLayerRecovery.wots h k w.state = v
  generalize hadef : ShrincsSignLayerRecovery.auth h k w.state = a
  generalize hudef : ShrincsSignLayerRecovery.result h k w.state = u
  let m := ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)
  have hw : (trace h (current k) s).steps≤453215 := (ShrincsSignWotsLoop.all_bounds h (ShrincsSignLayerSigning.prepared h (current k) s)).1
  rw [hwdef] at hw
  have hv : (ShrincsSignLayerRecovery.wots h k w.state).steps≤425250 := (ShrincsSignWotsRecoveryLoop.all_bounds h (ShrincsSignLayerRecovery.prepared k w.state)).1
  rw [hvdef] at hv
  have ha : (ShrincsSignLayerRecovery.auth h k w.state).steps≤9873 := (ShrincsSignXmssAuthRoutine.nine_bounds h (ShrincsSignXmssAuthSetup.setup.res.toState (ShrincsSignXmssRecovery.called h (ShrincsSignLayerRecovery.wots h k w.state).state))).1
  rw [hadef] at ha
  have sign := ShrincsSecuritySignLayerCosts.signed h (current k) s hs (fuel+443360)
  dsimp only at sign
  rw [hwdef,show fuel+443360+236600756=fuel+237044116 by omega] at sign
  have ready := ShrincsSignLayerSigning.result_signed h (current k) s hs
  rw [hwdef] at ready
  have recover := ShrincsSecuritySignRecoveryCosts.recovery h k w.state ready (fuel+453215-w.steps)
  have hh := ShrincsSignLayerRegisterFrames.signed_message h (current k) s hs
  rw [hwdef] at hh
  dsimp only at recover
  rw [hh,hvdef,hadef,hudef,show fuel+453215-w.steps+443360=fuel+443360+453215-w.steps by omega] at recover
  let x := sum (fun j => 1+digits m j) 35 0
  let y := sum (fun j => 15-digits m j) 35 0
  let g := fuel+453215-w.steps+425250-v.steps+9873-a.steps
  let c := calls h (execute ShrincsMachine.signImage g u)
  let d := calls h (execute ShrincsMachine.signImage (fuel+443360+453215-w.steps) w.state)
  let e := calls h (execute ShrincsMachine.signImage (fuel+237044116) s)
  let f := calls h (execute ShrincsMachine.signImage fuel u)
  change 287173+x+d≤e at sign
  change y+10+c≤d at recover
  have hc : f≤c := fuel_le h u fuel g (fuel_floor fuel w.steps v.steps a.steps hw hv ha)
  change 287743+f≤e
  exact add_prices x y c d e f sign recover (ShrincsSecuritySignDigits.complement m) hc

theorem last (h : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s) (fuel : Nat) : final (ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)) ≤ calls h (execute ShrincsMachine.signImage (fuel+237044116) s) := by
  have hg := ShrincsSecuritySignLayerCosts.signed h l s hs (fuel+443360)
  rw [show fuel+443360+236600756=fuel+237044116 by omega] at hg
  let a := final (ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s))
  let b := calls h (execute ShrincsMachine.signImage (fuel+443360+453215-(trace h l s).steps) (trace h l s).state)
  change a+b≤_ at hg
  exact (Nat.le_add_right a b).trans hg
end ShrincsGolfCandidate.ShrincsSecuritySignFullLayer
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignFullLayer.intermediate
