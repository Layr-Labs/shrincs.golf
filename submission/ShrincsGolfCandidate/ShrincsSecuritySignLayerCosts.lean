import ShrincsGolfCandidate.ShrincsSecuritySignWotsCosts
import ShrincsGolfCandidate.ShrincsSignLayerSignatureFields

/-! The compiled XMSS sibling tree generation contributes 287173 raw queries per layer. The ensuing WOTS signature contributes 35 secret derivations and its message-selected chain steps. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignLayerCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecurityExecutionPrefix (value lower)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSignLayerSigning (siblings prepared trace)
open ShrincsSignLayerInvariant (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
attribute [local irreducible] execute ShrincsSignXmssSiblingLoop.run ShrincsSignWotsLoop.run

def digits (m : ShrincsSha2.Node) (i : Fin 35) := SLHDSA.chainStepsCore ShrincsSha2.primitives.core m i.val

theorem siblings_cost (h : Hash) (l : Fin 5) (s : MachineState) (hs : Invariant l s) (fuel : Nat) :
    287173 + calls h (execute ShrincsMachine.signImage fuel (siblings h l s)) ≤
      calls h (execute ShrincsMachine.signImage (fuel+236147347) s) := by
  have hp := ShrincsSignXmssSiblingLoop.execute_nine h l s hs.siblings 0
  have hz (t : MachineState) : evalWithAnswerFn h (execute ShrincsMachine.signImage 0 t) = ⟨.unfinished,t,0,0⟩ := by simp only [execute,evalWithAnswerFn_pure]
  rw [Nat.zero_add,hz] at hp
  simp only [Execution.charge,Nat.add_zero] at hp
  exact lower h ShrincsMachine.signImage s (siblings h l s) 236147347 323391774 291772 287173 fuel hp (by decide)

theorem signed (h : Hash) (l : Fin 5) (s : MachineState) (hs : Invariant l s) (fuel : Nat) :
    let m := ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s)
    287173 + sum (fun i => 1+digits m i) 35 0 + calls h (execute ShrincsMachine.signImage
      (fuel+453215-(trace h l s).steps) (trace h l s).state) ≤ calls h (execute ShrincsMachine.signImage (fuel+236600756) s) := by
  intro m
  have hi := ShrincsSignXmssSiblingLoop.end_invariant h l 9 0 s (by decide) hs.siblings
  have hreg : (siblings h l s).getReg .x20 = s.getReg .x20 := by
    simpa only [siblings,ShrincsSignXmssSiblingPreserved.reg] using ShrincsSignXmssSiblingPreserved.loop h l 9 0 s (⟨3,by decide⟩ : Fin 9)
  have hd := ShrincsSignWotsDecode.execute_prepare (siblings h l s) (ShrincsSignXmssSiblingLoop.exit_pc h l s hs.siblings) hi.stack (hreg.trans hs.decoderEnd) (fuel+453215)
  have hb (i : Fin 35) : ((prepared h l s).getByte (BitVec.ofNat 64 (16776424+i.val))).toNat = digits m i := by
    have hx := ShrincsSignWotsDigitValues.steps (siblings h l s) i
    have hm : ShrincsSignWotsDigitValues.message (siblings h l s) = ShrincsSignForsCompressionMessage.message s := ShrincsSignForsCompressionWots.loop h l 9 0 s
    rw [hm] at hx
    exact hx
  have ht := ShrincsSecuritySignWotsCosts.sign_loop h 35 0 (prepared h l s) (digits m) (ShrincsSignLayerSigning.prepared_invariant h l s hs) rfl (by decide) hb (fuel+453215) (by omega)
  have hh := siblings_cost h l s hs (fuel+453215+194)
  rw [hd,calls_map,show fuel+453215+194+236147347=fuel+236600756 by omega] at hh
  exact Nat.le_trans (by simpa only [Nat.add_assoc,trace,prepared] using Nat.add_le_add_left ht 287173) hh

end ShrincsGolfCandidate.ShrincsSecuritySignLayerCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignLayerCosts.signed
