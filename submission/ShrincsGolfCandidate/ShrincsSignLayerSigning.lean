import ShrincsGolfCandidate.ShrincsSignLayerInvariant

/-! Execute sibling generation and all WOTS signing elements in one layer. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSigning
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsSignLayerInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def siblings (hash : Hash) (layer : Fin 5) (s : MachineState) : MachineState :=
  ShrincsSignXmssSiblingLoop.run hash layer 9 0 s
def prepared (hash : Hash) (layer : Fin 5) (s : MachineState) : MachineState :=
  ShrincsSignWotsDecode.prepare.res.toState (siblings hash layer s)
def trace (hash : Hash) (layer : Fin 5) (s : MachineState) : ShrincsSignWotsLoop.Trace :=
  ShrincsSignWotsLoop.run hash 35 0 (prepared hash layer s)

theorem prepared_context (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Invariant layer s) :
    Context layer (prepared hash layer s) :=
  ShrincsSignLayerInvariant.decode layer _ (ShrincsSignLayerInvariant.siblings hash layer s hs)

theorem prepared_invariant (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Invariant layer s) :
    ShrincsSignWotsInvariant.Invariant 0 (prepared hash layer s) := by
  have hc := ShrincsSignLayerInvariant.siblings hash layer s hs
  exact ShrincsSignWotsFirstLayer.prepared_invariant layer _ hc.base hc.wotsLimit hc.signatureSlot

theorem result_signed (hash : Hash) (layer : Fin 5) (s : MachineState) (hs : Invariant layer s) :
    Signed layer (trace hash layer s).state := by
  have hi := prepared_invariant hash layer s hs
  refine ⟨ShrincsSignLayerInvariant.signing hash layer _ (prepared_context hash layer s hs) hi,?_,
    ShrincsSignWotsLoop.pc hash 35 0 _ (by decide) (by decide) hi⟩
  have hp : (trace hash layer s).state.getReg .x21 = (prepared hash layer s).getReg .x21 := by
    simpa only [trace, ShrincsSignWotsLoopPreserved.reg] using
      ShrincsSignWotsLoopPreserved.signing hash 35 0 (prepared hash layer s) (by decide) hi (⟨3,by decide⟩ : Fin 9)
  exact hp.trans (ShrincsSignLayerInvariant.decode_pointer layer _ (ShrincsSignLayerInvariant.siblings hash layer s hs))

private theorem combine_charge (r : Execution) (c b : Nat) :
    ((r.charge c b).charge 194 0).charge 323391774 291772 = r.charge (c+323391968) (b+291772) := by
  simp only [charge_charge]
  congr 1 <;> omega

theorem execute_signing (hash : Hash) (layer : Fin 5) (s : MachineState)
    (hs : Invariant layer s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236600756) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+453215-(trace hash layer s).steps) (trace hash layer s).state)).charge
        ((trace hash layer s).cycles+323391968) ((trace hash layer s).blocks+291772) := by
  have hc := ShrincsSignXmssSiblingLoop.execute_nine hash layer s hs.siblings (fuel+453409)
  rw [show fuel+453409+236147347 = fuel+236600756 by omega] at hc
  have hi := ShrincsSignXmssSiblingLoop.end_invariant hash layer 9 0 s (by decide) hs.siblings
  have hdEnd : (siblings hash layer s).getReg .x20 = 16776457 := by
    have h : (siblings hash layer s).getReg .x20 = s.getReg .x20 := by
      simpa only [siblings, ShrincsSignXmssSiblingPreserved.reg] using
        ShrincsSignXmssSiblingPreserved.loop hash layer 9 0 s (⟨3,by decide⟩ : Fin 9)
    exact h.trans hs.decoderEnd
  have hd := ShrincsSignWotsDecode.execute_prepare (siblings hash layer s)
    (ShrincsSignXmssSiblingLoop.exit_pc hash layer s hs.siblings) hi.stack hdEnd (fuel+453215)
  have hw := ShrincsSignWotsLoop.execute_all hash (prepared hash layer s)
    (prepared_invariant hash layer s hs) rfl fuel
  have hj : evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+453409) (siblings hash layer s)) =
      ((evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+453215-(trace hash layer s).steps) (trace hash layer s).state)).charge
        (trace hash layer s).cycles (trace hash layer s).blocks).charge 194 0 := by
    rw [show fuel+453409 = (fuel+453215)+194 by omega, hd, evalWithAnswerFn_map]
    exact congrArg (fun r : Execution => r.charge 194 0) hw
  exact hc.trans ((congrArg (fun r : Execution => r.charge 323391774 291772) hj).trans (combine_charge _ _ _))

end ShrincsGolfCandidate.ShrincsSignLayerSigning
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSigning.execute_signing
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSigning.result_signed
