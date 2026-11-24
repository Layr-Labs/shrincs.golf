import ShrincsGolfCandidate.ShrincsSignLayerRecovery
import ShrincsGolfCandidate.ShrincsSignForsCompressionWots
import ShrincsGolfCandidate.ShrincsSignLayerSigning
/-! The signer retains the layer, tree, leaf, and WOTS domain register up to the layer advance. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerSigning (trace siblings prepared)
open ShrincsSignLayerNext (current)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def reg (j : Fin 4) : Reg := match j.val with | 0 => .x18 | 1 => .x8 | 2 => .x9 | _ => .x22
private def siblingIndex (j : Fin 4) : Fin 9 := match j.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 4
private def savedIndex (j : Fin 4) : Fin 12 := match j.val with | 0 => 9 | 1 => 11 | 2 => 10 | _ => 5
private theorem sibling_reg (j : Fin 4) : ShrincsSignXmssSiblingPreserved.reg (siblingIndex j) = reg j := by fin_cases j <;> rfl
private theorem wots_reg (j : Fin 4) : ShrincsSignWotsLoopPreserved.reg (siblingIndex j) = reg j := by fin_cases j <;> rfl
private theorem root_reg (j : Fin 4) : ShrincsSignAuthExit.savedReg ⟨(savedIndex j).val,by omega⟩ = reg j := by fin_cases j <;> rfl

theorem signed (hash : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s) (j : Fin 4) :
    (trace hash l s).state.getReg (reg j) = s.getReg (reg j) := by
  have h := ShrincsSignWotsLoopPreserved.signing hash 35 0 (prepared hash l s) (by decide)
    (ShrincsSignLayerSigning.prepared_invariant hash l s hs) (siblingIndex j)
  rw [wots_reg] at h
  have hd (t : MachineState) : (ShrincsSignWotsDecode.prepare.res.toState t).getReg (reg j) = t.getReg (reg j) := by fin_cases j <;> rfl
  have hp := ShrincsSignXmssSiblingPreserved.loop hash l 9 0 s (siblingIndex j)
  rw [sibling_reg] at hp
  exact h.trans ((hd (siblings hash l s)).trans hp)

theorem recovery_wots (hash : Hash) (l : Fin 4) (s : MachineState) (hs : ShrincsSignLayerInvariant.Signed (current l) s) (j : Fin 4) :
    (ShrincsSignLayerRecovery.wots hash l s).state.getReg (reg j) = s.getReg (reg j) := by
  have h := ShrincsSignWotsLoopPreserved.recovery hash 35 0 (ShrincsSignLayerRecovery.prepared l s) (by decide)
    (ShrincsSignLayerRecovery.prepared_invariant l s hs) (siblingIndex j)
  rw [wots_reg] at h
  have hd (t : MachineState) : (ShrincsSignWotsRecoveryDecode.prepare.res.toState t).getReg (reg j) = t.getReg (reg j) := by fin_cases j <;> rfl
  have hb : (ShrincsSignLayerRecovery.branched l s).getReg (reg j) = s.getReg (reg j) := by
    fin_cases l <;> fin_cases j <;> first | exact hs.layerIndex.symm | rfl
  exact h.trans ((hd _).trans hb)

theorem recovered (hash : Hash) (l : Fin 4) (s : MachineState) (hs : ShrincsSignLayerInvariant.Signed (current l) s) (j : Fin 4) :
    (ShrincsSignXmssRecovery.result hash (ShrincsSignLayerRecovery.wots hash l s).state).getReg (reg j) = s.getReg (reg j) := by
  have h := ShrincsSignXmssRecovery.result_register hash (ShrincsSignLayerRecovery.wots hash l s).state (current l)
    (ShrincsSignLayerRecovery.wots_pointer hash l s hs) (savedIndex j)
  rw [root_reg] at h
  exact h.trans (recovery_wots hash l s hs j)

theorem next_kind (hash : Hash) (l : Fin 4) (s : MachineState) (hs : ShrincsSignLayerInvariant.Signed (current l) s) :
    (ShrincsSignLayerRecovery.result hash l s).getReg .x22 = s.getReg .x22 :=
  (show ∀ t : MachineState, (ShrincsSignLayerNext.result t).getReg .x22 = t.getReg .x22 from fun _ => rfl)
    (ShrincsSignXmssRecovery.result hash (ShrincsSignLayerRecovery.wots hash l s).state) |>.trans (recovered hash l s hs 3)
theorem signed_message (hash : Hash) (l : Fin 5) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant l s) :
    ShrincsSignForsCompressionMessage.message (trace hash l s).state = ShrincsSignForsCompressionMessage.message s := by
  have mem := ShrincsSignWotsLoopPreserved.signing_memory hash 35 0 (prepared hash l s) (by decide)
    (ShrincsSignLayerSigning.prepared_invariant hash l s hs)
  have hm : ShrincsSignForsCompressionMessage.message (trace hash l s).state = ShrincsSignForsCompressionMessage.message (prepared hash l s) :=
    congrArg₂ (fun hi lo : Word => hi ++ lo) (mem 16776152#64 (by decide)) (mem 16776160#64 (by decide))
  have hd (t : MachineState) : ShrincsSignForsCompressionMessage.message (ShrincsSignWotsDecode.prepare.res.toState t) = ShrincsSignForsCompressionMessage.message t := rfl
  exact hm.trans ((hd _).trans (ShrincsSignForsCompressionWots.loop hash l 9 0 s))
end ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames.recovered
#print axioms ShrincsGolfCandidate.ShrincsSignLayerRegisterFrames.signed
