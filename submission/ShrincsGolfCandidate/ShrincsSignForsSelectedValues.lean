import ShrincsGolfCandidate.ShrincsSignForsSecret
import ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
import ShrincsGolfCandidate.ShrincsRelocatedReads

/-! The signing FORS hash helper returns the low 128 bits of its oracle answer. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSelectedValues
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSecret (returnFrame returned)
open ShrincsRelocatedReads
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def offset : Word := 6128

theorem low_expr : returnFrame.res.st.regs.get .x10 =
    relocate (offset) ShrincsLegacyKeygenHashReturn.lowExpr.res := by
  shrincs_kernel_rfl

theorem high_expr : returnFrame.res.st.regs.get .x11 =
    relocate (offset) ShrincsLegacyKeygenHashReturn.highExpr.res := by
  shrincs_kernel_rfl

theorem low_value (s : MachineState) :
    (returnFrame.res.toState s).getReg .x10 = s.getMem (BitVec.ofNat 64 (16775448)) := by
  rw [Result.toState_getReg, low_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.lowExpr.res.eval (shifted s (offset)) =
      (shifted s (offset)).getMem 16769320#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset))) ShrincsLegacyKeygenHashReturn.lowExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.low_result (shifted s (offset)))
  refine h.trans ?_
  change s.getMem (16769320#64 + offset) = s.getMem (BitVec.ofNat 64 (16775448))
  rfl

theorem high_value (s : MachineState) :
    (returnFrame.res.toState s).getReg .x11 = s.getMem (BitVec.ofNat 64 (16775456)) := by
  rw [Result.toState_getReg, high_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.highExpr.res.eval (shifted s (offset)) =
      (shifted s (offset)).getMem 16769328#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset))) ShrincsLegacyKeygenHashReturn.highExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.high_result (shifted s (offset)))
  refine h.trans ?_
  change s.getMem (16769328#64 + offset) = s.getMem (BitVec.ofNat 64 (16775456))
  rfl

theorem hash_word_at (s : MachineState) (a : BitVec 256) (i : Fin 2)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (16775448)) :
    (writeHash s a).getMem (BitVec.ofNat 64 (16775448+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases i <;>
    norm_num [MachineState.getMem, MachineState.setMem] <;>
    simp (disch := decide) only [if_pos, if_neg]

theorem returned_node (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (16775448)) :
    (returnFrame.res.toState (writeHash s a)).getReg .x11 ++
      (returnFrame.res.toState (writeHash s a)).getReg .x10 = a.extractLsb' 0 128 := by
  have h0 := (low_value (writeHash s a)).trans (hash_word_at s a ⟨0, by decide⟩ hout)
  have h1 : (returnFrame.res.toState (writeHash s a)).getReg .x11 = a.extractLsb' 64 64 := by
    have ha : 16775448+8 = 16775456 := by decide
    have h := hash_word_at s a ⟨1, by decide⟩ hout
    simp only [Nat.mul_one, ha] at h
    exact (high_value (writeHash s a)).trans h
  exact (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0).trans
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide))

theorem node (s : MachineState) (a : BitVec 256) :
    (returned s a).getReg .x11 ++ (returned s a).getReg .x10 = a.extractLsb' 0 128 :=
  returned_node (ShrincsSignForsSecret.frame.res.toState s) a rfl
end ShrincsGolfCandidate.ShrincsSignForsSelectedValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsSelectedValues.node
