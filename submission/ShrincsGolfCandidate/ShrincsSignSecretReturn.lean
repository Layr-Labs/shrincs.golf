import ShrincsGolfCandidate.ShrincsSignSecretHelper
import ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
import ShrincsGolfCandidate.ShrincsRelocatedReads

/-! Signing's secret helper returns the low 128 bits of its oracle answer. -/
namespace ShrincsGolfCandidate.ShrincsSignSecretReturn
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack returnNode afterHash returned)
open ShrincsRelocatedReads
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def offset (depth : Fin 10) : Word := BitVec.ofNat 64 (stack depth) - 16770000

theorem low_expr (depth : Fin 10) : (returnNode depth).st.regs.get .x10 =
    relocate (offset depth) ShrincsLegacyKeygenHashReturn.lowExpr.res := by
  fin_cases depth <;> shrincs_kernel_rfl

theorem high_expr (depth : Fin 10) : (returnNode depth).st.regs.get .x11 =
    relocate (offset depth) ShrincsLegacyKeygenHashReturn.highExpr.res := by
  fin_cases depth <;> shrincs_kernel_rfl

theorem low_value (depth : Fin 10) (s : MachineState) :
    ((returnNode depth).toState s).getReg .x10 = s.getMem (BitVec.ofNat 64 (stack depth-680)) := by
  rw [Result.toState_getReg, low_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.lowExpr.res.eval (shifted s (offset depth)) =
      (shifted s (offset depth)).getMem 16769320#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset depth))) ShrincsLegacyKeygenHashReturn.lowExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.low_result (shifted s (offset depth)))
  refine h.trans ?_
  change s.getMem (16769320#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-680))
  congr 1
  fin_cases depth <;> rfl

theorem high_value (depth : Fin 10) (s : MachineState) :
    ((returnNode depth).toState s).getReg .x11 = s.getMem (BitVec.ofNat 64 (stack depth-672)) := by
  rw [Result.toState_getReg, high_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.highExpr.res.eval (shifted s (offset depth)) =
      (shifted s (offset depth)).getMem 16769328#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset depth))) ShrincsLegacyKeygenHashReturn.highExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.high_result (shifted s (offset depth)))
  refine h.trans ?_
  change s.getMem (16769328#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-672))
  congr 1
  fin_cases depth <;> rfl

theorem hash_word_at (depth : Fin 10) (s : MachineState) (a : BitVec 256) (i : Fin 2)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem (BitVec.ofNat 64 (stack depth-680+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases depth <;> fin_cases i <;>
    norm_num only [stack, Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] <;>
    norm_num [MachineState.getMem, MachineState.setMem] <;>
    simp (disch := decide) only [if_pos, if_neg]

theorem hash_word (depth : Fin 10) (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash depth s a).getMem (BitVec.ofNat 64 (stack depth-680+8*i.val)) =
      a.extractLsb' (64*i.val) 64 :=
  hash_word_at depth ((ShrincsSignSecretHelper.frame depth).toState s) a i
    (by fin_cases depth <;> rfl)

theorem node (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x11 ++ (returned depth s a).getReg .x10 =
      a.extractLsb' 0 128 := by
  have h0 := (low_value depth (afterHash depth s a)).trans (hash_word depth s a ⟨0, by decide⟩)
  have h1 : (returned depth s a).getReg .x11 = a.extractLsb' 64 64 := by
    have ha : stack depth-680+8 = stack depth-672 := by
      fin_cases depth <;> decide
    have h := hash_word depth s a ⟨1, by decide⟩
    simp only [Nat.mul_one, ha] at h
    exact (high_value depth (afterHash depth s a)).trans h
  exact (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0).trans
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide))

end ShrincsGolfCandidate.ShrincsSignSecretReturn
#print axioms ShrincsGolfCandidate.ShrincsSignSecretReturn.node
