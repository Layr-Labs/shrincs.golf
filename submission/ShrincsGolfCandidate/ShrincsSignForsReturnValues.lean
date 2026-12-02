import ShrincsGolfCandidate.ShrincsSignForsPair
import ShrincsGolfCandidate.ShrincsLegacyKeygenHashReturn
import ShrincsGolfCandidate.ShrincsRelocatedReads

/-! The signing FORS hash helper returns the low 128 bits of its oracle answer. -/
namespace ShrincsGolfCandidate.ShrincsSignForsReturnValues
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack returnFrame)
open ShrincsRelocatedReads
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def offset (depth : Fin 13) : Word := BitVec.ofNat 64 (stack depth) - 16770000

theorem low_expr (depth : Fin 13) : (returnFrame depth).st.regs.get .x10 =
    relocate (offset depth) ShrincsLegacyKeygenHashReturn.lowExpr.res := by
  fin_cases depth <;> shrincs_kernel_rfl

theorem high_expr (depth : Fin 13) : (returnFrame depth).st.regs.get .x11 =
    relocate (offset depth) ShrincsLegacyKeygenHashReturn.highExpr.res := by
  fin_cases depth <;> shrincs_kernel_rfl

theorem low_value (depth : Fin 13) (s : MachineState) :
    ((returnFrame depth).toState s).getReg .x10 = s.getMem (BitVec.ofNat 64 (stack depth-680)) := by
  rw [Result.toState_getReg, low_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.lowExpr.res.eval (shifted s (offset depth)) =
      (shifted s (offset depth)).getMem 16769320#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset depth))) ShrincsLegacyKeygenHashReturn.lowExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.low_result (shifted s (offset depth)))
  refine h.trans ?_
  change s.getMem (16769320#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-680))
  congr 1
  fin_cases depth <;> rfl

theorem high_value (depth : Fin 13) (s : MachineState) :
    ((returnFrame depth).toState s).getReg .x11 = s.getMem (BitVec.ofNat 64 (stack depth-672)) := by
  rw [Result.toState_getReg, high_expr, relocate_eval _ _ _ (by rfl)]
  have h : ShrincsLegacyKeygenHashReturn.highExpr.res.eval (shifted s (offset depth)) =
      (shifted s (offset depth)).getMem 16769328#64 := by
    have he := congrArg (fun e : E => e.eval (shifted s (offset depth))) ShrincsLegacyKeygenHashReturn.highExpr
    exact he.symm.trans (ShrincsLegacyKeygenHashReturn.high_result (shifted s (offset depth)))
  refine h.trans ?_
  change s.getMem (16769328#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-672))
  congr 1
  fin_cases depth <;> rfl

theorem hash_word_at (depth : Fin 13) (s : MachineState) (a : BitVec 256) (i : Fin 2)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem (BitVec.ofNat 64 (stack depth-680+8*i.val)) =
      a.extractLsb' (64*i.val) 64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  fin_cases depth <;> fin_cases i <;>
    norm_num only [stack, Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] <;>
    norm_num [MachineState.getMem, MachineState.setMem] <;>
    simp (disch := decide) only [if_pos, if_neg]

theorem returned_node (depth : Fin 13) (s : MachineState) (a : BitVec 256)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    ((returnFrame depth).toState (writeHash s a)).getReg .x11 ++
      ((returnFrame depth).toState (writeHash s a)).getReg .x10 = a.extractLsb' 0 128 := by
  have h0 := (low_value depth (writeHash s a)).trans (hash_word_at depth s a ⟨0, by decide⟩ hout)
  have h1 : ((returnFrame depth).toState (writeHash s a)).getReg .x11 = a.extractLsb' 64 64 := by
    have ha : stack depth-680+8 = stack depth-672 := by fin_cases depth <;> decide
    have h := hash_word_at depth s a ⟨1, by decide⟩ hout
    simp only [Nat.mul_one, ha] at h
    exact (high_value depth (writeHash s a)).trans h
  exact (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0).trans
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide))

theorem epilogue_node (s : MachineState) :
    (ShrincsSignForsLeaf.epilogue.res.toState s).getReg .x11 ++
      (ShrincsSignForsLeaf.epilogue.res.toState s).getReg .x10 = s.getReg .x11 ++ s.getReg .x10 := rfl

theorem leaf_node (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (ShrincsSignForsLeaf.result hash depth s).getReg .x11 ++
      (ShrincsSignForsLeaf.result hash depth s).getReg .x10 =
      (ShrincsSignForsLeaf.secondAnswer hash depth s).extractLsb' 0 128 := by
  have hr := returned_node depth
    ((ShrincsSignForsLeaf.leafFrame depth).toState (ShrincsSignForsLeaf.afterFirst hash depth s))
    (ShrincsSignForsLeaf.secondAnswer hash depth s) (by fin_cases depth <;> rfl)
  exact (epilogue_node (ShrincsSignForsLeaf.finishHelper hash depth s)).trans hr

theorem pair_node (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (ShrincsSignForsPair.result hash depth s).getReg .x11 ++
      (ShrincsSignForsPair.result hash depth s).getReg .x10 =
      (ShrincsSignForsPair.answer hash depth s).extractLsb' 0 128 := by
  have hr := returned_node depth ((ShrincsSignForsPair.frame depth).toState s)
    (ShrincsSignForsPair.answer hash depth s) (by fin_cases depth <;> rfl)
  exact (epilogue_node (ShrincsSignForsPair.returned hash depth s)).trans hr

end ShrincsGolfCandidate.ShrincsSignForsReturnValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsReturnValues.leaf_node
#print axioms ShrincsGolfCandidate.ShrincsSignForsReturnValues.pair_node
