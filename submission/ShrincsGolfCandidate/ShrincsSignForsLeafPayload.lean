import ShrincsGolfCandidate.ShrincsSignForsLeafWords
import ShrincsGolfCandidate.ShrincsSignForsReturnValues
/-! The public FORS leaf hash consumes the preceding secret PRF's returned node. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafPayload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsLeafQuery (calledView)
open ShrincsSignForsLeafWords (offset low high payloadExpr payload_word)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem low_expr : low.res = (ShrincsSignForsLeaf.returnFrame 0).st.regs.get .x10 := by shrincs_kernel_rfl
theorem high_expr : high.res = (ShrincsSignForsLeaf.returnFrame 0).st.regs.get .x11 := by shrincs_kernel_rfl

theorem low_eval (s : MachineState) : low.res.eval s = s.getMem 16775240#64 :=
  (congrArg (fun e : E => e.eval s) low_expr).trans (ShrincsSignForsReturnValues.low_value 0 s)
theorem high_eval (s : MachineState) : high.res.eval s = s.getMem 16775248#64 :=
  (congrArg (fun e : E => e.eval s) high_expr).trans (ShrincsSignForsReturnValues.high_value 0 s)

theorem shifted_low (depth : Fin 13) (s : MachineState) :
    (ShrincsRelocatedReads.shifted s (offset depth)).getMem 16775240#64 =
      s.getMem (BitVec.ofNat 64 (stack depth-680)) := by
  change s.getMem (16775240#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-680))
  apply congrArg s.getMem
  fin_cases depth <;> decide

theorem shifted_high (depth : Fin 13) (s : MachineState) :
    (ShrincsRelocatedReads.shifted s (offset depth)).getMem 16775248#64 =
      s.getMem (BitVec.ofNat 64 (stack depth-672)) := by
  change s.getMem (16775248#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-672))
  apply congrArg s.getMem
  fin_cases depth <;> decide

theorem low_value (depth : Fin 13) (s : MachineState) :
    (calledView depth s).getMem 16770600#64 = s.getMem (BitVec.ofNat 64 (stack depth-680)) := by
  have hw := payload_word depth s (⟨0,by decide⟩ : Fin 2)
  change (calledView depth s).getMem 16770600#64 = low.res.eval (ShrincsRelocatedReads.shifted s (offset depth)) at hw
  exact hw.trans ((low_eval (ShrincsRelocatedReads.shifted s (offset depth))).trans (shifted_low depth s))

theorem high_value (depth : Fin 13) (s : MachineState) :
    (calledView depth s).getMem 16770608#64 = s.getMem (BitVec.ofNat 64 (stack depth-672)) := by
  have hw := payload_word depth s (⟨1,by decide⟩ : Fin 2)
  change (calledView depth s).getMem 16770608#64 = high.res.eval (ShrincsRelocatedReads.shifted s (offset depth)) at hw
  exact hw.trans ((high_eval (ShrincsRelocatedReads.shifted s (offset depth))).trans (shifted_high depth s))

theorem payload (depth : Fin 13) (s : MachineState) :
    (calledView depth s).getMem 16770608#64 ++ (calledView depth s).getMem 16770600#64 =
      s.getMem (BitVec.ofNat 64 (stack depth-672)) ++ s.getMem (BitVec.ofNat 64 (stack depth-680)) :=
  congrArg₂ (fun hi lo : Word => hi ++ lo) (high_value depth s) (low_value depth s)

theorem after_first (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (calledView depth (ShrincsSignForsLeaf.afterFirst hash depth s)).getMem 16770608#64 ++
      (calledView depth (ShrincsSignForsLeaf.afterFirst hash depth s)).getMem 16770600#64 =
      (ShrincsSignForsLeaf.firstAnswer hash depth s).extractLsb' 0 128 := by
  have hout : ((ShrincsSignForsLeaf.secretFrame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  have h0 := ShrincsSignForsReturnValues.hash_word_at depth
    ((ShrincsSignForsLeaf.secretFrame depth).toState s) (ShrincsSignForsLeaf.firstAnswer hash depth s)
    (⟨0,by decide⟩ : Fin 2) hout
  have h1 := ShrincsSignForsReturnValues.hash_word_at depth
    ((ShrincsSignForsLeaf.secretFrame depth).toState s) (ShrincsSignForsLeaf.firstAnswer hash depth s)
    (⟨1,by decide⟩ : Fin 2) hout
  have ha : stack depth-680+8 = stack depth-672 := by fin_cases depth <;> decide
  simp only [Nat.mul_one, ha] at h1
  have h := (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0).trans
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide))
  exact (payload depth _).trans h

end ShrincsGolfCandidate.ShrincsSignForsLeafPayload
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafPayload.after_first
