import ShrincsGolfCandidate.ShrincsSignForsLeafQuery
/-! Address and payload words passed to the public signing FORS leaf hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsLeafQuery (inputMem calledView)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def offset (depth : Fin 13) : Word := BitVec.ofNat 64 (stack depth) - 16775920
shrincs_expr word0 := inputMem 0 16770616#64
shrincs_expr word1 := inputMem 0 16770624#64
shrincs_expr word2 := inputMem 0 16770632#64
shrincs_expr word3 := inputMem 0 16770640#64
shrincs_expr low := inputMem 0 16770600#64
shrincs_expr high := inputMem 0 16770608#64

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

def payloadExpr (i : Fin 2) : E := if i.val = 0 then low.res else high.res

theorem address_read (depth : Fin 13) (i : Fin 4) :
    inputMem depth (BitVec.ofNat 64 (16770616+8*i.val)) =
      ShrincsRelocatedReads.relocate (offset depth) (addressExpr i) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 13) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770616+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have hv := ShrincsRvRebind.view_mem (ShrincsSignForsLeafCall.callHash depth).st.regs.get
    (inputMem depth) s (BitVec.ofNat 64 (16770616+8*i.val))
  have h := congrArg (fun e : E => e.eval s) (address_read depth i)
  exact hv.trans (h.trans (ShrincsRelocatedReads.relocate_eval
    (addressExpr i) s (offset depth) (by fin_cases i <;> rfl)))

theorem payload_read (depth : Fin 13) (i : Fin 2) :
    inputMem depth (BitVec.ofNat 64 (16770600+8*i.val)) =
      ShrincsRelocatedReads.relocate (offset depth) (payloadExpr i) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem payload_word (depth : Fin 13) (s : MachineState) (i : Fin 2) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770600+8*i.val)) =
      (payloadExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have hv := ShrincsRvRebind.view_mem (ShrincsSignForsLeafCall.callHash depth).st.regs.get
    (inputMem depth) s (BitVec.ofNat 64 (16770600+8*i.val))
  have h := congrArg (fun e : E => e.eval s) (payload_read depth i)
  exact hv.trans (h.trans (ShrincsRelocatedReads.relocate_eval
    (payloadExpr i) s (offset depth) (by fin_cases i <;> rfl)))

end ShrincsGolfCandidate.ShrincsSignForsLeafWords
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafWords.payload_word
