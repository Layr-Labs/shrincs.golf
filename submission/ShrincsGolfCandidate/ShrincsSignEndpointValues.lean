import ShrincsGolfCandidate.ShrincsSignEndpoint

/-! The signing endpoint stores write the exact two returned node words. -/
namespace ShrincsGolfCandidate.ShrincsSignEndpointValues
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignEndpoint (storeEndpoint)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def storedExpr (addr : E) (r : Reg) : E :=
  E.bin (.st .b 7) (E.bin (.st .b 6) (E.bin (.st .b 5) (E.bin (.st .b 4) (E.bin (.st .b 3) (E.bin (.st .b 2) (E.bin (.st .b 1) (E.bin (.st .b 0) (.ld addr) (.reg r)) (.bin .srl (.reg r) (.c 8))) (.bin .srl (.reg r) (.c 16))) (.bin .srl (.reg r) (.c 24))) (.bin .srl (.reg r) (.c 32))) (.bin .srl (.reg r) (.c 40))) (.bin .srl (.reg r) (.c 48))) (.bin .srl (.reg r) (.c 56))

theorem storedExpr_eval (s : MachineState) (addr : E) (r : Reg) :
    (storedExpr addr r).eval s = s.getReg r := by
  norm_num [storedExpr, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

theorem read_low : readMem {} ⟨some (.reg .x12),0⟩ storeEndpoint.res.st.mem =
    some (storedExpr (.reg .x12) .x10, []) := by rfl

theorem read_high : readMem {} ⟨some (.reg .x12),8⟩ storeEndpoint.res.st.mem =
    some (storedExpr (.bin .add (.reg .x12) (.c 8)) .x11, []) := by rfl

theorem stored_low (s : MachineState) :
    (storeEndpoint.res.toState s).getMem (s.getReg .x12) = s.getReg .x10 := by
  have h := Result.toState_getMem_of_read storeEndpoint.res s read_low (by simp [Oblig.all])
  change (storeEndpoint.res.toState s).getMem (s.getReg .x12+0#64) =
    (storedExpr (.reg .x12) .x10).eval s at h
  simpa only [BitVec.add_zero, storedExpr_eval] using h

theorem stored_high (s : MachineState) :
    (storeEndpoint.res.toState s).getMem (s.getReg .x12+8) = s.getReg .x11 := by
  have h := Result.toState_getMem_of_read storeEndpoint.res s read_high (by simp [Oblig.all])
  change (storeEndpoint.res.toState s).getMem (s.getReg .x12+8) =
    (storedExpr (.bin .add (.reg .x12) (.c 8)) .x11).eval s at h
  exact h.trans (storedExpr_eval s _ .x11)

end ShrincsGolfCandidate.ShrincsSignEndpointValues
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointValues.stored_low
#print axioms ShrincsGolfCandidate.ShrincsSignEndpointValues.stored_high
