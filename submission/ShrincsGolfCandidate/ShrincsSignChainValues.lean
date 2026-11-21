import ShrincsGolfCandidate.ShrincsSignSecretReturn
import ShrincsGolfCandidate.ShrincsSignChainContext
import ShrincsGolfCandidate.ShrincsSignChainStep

/-! Values returned by signing chain hashes and stored for the next step. -/
namespace ShrincsGolfCandidate.ShrincsSignChainValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack returnNode afterHash returned)
open ShrincsSignChainContext (value)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem low_value (depth : Fin 10) (s : MachineState) :
    ((returnNode depth).toState s).getReg .x10 = s.getMem (BitVec.ofNat 64 (stack depth-680)) := by
  have he : (returnNode depth).st.regs.get .x10 =
      (ShrincsSignSecretHelper.returnNode depth).st.regs.get .x10 := by
    fin_cases depth <;> shrincs_kernel_rfl
  exact (congrArg (fun e : E => e.eval s) he).trans (ShrincsSignSecretReturn.low_value depth s)

theorem high_value (depth : Fin 10) (s : MachineState) :
    ((returnNode depth).toState s).getReg .x11 = s.getMem (BitVec.ofNat 64 (stack depth-672)) := by
  have he : (returnNode depth).st.regs.get .x11 =
      (ShrincsSignSecretHelper.returnNode depth).st.regs.get .x11 := by
    fin_cases depth <;> shrincs_kernel_rfl
  exact (congrArg (fun e : E => e.eval s) he).trans (ShrincsSignSecretReturn.high_value depth s)

theorem hash_word (depth : Fin 10) (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (afterHash depth s a).getMem (BitVec.ofNat 64 (stack depth-680+8*i.val)) =
      a.extractLsb' (64*i.val) 64 :=
  ShrincsSignSecretReturn.hash_word_at depth ((ShrincsSignChainHelper.frame depth).toState s) a i
    (by fin_cases depth <;> rfl)

theorem node (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (returned depth s a).getReg .x11 ++ (returned depth s a).getReg .x10 =
      a.extractLsb' 0 128 := by
  have h0 := (low_value depth (afterHash depth s a)).trans (hash_word depth s a ⟨0, by decide⟩)
  have h1 : (returned depth s a).getReg .x11 = a.extractLsb' 64 64 := by
    have ha : stack depth-680+8 = stack depth-672 := by fin_cases depth <;> decide
    have h := hash_word depth s a ⟨1, by decide⟩
    simp only [Nat.mul_one, ha] at h
    exact (high_value depth (afterHash depth s a)).trans h
  exact (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0).trans
    (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide))

theorem advance_low (s : MachineState) :
    (ShrincsSignChainStep.advance.res.toState s).getMem (s.getReg .x2+592) = s.getReg .x10 := by
  have hr : readMem {} ⟨some (.reg .x2),592⟩ ShrincsSignChainStep.advance.res.st.mem =
      some (.reg .x10, []) := rfl
  exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])

theorem advance_high (s : MachineState) :
    (ShrincsSignChainStep.advance.res.toState s).getMem (s.getReg .x2+600) = s.getReg .x11 := by
  have hr : readMem {} ⟨some (.reg .x2),600⟩ ShrincsSignChainStep.advance.res.st.mem =
      some (.reg .x11, []) := rfl
  exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])

theorem advance_node (depth : Fin 10) (s : MachineState)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    value depth (ShrincsSignChainStep.advance.res.toState s) = s.getReg .x11 ++ s.getReg .x10 := by
  have ha (n : Nat) : s.getReg .x2 + BitVec.ofNat 64 n = BitVec.ofNat 64 (stack depth+n) := by
    rw [hsp, BitVec.ofNat_add]
  have h0 := advance_low s
  have h1 := advance_high s
  change (ShrincsSignChainStep.advance.res.toState s).getMem (s.getReg .x2+592#64) = s.getReg .x10 at h0
  change (ShrincsSignChainStep.advance.res.toState s).getMem (s.getReg .x2+600#64) = s.getReg .x11 at h1
  rw [ha 592] at h0
  rw [ha 600] at h1
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0

theorem next_value (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    value depth (ShrincsSignChainStep.next depth s a) = a.extractLsb' 0 128 :=
  (advance_node depth (ShrincsSignChainCall.returned depth s a)
    (ShrincsSignChainHelper.returned_stack depth _ a)).trans
    (node depth ((ShrincsSignChainCall.callHash depth).toState s) a)

end ShrincsGolfCandidate.ShrincsSignChainValues
#print axioms ShrincsGolfCandidate.ShrincsSignChainValues.next_value
