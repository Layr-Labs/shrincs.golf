import ShrincsGolfCandidate.ShrincsSignSecretReturn
import ShrincsGolfCandidate.ShrincsSignCompressHelper

/-! The signing WOTS compression helper returns the low128 bits of its answer. -/
namespace ShrincsGolfCandidate.ShrincsSignCompressValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignCompressHelper (stack returnNode afterHash returned)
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
  ShrincsSignSecretReturn.hash_word_at depth ((ShrincsSignCompressHelper.frame depth).toState s) a i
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

end ShrincsGolfCandidate.ShrincsSignCompressValues
#print axioms ShrincsGolfCandidate.ShrincsSignCompressValues.node
