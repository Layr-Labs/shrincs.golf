import ShrincsGolfCandidate.ShrincsSignForsSiblingStore
import ShrincsGolfCandidate.ShrincsSignForsSecretStore
import ShrincsGolfCandidate.ShrincsRelocatedReads
/-! Exact signature words written by FORS secret and authentication-node stores. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def storedExpr (addr : Word) (r : Reg) : E := .bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.c addr)) (.reg r)) (.bin .srl (.reg r) (.c 8))) (.bin .srl (.reg r) (.c 16))) (.bin .srl (.reg r) (.c 24))) (.bin .srl (.reg r) (.c 32))) (.bin .srl (.reg r) (.c 40))) (.bin .srl (.reg r) (.c 48))) (.bin .srl (.reg r) (.c 56))

theorem storedExpr_eval (s : MachineState) (addr : Word) (r : Reg) :
    (storedExpr addr r).eval s = s.getReg r := by
  norm_num [storedExpr, E.eval, BinOp.eval, UnOp.eval, wordResult,
    StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset]
  try simp only [extractByte, replaceByte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

def valueReg (i : Fin 2) : Reg := if i.val = 0 then .x10 else .x11

theorem auth_read (tree : Fin 10) (height : Fin 13) (i : Fin 2) :
    readMem {} ⟨none, BitVec.ofNat 64 (256+224*tree.val+16*height.val+8*i.val)⟩
      (ShrincsSignForsSiblingStore.frame tree height).st.mem =
    some (storedExpr
      (BitVec.ofNat 64 (256+224*tree.val+16*height.val+8*i.val)) (valueReg i), []) := by
  fin_cases tree <;> fin_cases height <;> fin_cases i <;> shrincs_kernel_rfl

theorem auth_word (tree : Fin 10) (height : Fin 13) (s : MachineState) (i : Fin 2) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getMem
      (BitVec.ofNat 64 (256+224*tree.val+16*height.val+8*i.val)) = s.getReg (valueReg i) := by
  have h := Result.toState_getMem_of_read (ShrincsSignForsSiblingStore.frame tree height) s
    (auth_read tree height i) (by simp [Oblig.all])
  exact h.trans (storedExpr_eval s _ _)

theorem secret_read (tree : Fin 10) (i : Fin 2) :
    readMem {} ⟨none, BitVec.ofNat 64 (240+224*tree.val+8*i.val)⟩
      (ShrincsSignForsSecretStore.frame tree).st.mem =
    some (storedExpr
      (BitVec.ofNat 64 (240+224*tree.val+8*i.val)) (valueReg i), []) := by
  fin_cases tree <;> fin_cases i <;> shrincs_kernel_rfl

theorem secret_word (tree : Fin 10) (s : MachineState) (i : Fin 2) :
    ((ShrincsSignForsSecretStore.frame tree).toState s).getMem
      (BitVec.ofNat 64 (240+224*tree.val+8*i.val)) = s.getReg (valueReg i) := by
  have h := Result.toState_getMem_of_read (ShrincsSignForsSecretStore.frame tree) s
    (secret_read tree i) (by simp [Oblig.all])
  exact h.trans (storedExpr_eval s _ _)
end ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues.auth_word
#print axioms ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues.secret_word
