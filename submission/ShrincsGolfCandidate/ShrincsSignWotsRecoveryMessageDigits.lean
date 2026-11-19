import ShrincsGolfCandidate.ShrincsSignWotsRecoveryDecode

/-! The 32 message digits used by the compiled WOTS recovery. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryMessageDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryDecode
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

shrincs_expr word0 := ((readMem {} ⟨none, 16776344⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr word1 := ((readMem {} ⟨none, 16776352⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr word2 := ((readMem {} ⟨none, 16776360⟩ prepare.res.st.mem).getD (.c 0, [])).1
shrincs_expr word3 := ((readMem {} ⟨none, 16776368⟩ prepare.res.st.mem).getD (.c 0, [])).1

def expr (i : Fin 4) : E :=
  match i.val with | 0 => word0.res | 1 => word1.res | 2 => word2.res | _ => word3.res

private theorem read_word (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (16776344+8*i.val)⟩ prepare.res.st.mem = some (expr i, []) := by
  fin_cases i <;> first
    | exact congrArg (fun e => some (e, ([] : List Oblig))) word0
    | exact congrArg (fun e => some (e, ([] : List Oblig))) word1
    | exact congrArg (fun e => some (e, ([] : List Oblig))) word2
    | exact congrArg (fun e => some (e, ([] : List Oblig))) word3

theorem output_word (s : MachineState) (i : Fin 4) :
    (prepare.res.toState s).getMem (BitVec.ofNat 64 (16776344+8*i.val)) = (expr i).eval s :=
  Result.toState_getMem_of_read prepare.res s (read_word i) (by simp [Oblig.all])

def digit (s : MachineState) (i : Fin 32) : BitVec 8 :=
  (((s.getMem 16776152#64 ++ s.getMem 16776160#64).extractLsb'
    (8*(i.val/2) + if i.val%2 = 0 then 4 else 0) 4).setWidth 8)

private theorem byte_address (s : MachineState) (i : Fin 32) :
    s.getByte (BitVec.ofNat 64 (16776344+i.val)) =
      extractByte (s.getMem (BitVec.ofNat 64 (16776344+8*(i.val/8)))) (i.val%8) := by
  fin_cases i <;> rfl

theorem message_digit (s : MachineState) (i : Fin 32) :
    (prepare.res.toState s).getByte (BitVec.ofNat 64 (16776344+i.val)) = digit s i := by
  rw [byte_address]
  have hi : i.val/8 < 4 := by have hh := i.isLt; omega
  rw [output_word s ⟨i.val/8, hi⟩]
  fin_cases i <;>
    norm_num [expr, word0.res, word1.res, word2.res, word3.res, digit,
      E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge, LoadKind.fromWord,
      alignToDword, byteOffset, extractByte, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryMessageDigits
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryMessageDigits.message_digit
