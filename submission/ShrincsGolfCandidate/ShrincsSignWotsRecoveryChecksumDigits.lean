import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumState

/-! The three checksum digits stored by the compiled WOTS decoder. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryDecode ShrincsSignWotsRecoveryChecksumState
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

shrincs_expr finalWord := ((readMem {} ⟨none, 16776376⟩ prepare.res.st.mem).getD (.c 0, [])).1

theorem stored_word (s : MachineState) :
    (prepare.res.toState s).getMem 16776376#64 = finalWord.res.eval s := by
  have hr : readMem {} ⟨none, 16776376⟩ prepare.res.st.mem = some (finalWord.res, []) :=
    congrArg (fun e => some (e, ([] : List Oblig))) finalWord
  exact Result.toState_getMem_of_read prepare.res s hr (by simp [Oblig.all])

def checksumDigit (s : MachineState) (i : Fin 3) : BitVec 8 :=
  let c := (beforeDigits.res.toState s).getReg .x10
  if i.val = 0 then (c >>> 8).setWidth 8
  else if i.val = 1 then (c.extractLsb' 4 4).setWidth 8
  else (c.extractLsb' 0 4).setWidth 8

private theorem byte_address (s : MachineState) (i : Fin 3) :
    s.getByte (BitVec.ofNat 64 (16776376+i.val)) = extractByte (s.getMem 16776376#64) i.val := by
  fin_cases i <;> rfl

private theorem shift_add30 (x : Word) :
    (x <<< 56) + 2161727821137838080#64 = (x+30#64) <<< 56 :=
  (BitVec.shiftLeft_add_distrib (x := x) (y := 30#64) (n := 56)).symm

theorem checksum_digit (s : MachineState) (i : Fin 3) :
    (prepare.res.toState s).getByte (BitVec.ofNat 64 (16776376+i.val)) = checksumDigit s i := by
  rw [byte_address, stored_word]
  have hc : (beforeDigits.res.toState s).getReg .x10 = checksumExpr.res.eval s :=
    congrArg (fun e => e.eval s) checksumExpr
  simp only [checksumDigit, hc]
  fin_cases i <;>
    norm_num [finalWord.res, checksumExpr.res, E.eval, BinOp.eval, UnOp.eval,
      wordResult, LoadKind.fromWord, StoreKind.merge, alignToDword, byteOffset,
      extractByte, replaceByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp
  all_goals
    rw [shift_add30]
    simp only [BitVec.getElem_shiftLeft]
    norm_num

theorem checksum_digit_bound (s : MachineState) (i : Fin 3) :
    ((prepare.res.toState s).getByte (BitVec.ofNat 64 (16776376+i.val))).toNat ≤ 15 := by
  rw [checksum_digit]
  have hb := register_bound s
  fin_cases i <;>
    norm_num only [checksumDigit, BitVec.toNat_setWidth, BitVec.extractLsb',
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, if_true, if_false, BitVec.toNat_ofNat] <;> omega

theorem all_digits_bound (s : MachineState) (i : Fin 35) :
    ((prepare.res.toState s).getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15 := by
  by_cases hi : i.val < 32
  · have hd := ShrincsSignWotsRecoveryMessageDigits.message_digit s ⟨i.val, hi⟩
    rw [hd]
    simp only [ShrincsSignWotsRecoveryMessageDigits.digit, BitVec.toNat_setWidth,
      BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  · have hj : i.val-32 < 3 := by have h := i.isLt; omega
    have hd := checksum_digit_bound s ⟨i.val-32, hj⟩
    simpa only [show 16776376+(i.val-32) = 16776344+i.val by omega] using hd

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumDigits
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumDigits.checksum_digit

#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumDigits.all_digits_bound
