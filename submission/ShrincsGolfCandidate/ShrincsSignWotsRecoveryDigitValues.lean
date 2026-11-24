import ShrincsGolfCandidate.ShrincsSignWotsDigitValues
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChecksumDigits
/-! The generation and recovery decoders extract identical chain lengths from the incoming 16 bytes. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryDigitValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignWotsDigitValues (message)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem reg (s : MachineState) : (ShrincsSignWotsRecoveryChecksumState.beforeDigits.res.toState s).getReg .x10 =
    (ShrincsSignWotsChecksumState.beforeDigits.res.toState s).getReg .x10 := by
  apply BitVec.eq_of_toNat_eq
  rw [ShrincsSignWotsRecoveryChecksumState.register_nat,ShrincsSignWotsChecksumState.register_nat]
  rfl

private theorem checksum (s : MachineState) (i : Fin 3) : ShrincsSignWotsRecoveryChecksumDigits.checksumDigit s i =
    ShrincsSignWotsChecksumDigits.checksumDigit s i := by
  unfold ShrincsSignWotsRecoveryChecksumDigits.checksumDigit ShrincsSignWotsChecksumDigits.checksumDigit
  rw [reg]

theorem steps (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryDecode.prepare.res.toState s).getByte (BitVec.ofNat 64 (16776344+i.val))).toNat =
      SLHDSA.chainStepsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)) i.val := by
  refine Eq.trans ?_ (ShrincsSignWotsDigitValues.steps s i)
  apply congrArg BitVec.toNat
  by_cases hi : i.val < 32
  · exact (ShrincsSignWotsRecoveryMessageDigits.message_digit s ⟨i.val,hi⟩).trans (ShrincsSignWotsMessageDigits.message_digit s ⟨i.val,hi⟩).symm
  · let j : Fin 3 := ⟨i.val-32,by have := i.isLt; omega⟩
    rw [show 16776344+i.val = 16776376+j.val by dsimp [j]; omega,show 16776424+i.val = 16776456+j.val by dsimp [j]; omega,
      ShrincsSignWotsRecoveryChecksumDigits.checksum_digit,ShrincsSignWotsChecksumDigits.checksum_digit]
    exact checksum s j
end ShrincsGolfCandidate.ShrincsSignWotsRecoveryDigitValues
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryDigitValues.steps
