import ShrincsGolfCandidate.ShrincsSignWotsChecksumDigits
import ShrincsGolfCandidate.ShrincsWotsDigitRefinement
/-! The signer's 35 message and checksum digits select the reference chain lengths. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsDigitValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def message (s : MachineState) : Bytes 16 := s.getMem 16776152#64 ++ s.getMem 16776160#64

private def view (s : MachineState) : MachineState :=
  (s.setReg .x10 (s.getMem 16776160#64)).setReg .x11 (s.getMem 16776152#64)

private theorem reg (s : MachineState) :
    (ShrincsSignWotsChecksumState.beforeDigits.res.toState s).getReg .x10 =
    (ShrincsWotsChecksumState.beforeDigits.res.toState (view s)).getReg .x12 := by
  apply BitVec.eq_of_toNat_eq
  rw [ShrincsSignWotsChecksumState.register_nat, ShrincsWotsChecksumState.register_nat]
  rfl

private theorem checksum (s : MachineState) (i : Fin 3) :
    ShrincsSignWotsChecksumDigits.checksumDigit s i = ShrincsWotsChecksumDigits.checksumDigit (view s) i := by
  unfold ShrincsSignWotsChecksumDigits.checksumDigit ShrincsWotsChecksumDigits.checksumDigit
  rw [reg]

theorem steps (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsDecode.prepare.res.toState s).getByte (BitVec.ofNat 64 (16776424+i.val))).toNat =
      SLHDSA.chainStepsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)) i.val := by
  refine Eq.trans ?_ (ShrincsWotsDigitRefinement.steps (view s) i)
  apply congrArg BitVec.toNat
  by_cases hi : i.val < 32
  · exact (ShrincsSignWotsMessageDigits.message_digit s ⟨i.val,hi⟩).trans
      (ShrincsWotsMessageDigits.message_digit (view s) ⟨i.val,hi⟩).symm
  · let j : Fin 3 := ⟨i.val-32,by have := i.isLt; omega⟩
    rw [show 16776424+i.val = 16776456+j.val by dsimp [j]; omega,
      show 16776344+i.val = 16776376+j.val by dsimp [j]; omega,
      ShrincsSignWotsChecksumDigits.checksum_digit, ShrincsWotsChecksumDigits.checksum_digit]
    exact checksum s j
end ShrincsGolfCandidate.ShrincsSignWotsDigitValues
#print axioms ShrincsGolfCandidate.ShrincsSignWotsDigitValues.steps
