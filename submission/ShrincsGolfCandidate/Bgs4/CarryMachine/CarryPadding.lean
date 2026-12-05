import ShrincsGolfCandidate.Bgs4.CarryWire
import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.CarryMachine.CarryPadding
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem halfword (s : MachineState) :
    s.getHalfword 2970#64 = s.getByte 2971#64 ++ s.getByte 2970#64 := by
  change ((s.getMem 2968#64 >>> (16 : Nat)).truncate 16) =
    ((s.getMem 2968#64 >>> (24 : Nat)).truncate 8) ++
    ((s.getMem 2968#64 >>> (16 : Nat)).truncate 8)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,hi,decide_true,Bool.true_and]
  by_cases h : i < 8
  · simp [h,show 16+i < 64 by omega]
  · simp [h,show 16+i < 64 by omega,show i-8 < 8 by omega,
      show 24+(i-8) < 64 by omega,show 24+(i-8)=16+i by omega]

theorem sig_half (s : MachineState) (sig : CarryWire.Full)
    (h0 : s.getByte 2970#64 = sig.extractLsb' 23120 8)
    (h1 : s.getByte 2971#64 = sig.extractLsb' 23128 8) :
    s.getHalfword 2970#64 = CarryWire.carry sig := by
  rw [halfword,h0,h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [CarryWire.carry,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
    hi,decide_true,Bool.true_and]
  by_cases h : i < 8
  · simp [h]
  · simp [h,show i-8 < 8 by omega,show 23128+(i-8)=23120+i by omega]

end ShrincsGolfCandidate.Bgs4.CarryMachine.CarryPadding
