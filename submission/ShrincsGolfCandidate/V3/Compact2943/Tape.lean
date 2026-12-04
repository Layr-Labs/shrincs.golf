import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.V3.Compact2943.Tape
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 RvCommon
theorem shift {image : Image} (answer : RvCommon.Tape) (off : Nat) {i s k c b q t}
    (p : Trace image (fun j => answer (off+j)) i s k c b q t) :
    Trace image answer (off+i) s k c b q t := by
  induction p with
  | empty => exact .empty _ _
  | ordinary step tail ih => exact .ordinary step ih
  | @hash i s u k c b q hf hs hv hb tail ih =>
    exact .hash hf hs hv hb (by simpa only [Nat.add_assoc] using ih)
end ShrincsGolfCandidate.V3.Compact2943.Tape
