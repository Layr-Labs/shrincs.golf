import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.PackEnd

/-! # Lane S4: `pack_sig` (sign) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `pack_sig` is the last call of sign: it ends at the halt of the main program, not through `ra`. -/
theorem packSig_spec (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ t.pc = SG_PC_sg_start + BitVec.ofNat 64 (4 * 185) ∧
      readBuffer t 80 S_BYTES = encodeSig p :=
  PackSig.packSig s hpc p hp hro hsig

end ShrincsGolfCandidate.S2795.Machine.Specs
