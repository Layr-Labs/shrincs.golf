import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.PackEnd

/-! # Lane S4: `pack_sig` (sign) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem packSig_spec (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2872), (0x1800, 0x1fa0), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p :=
  PackSig.packSig s hpc p hp hro hsig hsp hhi

end ShrincsGolfCandidate.S2795.Machine.Specs
