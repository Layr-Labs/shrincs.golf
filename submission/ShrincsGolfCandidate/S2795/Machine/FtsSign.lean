import ShrincsGolfCandidate.S2795.Machine.FtsSignFin

/-! # Lane S2: `bgs_sign` -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsSign_spec (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (seed : BitVec 128) (gd : GoodDigest) (hro : RodataAt s) (hgd : DigestInMem s gd)
    (hseed : SkSeedInMem s seed) (hsp : StackOK s 224) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    SimRun signImage s (ftsSignM seed gd) 91000000 (fun t o c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1260), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.sh), (mnodeA 2, mnodeA 6), (0x4500, 0x4540),
        (0x5c200, 0x5c600), (0xa0000, 0xb0000), stk s 224] ∧
      NodeRegs t .x10 .x11 .x12 o.1.1 ∧ NodeRegs t .x13 .x14 .x15 o.1.2 ∧ NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1 ∧
      (∀ i < 46, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.1.getD i 0)) ∧
      (∀ k < gd.pos.uLog, NodeAt t (BitVec.ofNat 64 (mnodeA (if k < gd.pos.sh then k else 2 + (k - gd.pos.sh)))) (o.2.2.2.getD k 0)) ∧ Cost c 90000000 1000000) :=
  FtsSignP.bgsSign_fin s hpc seed gd hro hgd hseed hsp hhi

end ShrincsGolfCandidate.S2795.Machine.Specs
