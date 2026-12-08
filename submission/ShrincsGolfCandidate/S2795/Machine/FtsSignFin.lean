import ShrincsGolfCandidate.S2795.Machine.FtsSignTop
import ShrincsGolfCandidate.S2795.Machine.FtsSignOwner

/-! # `bgs_sign`: the numbers -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

theorem sums : rF 12000 15 + 6000 ≤ 91000000 ∧ rK 15 + 6000 ≤ 90000000 ∧ rB ownB 15 + 128 ≤ 1000000 := by decide +kernel

/-- `bgs_sign` with the bounds of `bgsSign_spec`, from the sharp owner spec. -/
theorem bgsSign_fin (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (seed : BitVec 128) (gd : GoodDigest)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hsp : StackOK s 224) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    SimRun signImage s (ftsSignM seed gd) 91000000 (fun t o c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1260), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.sh), (mnodeA 2, mnodeA 6), (0x4500, 0x4540),
        (0x5c200, 0x5c600), (0xa0000, 0xb0000), stk s 224] ∧
      NodeRegs t .x10 .x11 .x12 o.1.1 ∧ NodeRegs t .x13 .x14 .x15 o.1.2 ∧ NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1 ∧
      (∀ i < 46, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.1.getD i 0)) ∧
      (∀ k < gd.pos.uLog, NodeAt t (BitVec.ofNat 64 (mnodeA (if k < gd.pos.sh then k else 2 + (k - gd.pos.sh)))) (o.2.2.2.getD k 0)) ∧ Cost c 90000000 1000000) :=
  (bgsSign_of ownerSharp s hpc seed gd hro hgd hseed hsp hhi).conseq sums.1 fun _ _ _ ⟨g1, g2, g3, g4, g5, g6, g7⟩ _ =>
    ⟨g1, g2, g3, g4, g5, g6, cost_mono g7 sums.2.1 sums.2.2⟩

end ShrincsGolfCandidate.S2795.Machine.FtsSignP
