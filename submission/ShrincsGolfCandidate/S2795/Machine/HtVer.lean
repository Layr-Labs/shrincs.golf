import ShrincsGolfCandidate.S2795.Machine.WotsDp
import ShrincsGolfCandidate.S2795.Machine.TreeLeaf
import ShrincsGolfCandidate.S2795.Machine.HtVerRun

/-! # Lane V2: `ht_verify` -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem htVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (authTop : Node) (msg : Node × Node)
    (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hat : NodeAt s ADDR_AUTH_TOP authTop)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 112000 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), stk s 208] ∧ Cost c 110000 1740 ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) := by
  exact HtVer.run_spec ⟨hp, hro, hsig, hgd, hat, hdp, hsp.1, hsp.2.1, hhi⟩ hpc hL hR

end ShrincsGolfCandidate.S2795.Machine.Specs
