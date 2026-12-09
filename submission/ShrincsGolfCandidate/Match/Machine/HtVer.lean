import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.Iface

/-! # Lane V2: `ht_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `ht_verify` computes layers 0 to 3 and tries `b ∈ [0, 1, 2]` for layer 3's top sibling against `pk`. It ends at the accepting
exit of `vf_start` when one of them gives `pk`, at its failing exit otherwise. The stack pointer is not restored: nothing reads it. -/
theorem htVerify_spec (s : MachineState) (pk : PublicKey) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (msg : Node × Node)
    (hpc : s.pc = VF_PC_ht_verify) (hp : Encodable p) (hcarry : carry < HMSG_T)
    (htop : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX)
    (hpk : PkInMem s pk) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s (layersTopM pk gd.pos p carry msg) 118500 (fun t ok c =>
      Cost c 117000 1740 ∧
      match ok with
      | false => t.pc = 0x1108#64
      | true => t.pc = 0x10fc#64) :=
  HtVer.run_spec ⟨hp, hcarry, hpk, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi⟩ hpc hL hR

/-- The interface that the main program uses. -/
theorem htVerify_iface : HtTopSpec := htVerify_spec

end ShrincsGolfCandidate.S2769.Machine
