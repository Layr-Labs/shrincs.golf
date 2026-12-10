import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.IfaceHt

/-! # Lane V2: `ht_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_ht_verify CODE_run_chain CODE_hash_merge_m CODE_hout_nodem CODE_hout_node_c1 CODE_unrank_wots
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `ht_verify` computes layers 0 to 3 and tries `b ∈ [0, 1, 2]` for layer 3's top sibling against `pk`. -/
theorem htVerify_spec (s : MachineState) (pk : PublicKey) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (msg : Node × Node)
    (hpc : s.pc = VF_PC_ht_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x2000#64) (hp : Encodable p) (hcarry : carry < HMSG_T)
    (htop : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX)
    (hpk : PkInMem s pk) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s (layersTopM pk gd.pos p carry msg) 118500 (fun t ok c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x19c0), (0x3900, 0x3bd0), stk s 208] ∧
      Cost c 116000 1740 ∧
      match ok with
      | false => t.getReg .x10 = 0#64
      | true => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = pk.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = pk.extractLsb' 64 64) :=
  HtVer.run_spec ⟨hp, hcarry, hpk, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi, hgp, htp⟩ hpc hL hR

/-- The interface that the main program uses. -/
theorem htVerify_iface : HtTopSpecGp := htVerify_spec

end ShrincsGolfCandidate.S2769.Machine
