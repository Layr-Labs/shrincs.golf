import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.DigFields

/-! # Lane D: digest routines and `unrank_cw` (sign and verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_check_hmsg CODE_decode_hmsg_fields CODE_unrank_cw
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `check_hmsg` decides `dgOK` and gives the carry and the leaves of layers 3 and 2. -/
theorem checkHmsg_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_check_hmsg) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  exact Dig.checkHmsg_run hc s hpc hgp ans hro hout

theorem decodeHmsgFields_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  exact Dig.decodeHmsgFields_run hc s hpc hgp ans gd carry hout hgd ha2 ha3

/-- `unrank_cw`: digits of word number `k` of round `r`. -/
theorem unrankCw_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_cw) (s : MachineState) (hpc : s.pc = b) (r k : Nat)
    (hr : r < 15) (hk : k < roundN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (digitsOf r k) := by
  exact Dig.unrankCw_run hc s hpc r k hr hk hro ha0 ha1 ha2

end ShrincsGolfCandidate.S2769.Machine
