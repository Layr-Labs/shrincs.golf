import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof

/-!
# `M167_2832` Sign `check_hmsg` Specification (`SgCheckHMsgProof.lean`)

Thin wrapper around `VfCheckHMsgProof.checkHMsg_spec` (`CODE_check_hmsg`, 38 insns).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof

def checkHMsgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem checkHMsgClob_sub_callerClob : ∀ r, r ∈ checkHMsgClob → r ∈ callerClob := by
  have h : ∀ x ∈ checkHMsgClob, x ∈ callerClob := by decide
  exact h

/-- Full specification of `check_hmsg` (`CODE_check_hmsg`, 38 insns). -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hro : RodataAt s) (hout : HOutAt s ans) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 65 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved checkHMsgClob s t ∧
      MemEqOutside [] s t ∧
      (if hMsgCond ans then
        t.getReg .x10 = 1#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) ∧
        t.getReg .x12 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf3.val ∧
        t.getReg .x13 = BitVec.ofNat 64 (mkGoodDigestOfAns ans).lf2.val
      else
        t.getReg .x10 = 0#64) := by
  obtain ⟨t, k, cyc, _, hcyc, hst, htpc, hcond, hreg, hmem⟩ :=
    VfCheckHMsgProof.checkHMsg_spec hcode s hro hpc ans hout.1 hout.2.1 hout.2.2.1 hout.2.2.2
  exact ⟨k, cyc, t, hst, by omega, htpc, hreg, fun a _ => hmem a, hcond⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof
