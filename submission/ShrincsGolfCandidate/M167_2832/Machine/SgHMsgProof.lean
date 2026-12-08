import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof
import ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof

/-!
# `M167_2832` Sign `decode_hmsg_fields` Specification (`SgHMsgProof.lean`)

Delegates `decodeHMsgFields_spec` (`CODE_decode_hmsg_fields`, 92 insns) to
`VfDecodeHMsgProof.decodeHMsgFields_spec`, converting `DigestInMem` to `DecodedHMsgAt`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof

def decodeHMsgFieldsClob : List Reg := VfDecodeHMsgProof.dhfClob

theorem decodeHMsgFieldsClob_sub_callerClob : ∀ r, r ∈ decodeHMsgFieldsClob → r ∈ callerClob := by
  decide

/-- Full specification of `decode_hmsg_fields` (`CODE_decode_hmsg_fields`, 92 insns). -/
theorem decodeHMsgFields_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields)
    (ans : BitVec 256) (carry : Word) (s : MachineState)
    (hpc : s.pc = base) (hro : RodataAt s) (hout : HOutAt s ans)
    (ha0 : s.getReg .x10 = carry) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 400 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved decodeHMsgFieldsClob s t ∧
      MemEqOutside [hmsgFieldsRange] s t ∧
      DecodedHMsgAt t (mkGoodDigestOfAns ans) carry := by
  obtain ⟨t, hst, htpc, hdig, hreg, hmem⟩ :=
    VfDecodeHMsgProof.decodeHMsgFields_spec hcode s hro hpc ans carry.toNat carry.isLt
      (by simp [ha0]) hout.1 hout.2.1 hout.2.2.1 hout.2.2.2
  refine ⟨257, 278, t, hst, by decide, htpc, hreg, hmem, ?_⟩
  refine ⟨hdig.pos, fun l hl => ?_, ?_, hdig.uInit, hdig.leaves, hdig.owners, hdig.ranks⟩
  · rw [show 8 + 8 * l = 8 * (l + 1) by omega]
    exact hdig.htLeaf l hl
  · rw [hdig.carry, BitVec.ofNat_toNat]; simp

end ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof
