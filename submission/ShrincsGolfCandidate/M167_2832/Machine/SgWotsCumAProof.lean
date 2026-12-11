import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

/-!
# `M167_2832` `build_cum_a` Sign Wrapper (`SgWotsCumAProof.lean`)

Thin wrapper delegating `CODE_build_cum_a` directly to `VfCumAProof.buildCumA_spec`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

abbrev buildCumAClob : List Reg := wotsDpClob

theorem buildCumAClob_sub_callerClob : ∀ r, r ∈ buildCumAClob → r ∈ callerClob := by decide

theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 412)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 32000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧
      MemEqOutside [cumARange, (sp.toNat - 24, sp.toNat)] s t ∧
      CumATableAt t := by
  obtain ⟨t, hst, htpc, hcum, hreg, hmem⟩ :=
    VfCumAProof.buildCumA_spec hcode s hpc hdp hsp8 hspLo hspHi
  exact ⟨20272, 31678, t, hst, by decide, htpc, hreg, hmem, hcum⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
