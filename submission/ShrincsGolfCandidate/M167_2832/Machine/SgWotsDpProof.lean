import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof

/-!
# `M167_2832` `build_dp0_only` Specification (`SgWotsDpProof.lean`)

Proves `buildDp0Only_spec` (`CODE_build_dp0_only`, 41 insns) building `Dp0TableAt` at
`ADDR_DP0_A` (`11, 43, 402`) or `ADDR_DP0_B` (`11, 65, 523`), from the proof for the same code in the verifier.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open scoped BigOperators

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def buildDp0Clob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem buildDp0Clob_sub_callerClob : ∀ r, r ∈ buildDp0Clob → r ∈ callerClob := by decide

private theorem dp0RowsCost_le (w V : Nat) (hV : V ≤ 560) :
    ∀ rem k, VfWotsDpProof.dp0RowsCost 19 w V rem k ≤ 5095 * (rem + 1) := by
  have hrow : ∀ k, VfWotsDpProof.dp0RowCost 19 w V k ≤ 5095 := fun k => by
    have := Nat.min_le_right (k * (w - 1)) V
    unfold VfWotsDpProof.dp0RowCost; omega
  intro rem
  induction rem with
  | zero => exact fun k => hrow k
  | succ rem ih =>
    intro k
    have h1 := hrow k
    have h2 := ih (k + 1)
    unfold VfWotsDpProof.dp0RowsCost; omega

private theorem dp0RowsCost_start1_le (w V : Nat) (hw65 : w ≤ 65) (hV : V ≤ 560) :
    ∀ rem, VfWotsDpProof.dp0RowsCost 19 w V rem 1 ≤ 631 + 5095 * rem := by
  have hrow1 : VfWotsDpProof.dp0RowCost 19 w V 1 ≤ 631 := by
    have := Nat.min_le_left (1 * (w - 1)) V
    unfold VfWotsDpProof.dp0RowCost; omega
  intro rem
  cases rem with
  | zero => unfold VfWotsDpProof.dp0RowsCost; omega
  | succ rem' =>
    have hrest := dp0RowsCost_le w V hV rem' (1 + 1)
    unfold VfWotsDpProof.dp0RowsCost; omega

/-- Full specification of `build_dp0_only` (`CODE_build_dp0_only`, 41 insns). -/
theorem buildDp0Only_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh11 : nh ≤ 11) (hw2 : 2 ≤ w) (hw65 : w ≤ 65) (hV : V ≤ 560)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base) (hzero : Dp0Zeroed s dpBase)
    (hpad : 64 < w → 8 ≤ dpBase.toNat ∧ s.getMem (dpBase - 8#64) = 0#64)
    (ha0 : s.getReg .x10 = dpBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 V) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 56000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildDp0Clob s t ∧
      MemEqOutside [dp0Range dpBase] s t ∧
      Dp0TableAt t dpBase nh w V ∧
      t.getMem (dpBase + BitVec.ofNat 64 (12 * 8192) - 8#64) = 0#64 := by
  obtain ⟨t, st, cyc, _, hcyc, hst, hpc', hdp, hreg, hmem, hlast⟩ :=
    VfWotsDpProof.buildDp0Only_spec_off hcode hdp8 hdpHi nh w V hnh1 hnh11 hw2 hw65 hV s hpc hzero hpad ha0 ha1 ha2 ha3
  have hle := dp0RowsCost_start1_le w V hw65 hV (nh - 1)
  exact ⟨st, cyc, t, hst, by omega, hpc', hreg, hmem, hdp, hlast⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
