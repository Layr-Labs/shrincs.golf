import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
import ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof

/-!
# `M167_2832` `build_dp0_only` Sign Wrapper (`SgWotsDpProof.lean`)

Thin wrapper delegating `CODE_build_dp0_only` directly to `VfWotsDpProof.buildDp0Only_spec`.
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
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof

abbrev buildDp0Clob : List Reg := dp0OnlyClob

theorem buildDp0Clob_sub_callerClob : ∀ r, r ∈ buildDp0Clob → r ∈ callerClob := by decide

private theorem dp0RowsCost_le (w V : Nat) (hw : w ≤ 54) (hV : V ≤ 500) :
    ∀ n k, n ≤ 10 → dp0RowsCost 19 w V n k ≤ 4100 * (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro k _
    simp only [dp0RowsCost, dp0RowCost, Nat.zero_add, Nat.mul_one]
    have h1 : (min (k * (w - 1)) V + 4) / 4 ≤ 126 := by omega
    omega
  | succ n ih =>
    intro k hn
    simp only [dp0RowsCost, dp0RowCost]
    have h1 : (min (k * (w - 1)) V + 4) / 4 ≤ 126 := by omega
    have h2 := ih (k + 1) (by omega)
    omega

theorem buildDp0Only_spec {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_build_dp0_only)
    (nh w V : Nat) (hnh1 : 1 ≤ nh) (hnh11 : nh ≤ 11) (hw2 : 2 ≤ w) (hw54 : w ≤ 54) (hV : V ≤ 500)
    (hdp8 : dpBase.toNat % 8 = 0) (hdpHi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base)
    (hzero : Dp0Zeroed s dpBase)
    (ha0 : s.getReg .x10 = dpBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nh)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 w)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 V) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 46000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildDp0Clob s t ∧
      MemEqOutside [dp0Range dpBase] s t ∧
      Dp0TableAt t dpBase nh w V := by
  obtain ⟨t, st, cyc, _, hcyc, hst, htpc, hdp, hreg, hmem⟩ :=
    VfWotsDpProof.buildDp0Only_spec_tight hcode hdp8 hdpHi nh w V hnh1 hnh11 hw2 hw54 hV s hpc hzero ha0 ha1 ha2 ha3
  have hbd : dp0RowsCost 19 w V (nh - 1) 1 ≤ 4100 * ((nh - 1) + 1) :=
    dp0RowsCost_le w V hw54 hV (nh - 1) 1 (by omega)
  exact ⟨st, cyc, t, hst, by omega, htpc, hreg, hmem, hdp⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpProof
