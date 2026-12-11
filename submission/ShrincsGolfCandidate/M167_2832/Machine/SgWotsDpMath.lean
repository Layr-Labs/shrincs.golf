import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` WOTS+C Sign DP Memory Predicates (`SgWotsDpMath.lean`)

Thin compatibility layer re-exporting `VfCommonHelpers.Dp0InMem` / `CumAInMem` and range helpers
for the `sign` proof stack (`C = 2`, `V_A = 412`, `V_B = 475`, `CUM_A = [0x40000, 0x44d80)`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-- Address range `[dpBase, dpBase + 0x18000)` covering 12 DP0 rows (`12 × 8 KiB = 96 KiB`). -/
def dp0Range (dpBase : Word) : Nat × Nat := (dpBase.toNat, dpBase.toNat + 0x18000)

/-- Address range `[0x40000, 0x44d80)` covering `CUM_A[0..1239]` (`1240 × 16 B = 19,840 B`). -/
def cumARange : Nat × Nat := (0x40000, 0x44d80)

/-- Zero-initialized DP0 table memory `[dpBase, dpBase + 0x18000)`. -/
def Dp0Zeroed (s : MachineState) (dpBase : Word) : Prop :=
  ∀ a : Word, dpBase.toNat ≤ a.toNat → a.toNat < dpBase.toNat + 0x18000 → s.getMem a = 0#64

/-- Full DP0 table for rows `0..nh` (identical to `VfCommonHelpers.Dp0InMem`). -/
def Dp0TableAt (s : MachineState) (dpBase : Word) (nh w V : Nat) : Prop :=
  Dp0InMem s dpBase nh w V

theorem Dp0TableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {dpBase : Word} {nh w V : Nat}
    (hm : MemEqOutside ranges s t) (hd : Dp0TableAt s dpBase nh w V)
    (hnh : nh ≤ 11) (hV : V ≤ 500) (hhi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ ranges, dpBase.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ dpBase.toNat) :
    Dp0TableAt t dpBase nh w V :=
  Dp0InMem.of_memEqOutside hd hm hV hnh hhi (fun r hr => (hdisj r hr).symm)

/-- Cumulative 128-bit prefix table `CUM_A[0..1239]` at `ADDR_CUM_A = 0x40000`. -/
def CumATableAt (s : MachineState) : Prop :=
  CumAInMem s

theorem CumATableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside ranges s t) (hc : CumATableAt s)
    (hdisj : ∀ r ∈ ranges, 0x44d80 ≤ r.1 ∨ r.2 ≤ 0x40000) :
    CumATableAt t :=
  CumAInMem.of_memEqOutside hc hm (fun r hr => (hdisj r hr).symm)

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
