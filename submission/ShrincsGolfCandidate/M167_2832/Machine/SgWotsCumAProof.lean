import ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

/-!
# `M167_2832` Sign Stack `CODE_build_cum_a` 1-Cycle Stub (`SgWotsCumAProof.lean`)

In Wave 19 (`WOTS_C = 2`), `CODE_build_cum_a` is a 1-cycle `ret` (all MITM checkpoints live
in RODATA), so `CumATableAt` is trivially satisfied and `buildCumA_spec` runs in 1 step / 1 cycle.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

/-- Trivial placeholder predicate (MITM checkpoints live in RODATA in W19). -/
def CumATableAt (_ : MachineState) : Prop := True

theorem CumATableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (_ : CumATableAt s) (_ : MemEqOutside ranges s t)
    (_ : ∀ rng ∈ ranges, rng.2 ≤ 0x40000 ∨ 0x44000 ≤ rng.1) :
    CumATableAt t := trivial

theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hret := Steps.of_ret hcode 0 rfl s (by simpa using hpc)
  simpa using hret

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsCumAProof
