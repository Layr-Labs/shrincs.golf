import ShrincsGolfCandidate.Match.Machine.ImgSign

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode : List (BitVec 32) := CODE_sg_start.take 1
shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2

/-- One-instruction signer entry (`lui a5, 0x1000`), with all tables already loaded at `RO_R0`. -/
theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 RO_R0) :
    ∃ t, Steps signImage s 1 1 t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have st := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  exact ⟨sgEntry.res.toState s, st, rfl, hsp, rfl, fun _ => rfl⟩

end ShrincsGolfCandidate.S2769.Machine.SignBoot
