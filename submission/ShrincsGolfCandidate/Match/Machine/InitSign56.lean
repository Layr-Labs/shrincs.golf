import ShrincsGolfCandidate.Match.Machine.ImgSign

namespace ShrincsGolfCandidate.S2769.Machine.InitializeSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

def program : List (BitVec 32) := [0x00610113#32]

shrincs_block fixup := symRun {} program 0x2c9c#64 5

theorem run (hc : CodeAt signImage 0x2c9c#64 program) (s : MachineState)
    (hp : s.pc = 0x2c9c#64) (hs : s.getReg .x2 = 0xfffd30#64) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = 0x2ca0#64 ∧ t.getReg .x2 = 0xfffd36#64 ∧
      t.getReg .x8 = s.getReg .x8 ∧ (∀ a : Word, t.getMem a = s.getMem a) := by
  have st := symRun_sound fixup hc s hp trivial
  refine ⟨fixup.res.toState s, st, rfl, ?_, rfl, fun _ => rfl⟩
  change s.getReg .x2 + 6#64 = _; rw [hs]; decide

end ShrincsGolfCandidate.S2769.Machine.InitializeSign
