import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Compact2941.SignImage
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2941.SignExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv RvCommon
set_option maxRecDepth 4096

shrincs_block success := pathRun {} SignImage.image 0 3 0x1298 SymState.init
shrincs_block reject := pathRun {} SignImage.image 0 3 0x12a4 SymState.init
shrincs_block fts := pathRun {} SignImage.image 0 4 0x1170 SymState.init
shrincs_block ht := pathRun {} SignImage.image 0 4 0x1e54 SymState.init

def terminal (s : MachineState) (result : Option (Bytes 2939)) : Prop :=
  fetch SignImage.image s = some (.base .ECALL) ∧ s.getReg .x5 = 1 ∧
  (if s.getReg .x10 = 0 then some (readBuffer s 128 2939) else none) = result

theorem give (s : MachineState) (pc : s.pc = 0x1298) :
    ∃ t, Steps SignImage.image s 2 2 t ∧ terminal t (some (readBuffer s 128 2939)) :=
  ⟨_, path_steps success trivial (init_entry s pc), path_ecall success trivial rfl, rfl, rfl⟩

theorem refuse (s : MachineState) (pc : s.pc = 0x12a4) :
    ∃ t, Steps SignImage.image s 2 2 t ∧ terminal t none :=
  ⟨_, path_steps reject trivial (init_entry s pc), path_ecall reject trivial rfl, rfl, rfl⟩

theorem old_failure (s : MachineState) (pc : s.pc = 0x1170 ∨ s.pc = 0x1e54) :
    ∃ t, Steps SignImage.image s 3 3 t ∧ terminal t none := by
  rcases pc with head | head
  · exact ⟨_,path_steps fts trivial (init_entry s head),path_ecall fts trivial rfl,rfl,rfl⟩
  · exact ⟨_,path_steps ht trivial (init_entry s head),path_ecall ht trivial rfl,rfl,rfl⟩

end ShrincsGolfCandidate.V3.Compact2941.SignExit
