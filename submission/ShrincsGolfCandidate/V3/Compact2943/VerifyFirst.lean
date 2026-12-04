import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.V3.Compact2943.VerifyFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 10000

def afterLui (s : MachineState) := (s.setReg .x31 0x2000).setPC 0x1004

theorem drop_first {img : Image} {s t u : MachineState} {k c : Nat} {i : Instruction}
    (path : Steps img s k c u) (pos : 0 < k) (fetchI : fetch img s = some i)
    (stepI : ordinaryStep s i = some t) :
    ∃ n d, k = n+1 ∧ c = instructionCycles i+d ∧ Steps img t n d u := by
  cases path with
  | refl => omega
  | @step s' v u' instr n d hf hs tail =>
    have e := Option.some.inj (hf.symm.trans fetchI)
    subst instr
    have e := Option.some.inj (hs.symm.trans stepI)
    subst v
    exact ⟨_,_,rfl,rfl,tail⟩

theorem initial_lui (s : MachineState) (pc : s.pc = 0x1000) :
    fetch Images.verifyImage s = some (.base (.LUI .x31 2)) ∧
    ordinaryStep s (.base (.LUI .x31 2)) = some (afterLui s) := by
  constructor
  · unfold fetch
    rw [pc]
    rfl
  · change some ((s.setReg .x31 0x2000).setPC (s.pc + 4)) = _
    rw [pc]
    rfl

theorem suffix {s u : MachineState} {k : Nat} (pc : s.pc = 0x1000)
    (path : Steps Images.verifyImage s (k + 1) (k + 1) u) : Steps Images.verifyImage (afterLui s) k k u := by
  obtain ⟨hf,hs⟩ := initial_lui s pc
  obtain ⟨n,d,hn,hd,tail⟩ := drop_first path (by omega) hf hs
  change k + 1 = 1 + d at hd
  have en : n = k := by omega
  have ed : d = k := by omega
  rwa [en,ed] at tail
end ShrincsGolfCandidate.V3.Compact2943.VerifyFirst
