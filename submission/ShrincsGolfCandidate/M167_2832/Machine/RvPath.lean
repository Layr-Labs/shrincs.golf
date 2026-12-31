import ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
def literalNext (pc : Word) : Option E → Option Word
  | none => some (pc + 4)
  | some (.c next) => some next
  | some _ => none
def pathRun (cfg : Config) (image : Image) (stop : Word) :
    Nat → Word → SymState → Option Result
  | 0, pc, state => some ⟨state, .c pc, .fuel, 0, 0⟩
  | fuel + 1, pc, state =>
    if pc = stop then some ⟨state, .c pc, .endOfCode, 0, 0⟩ else
    match fetch image (initialMachine.setPC pc) with
    | none => none
    | some instruction =>
      if isEcall instruction then some ⟨state, .c pc, .ecall, 0, 0⟩ else
      match classify instruction with
      | none => none
      | some micro =>
        match symMicro cfg pc (markSix state pc instruction) micro with
        | none => none
        | some (state', control) =>
          match literalNext pc control with
          | none => none
          | some next =>
            match pathRun cfg image stop fuel next state' with
            | none => none
            | some result => some { result with
                steps := result.steps + 1
                cycles := instructionCycles instruction + result.cycles }
end ShrincsGolfCandidate.M167_2832.Machine.Rv
