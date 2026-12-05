import ShrincsGolfCandidate.Bgs4.TV.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.RvPath

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.VerPath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.TV.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Rv

/-- Execute a verifier path whose call and return addresses were resolved symbolically. -/
theorem steps {start stop : Word} {fuel : Nat} {result : Result} {s : MachineState}
    (path : pathRun {} verifyImage stop fuel start SymState.init = some result)
    (pc : s.pc = start) (valid : result.obligs s) :
    Steps verifyImage s result.steps result.cycles (result.toState s) := by
  have run := (pathRun_sound {} verifyImage stop s fuel start SymState.init result path
    ((Oblig.all_iff s result.st.obl).mp valid)).1
  rwa [← pc, SymState.init_toState] at run

end ShrincsGolfCandidate.Bgs4.TV.Machine.VerPath
