import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.WidthHookVerify
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftGate
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthLift

instance verifyGate_11ac : Gate verifyMirror 0x11ac#64 where
  exec s q pc h v a := gate_run (verifyLocation 0) s q pc h v a

instance verifyGate_12fc : Gate verifyMirror 0x12fc#64 where
  exec s q pc h v a := gate_run (verifyLocation 1) s q pc h v a

instance verifyGate_13d0 : Gate verifyMirror 0x13d0#64 where
  exec s q pc h v a := gate_run (verifyLocation 2) s q pc h v a

instance verifyGate_1b3c : Gate verifyMirror 0x1b3c#64 where
  exec s q pc h v a := gate_run (verifyLocation 3) s q pc h v a

instance verifyGate_1c8c : Gate verifyMirror 0x1c8c#64 where
  exec s q pc h v a := gate_run (verifyLocation 4) s q pc h v a

instance verifyGate_1d54 : Gate verifyMirror 0x1d54#64 where
  exec s q pc h v a := gate_run (verifyLocation 5) s q pc h v a
#print axioms verifyGate_1d54
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
