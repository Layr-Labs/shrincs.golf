import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.WidthHookSign
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftGate
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthLift

instance signGate_105c : Gate signMirror 0x105c#64 where
  exec s q pc h v a := gate_run (signLocation 0) s q pc h v a

instance signGate_1264 : Gate signMirror 0x1264#64 where
  exec s q pc h v a := gate_run (signLocation 1) s q pc h v a

instance signGate_1a0c : Gate signMirror 0x1a0c#64 where
  exec s q pc h v a := gate_run (signLocation 2) s q pc h v a

instance signGate_1b68 : Gate signMirror 0x1b68#64 where
  exec s q pc h v a := gate_run (signLocation 3) s q pc h v a

instance signGate_1c78 : Gate signMirror 0x1c78#64 where
  exec s q pc h v a := gate_run (signLocation 4) s q pc h v a

instance signGate_1e38 : Gate signMirror 0x1e38#64 where
  exec s q pc h v a := gate_run (signLocation 5) s q pc h v a

instance signGate_1f38 : Gate signMirror 0x1f38#64 where
  exec s q pc h v a := gate_run (signLocation 6) s q pc h v a

instance signGate_2094 : Gate signMirror 0x2094#64 where
  exec s q pc h v a := gate_run (signLocation 7) s q pc h v a

instance signGate_2188 : Gate signMirror 0x2188#64 where
  exec s q pc h v a := gate_run (signLocation 8) s q pc h v a
#print axioms signGate_2188
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
