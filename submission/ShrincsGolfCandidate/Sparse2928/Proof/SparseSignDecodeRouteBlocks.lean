import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeBlocks
namespace ShrincsGolfCandidate.Sparse2928.SignDecodeRouteBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000
def layout := pin (pin SymState.init .x2 0xffde70) .x11 0xffdf98
shrincs_block route := pathRun {} Images.signImage 0x1268 180 0x11fc layout
shrincs_block initRank := pathRun {} Images.signImage 0x12c4 25 0x1268 SymState.init
theorem route_steps (s : MachineState) (pc:s.pc=0x11fc) (sp:s.getReg .x2=0xffde70)
    (out:s.getReg .x11=0xffdf98) :
    Steps Images.signImage s route.res.steps route.res.cycles (route.res.toState s) :=
  path_steps route trivial (pin_entry (pin_entry (init_entry s pc) sp) out)
theorem init_steps (s : MachineState) (pc:s.pc=0x1268) :
    Steps Images.signImage s initRank.res.steps initRank.res.cycles (initRank.res.toState s) :=
  path_steps initRank trivial (init_entry s pc)
end ShrincsGolfCandidate.Sparse2928.SignDecodeRouteBlocks
