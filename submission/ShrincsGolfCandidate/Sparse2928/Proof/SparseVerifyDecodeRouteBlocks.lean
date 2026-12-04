import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRouteBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000
def layout := pin (pin SymState.init .x2 0xffea00) .x11 0xffeb08
shrincs_block route := pathRun {} Images.verifyImage 0x1268 180 0x11fc layout
shrincs_block initRank := pathRun {} Images.verifyImage 0x12c4 25 0x1268 SymState.init
theorem route_steps (s : MachineState) (pc:s.pc=0x11fc) (sp:s.getReg .x2=0xffea00)
    (out:s.getReg .x11=0xffeb08) :
    Steps Images.verifyImage s route.res.steps route.res.cycles (route.res.toState s) :=
  path_steps route trivial (pin_entry (pin_entry (init_entry s pc) sp) out)
theorem init_steps (s : MachineState) (pc:s.pc=0x1268) :
    Steps Images.verifyImage s initRank.res.steps initRank.res.cycles (initRank.res.toState s) :=
  path_steps initRank trivial (init_entry s pc)
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRouteBlocks
