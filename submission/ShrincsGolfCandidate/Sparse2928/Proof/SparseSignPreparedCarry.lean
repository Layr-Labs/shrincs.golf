import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerState
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf RiscvZkvm.Rv64
structure PreparedCarry (s:MachineState):Prop where
  nodePtr:s.getMem 0xffdef8=0xffe178
  ctrPtr:s.getMem 0xffdef0=0xfff25c
  finalRa:s.getMem 0xfffde8=0x1014
  zero (l:Fin 4):s.getWord32 (SignWotsCall.addr l)=0
end ShrincsGolfCandidate.Sparse2928.SignController
