import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedPtr
namespace ShrincsGolfCandidate.Sparse2928.SignPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

private theorem zero_word (v:Word): replaceWord32 (replaceWord32 v 0 0) 1 0=0:=by
  change (v &&& 0xffffffff00000000#64 ||| 0#64) &&& 0xffffffff#64 ||| 0#64=0
  simp only [BitVec.or_zero,BitVec.and_assoc];exact BitVec.and_zero
private theorem zero_low (v:Word):(replaceWord32 v 0 0).extractLsb' 0 32=0:=by
  change (v &&& 0xffffffff00000000#64 ||| 0#64).extractLsb' 0 32=0
  rw [BitVec.or_zero,BitVec.extractLsb'_and];exact BitVec.and_zero
theorem setup_counter1 (s:MachineState):(setup.res.toState s).getMem 0xfff260=0:=by
  have a:(setup.res.toState s).getMem 0xfff260=replaceWord32 (replaceWord32 (s.getMem 0xfff260) 0 0) 1 0:=rfl
  exact a.trans (zero_word _)
theorem setup_counter2 (s:MachineState):((setup.res.toState s).getMem 0xfff268).extractLsb' 0 32=0:=by
  have a:(setup.res.toState s).getMem 0xfff268=replaceWord32 (s.getMem 0xfff268) 0 0:=rfl
  rw [a];exact zero_low _
end ShrincsGolfCandidate.Sparse2928.SignPacket
