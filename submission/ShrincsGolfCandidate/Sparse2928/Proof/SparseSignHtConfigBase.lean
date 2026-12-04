import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLoader
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaves
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtMerkleStart
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
structure Initialized (s t:MachineState) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71):Prop where
  cfg:SignHtLeafRound.Config t sk l tg tree ds
  pc:t.pc=0x231c
  ctr:t.getReg .x9=W (htL l)
  index:t.getReg .x18=0
  merkle:SignHtLevels.Saved t l tg
  restore:SignHtReturn.Saved t s
  mem(a:Word):frame a→t.getMem a=s.getMem a

private theorem trunc_leaf (tg:Fin 1024):((W tg.val <<< (32:Nat)) >>> (32:Nat))=W tg.val:=by revert tg;decide +kernel
def Pre (l:Fin 4) := pin (pin (pin (pin (pin (pin (pin (pin SymState.init .x2 sp) .x9 (W (htL l))) .x13 (W l.val))
    .x22 0xffe0d8) .x23 (W (htW l))) .x24 0xffdc98) .x25 (W (htH l))) .x27 (W (htL l))
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
