import ShrincsGolfCandidate.Trim2810.ProgramDataEq
import ShrincsGolfCandidate.M167_2832.Machine.Images

namespace ShrincsGolfCandidate.Trim2810.TailData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ProgramDataEq
open ShrincsGolfCandidate.M167_2832.Machine
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def data : Program → List Byte
  | .keygen => []
  | .sign => Images.rodataBytes.take 2609
  | .verify => Images.rodataBytes.take 2609

def submission := withData Images.submission data

theorem base (p : Program) : dataBase (submission.image p) = dataBase (Images.submission.image p) := by
  cases p <;> decide +kernel


end ShrincsGolfCandidate.Trim2810.TailData
