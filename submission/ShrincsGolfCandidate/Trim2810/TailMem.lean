import ShrincsGolfCandidate.Trim2810.TailLoad
namespace ShrincsGolfCandidate.Trim2810.TailData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
open ShrincsGolfCandidate.M167_2832.Machine
set_option maxHeartbeats 8000000

private theorem rodata : SameAt 0xfff5c0 0xfffff8 (data .sign) Images.rodataBytes := by
  iterate 326 (refine wordStep _ _ _ _ _ _ _ _ _ _ (by decide) ?_)
  exact finalWord _ _ (by decide)

theorem mem (p : Program) : initialMachine.writeBytesAsWords
    (BitVec.ofNat 64 (dataBase (Images.submission.image p))) (data p) = initialMachine.writeBytesAsWords
    (BitVec.ofNat 64 (dataBase (Images.submission.image p))) (Images.submission.image p).data := by
  cases p with
  | keygen => rfl
  | sign => exact rodata initialMachine rfl
  | verify => exact rodata initialMachine rfl
end ShrincsGolfCandidate.Trim2810.TailData
