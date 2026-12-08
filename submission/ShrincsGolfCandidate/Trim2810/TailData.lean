import ShrincsGolfCandidate.Trim2810.TailMem

namespace ShrincsGolfCandidate.Trim2810.TailData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ProgramDataEq
open ShrincsGolfCandidate.M167_2832.Machine
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem runs (p : Program) (i : Input Images.submission.sizes p) : submission.run p i = Images.submission.run p i :=
  ProgramDataEq.run_eq Images.submission data base mem p i

theorem physical : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 25094 := by decide +kernel

theorem admission : submission.Admission := by decide +kernel

theorem transfer (baseCert : Certificate Images.submission 562000) :
    Certificate submission 562000 :=
  ProgramDataEq.certificate Images.submission data runs 562000 baseCert admission



end ShrincsGolfCandidate.Trim2810.TailData
