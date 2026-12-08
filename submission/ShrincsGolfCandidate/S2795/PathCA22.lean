import ShrincsGolfCandidate.S2795.PathCA22d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA22 : run0 0 288 146 50 22 OP01 ON01 NA22 (cmp mA 22 49 48 46 4170822690 584733417 102479039) = 1 := by decide +kernel
theorem ldA22 : Ld mA 22 49 48 46 4170822690 584733417 102479039 := ld1 okA (by decide) (by decide) NA22a ot0.1 cA22
end P512E
