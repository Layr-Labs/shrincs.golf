import ShrincsGolfCandidate.V3.Compact2943.VerifyTailJoin
import ShrincsGolfCandidate.V3.Compact2943.VerifyTailFrame

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyBlocks
theorem store_restores {m pk short j raw s} (rest : Wire.restore short (BitVec.ofNat 3 j)=some raw)
    (hj : j<8) (st : StoreInputs m pk short j s) :
    store.res.toState s = VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,raw)) := store_restores_with rest hj st (store_regs st raw)
end ShrincsGolfCandidate.V3.Compact2943.VerifyTail
