import ShrincsGolfCandidate.V3.Compact2941.SignSaved
import ShrincsGolfCandidate.V3.SignRefinement

namespace ShrincsGolfCandidate.V3.Compact2941.SignSerializer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
theorem saved (s : MachineState) (sig : Spec.Sig) (pc : s.pc=0x21f0)
    (hs : SignTailRefinement.TailFields s sig) (hn : SignRefinement.SignatureNodes s sig) :
    ∃ k cy t, k≤1010 ∧ cy≤2020 ∧ Steps SignImage.image s k cy t ∧
    SignClose.outputAt (fun u => readBuffer u 128 2939) 0x1298 t (Selective2940.reduceWire (Spec.encodeSig sig)) :=
  savedWords s sig pc hs.ftsCounter hs.ftsTop hs.wotsTop hs.wotsCounter hn.node
end ShrincsGolfCandidate.V3.Compact2941.SignSerializer
#print axioms ShrincsGolfCandidate.V3.Compact2941.SignSerializer.saved
