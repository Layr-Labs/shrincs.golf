import ShrincsGolfCandidate.V3.Compact2943.SignSaved
import ShrincsGolfCandidate.V3.SignRefinement

namespace ShrincsGolfCandidate.V3.Compact2943.SignSerializer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
theorem saved (s : MachineState) (sig : Spec.Sig) (pc : s.pc=0x2168)
    (hs : SignTailRefinement.TailFields s sig) (hn : SignRefinement.SignatureNodes s sig) :
    ∃ k cy t, k≤1000 ∧ cy≤2000 ∧ Steps SignImage.image s k cy t ∧
    match Wire.pack (Spec.encodeSig sig) with
    | some b => t.pc=0x2208 ∧ readBuffer t 128 2943=b
    | none => t.pc=0x2214 :=
  savedWords s sig pc hs.ftsCounter hs.ftsTop hs.wotsTop hs.wotsCounter hn.node
end ShrincsGolfCandidate.V3.Compact2943.SignSerializer
#print axioms ShrincsGolfCandidate.V3.Compact2943.SignSerializer.saved
