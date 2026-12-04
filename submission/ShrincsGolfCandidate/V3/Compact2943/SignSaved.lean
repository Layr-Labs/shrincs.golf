import ShrincsGolfCandidate.V3.Compact2943.SignPhysical
import ShrincsGolfCandidate.V3.Compact2943.SignEvidence
namespace ShrincsGolfCandidate.V3.Compact2943.SignSerializer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv SignCommon
theorem savedWords (s : MachineState) (sig : Spec.Sig) (pc : s.pc=0x21e4)
    (f : MemWord s 0x2400 (sig.ctrFts.setWidth 64))
    (bgs : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64))
    (tops : ∀ l : Fin 4, MemWord s (0x2410+8*l.val) ((Spec.sigWotsTop sig l).setWidth 64))
    (counters : ∀ l : Fin 4, MemWord s (0x23e0+8*l.val) ((sig.ht l).ctr.setWidth 64))
    (nodes : ∀ i : Fin 182, MemNode s (128+16*i.val) (Spec.sigNode sig i)) :
    ∃ k cy t, k≤1000 ∧ cy≤2000 ∧ Steps SignImage.image s k cy t ∧
    match Wire.pack (Spec.encodeSig sig) with
    | some b => t.pc=0x1298 ∧ readBuffer t 128 2943=b
    | none => t.pc=0x12a4 :=
  SignMachine.savedFields s sig pc (SignMachine.fieldsOfSaved s sig f bgs tops counters) nodes
end ShrincsGolfCandidate.V3.Compact2943.SignSerializer
#print axioms ShrincsGolfCandidate.V3.Compact2943.SignSerializer.savedWords
