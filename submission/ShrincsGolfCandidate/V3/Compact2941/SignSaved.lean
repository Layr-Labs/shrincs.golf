import ShrincsGolfCandidate.V3.Compact2941.SignClose
import ShrincsGolfCandidate.V3.Selective2940SignHalt
import ShrincsGolfCandidate.V3.Compact2941.SignPhysical
import ShrincsGolfCandidate.V3.Compact2941.SignEvidence
namespace ShrincsGolfCandidate.V3.Compact2941.SignSerializer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv SignCommon
set_option maxRecDepth 65000
attribute [local irreducible] Wire.pack Spec.encodeSig

theorem savedWords (s : MachineState) (sig : Spec.Sig) (pc : s.pc=0x21f0)
    (f : MemWord s 0x2400 (sig.ctrFts.setWidth 64))
    (bgs : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64))
    (tops : ∀ l : Fin 4, MemWord s (0x2410+8*l.val) ((Spec.sigWotsTop sig l).setWidth 64))
    (counters : ∀ l : Fin 4, MemWord s (0x23e0+8*l.val) ((sig.ht l).ctr.setWidth 64))
    (nodes : ∀ i : Fin 182, MemNode s (128+16*i.val) (Spec.sigNode sig i)) :
    ∃ k cy t, k≤1010 ∧ cy≤2020 ∧ Steps SignImage.image s k cy t ∧
    SignClose.outputAt (fun u => readBuffer u 128 2939) 0x1298 t (Selective2940.reduceWire (Spec.encodeSig sig)) :=
  SignClose.finish (fun t => readBuffer t 128 2941) (fun t => readBuffer t 128 2939)
    Selective2940.compact s (Wire.pack (Spec.encodeSig sig))
    (fun t pc => ⟨5,Selective2940SignHalt.finish.res.cycles,Selective2940SignHalt.state t,by decide,by decide,
      (Selective2940SignHalt.steps t pc).1,(Selective2940SignHalt.steps t pc).2,Selective2940SignHalt.buffer t⟩)
    (SignMachine.savedFields s sig pc (SignMachine.fieldsOfSaved s sig f bgs tops counters) nodes)

end ShrincsGolfCandidate.V3.Compact2941.SignSerializer
