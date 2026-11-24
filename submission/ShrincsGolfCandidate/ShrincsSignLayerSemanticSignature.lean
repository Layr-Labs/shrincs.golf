import ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
import ShrincsGolfCandidate.ShrincsSignLayerSignatureFields
/-! Specialize the compiled signing trace to the corresponding layer of the actual raw signature. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignRawXmssField (position)
open ShrincsSignForsRawSignature (signature)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

attribute [local irreducible] SLHDSA.xmssSign SLHDSA.wotsSign ShrincsSignLayerSigning.trace

theorem signed_layer (hash : Hash) (sk : SecretKey) (msg : Message) (l : Fin 5) (s : MachineState)
    (hs : ShrincsSignLayerInvariant.Invariant l s) (h : Entry hash sk msg l s) :
    ShrincsSignatureMemory.xmss (ShrincsSignLayerSigning.trace hash l s).state l = (signature hash sk msg).hypertree[l.val]'l.isLt := by
  have hp := layer_eq hash sk msg l
  have hv := ShrincsSignLayerSignatureFields.signature hash (position hash sk msg l) s (hp.symm ▸ hs) h.entry
    h.regs.layer h.regs.tree h.regs.leaf h.kind (ShrincsSignRawXmssField.message hash sk msg l) h.message
  rw [hp,h.seed] at hv
  exact hv.trans (ShrincsSignRawXmssField.layer hash sk msg l).symm
end ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticEntry.signed_layer
