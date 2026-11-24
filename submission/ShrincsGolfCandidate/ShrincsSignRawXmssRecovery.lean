import ShrincsGolfCandidate.ShrincsSignRawXmssField
import ShrincsGolfCandidate.ShrincsSignLayerNext
import ShrincsGolfCandidate.ShrincsHypertreePosition

/-! Public recovery on an honestly generated XMSS component equals the next signing message. -/
namespace ShrincsGolfCandidate.ShrincsSignRawXmssRecovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerNext (current next)
open ShrincsSignRawXmssField (position message)
open ShrincsHypertreePosition (layerBits treeBits leafBits)
set_option backward.isDefEq.respectTransparency false

theorem next_message (hash : Hash) (sk : SecretKey) (msg : Message) (k : Fin 4) :
    let pos := position hash sk msg (current k)
    SLHDSA.xmssPkFromSig (ShrincsFullOracle.FixedAnswer.publicPrimitives ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))
      (leafBits pos).toNat ((ShrincsSignForsRawSignature.signature hash sk msg).hypertree[(current k).val]'(current k).isLt)
      (message hash sk msg (current k)) ShrincsMachine.publicSeed (ShrincsBoundedAddress.address (layerBits pos) (treeBits pos) 0 0 0 0) =
      message hash sk msg (next k) := by
  let pos := position hash sk msg (current k)
  dsimp only
  rw [ShrincsHypertreePosition.leaf_val,ShrincsHypertreePosition.bounded_address, ShrincsSignRawXmssField.layer hash sk msg (current k),
    ShrincsFullOracle.FixedAnswer.recover_originalXmss, SLHDSA.xmssPkFromSig_xmssSign _ _ _ _ _ _ pos.leaf.isLt]
  exact (ShrincsSignRawXmssField.message_next hash sk msg k).symm
end ShrincsGolfCandidate.ShrincsSignRawXmssRecovery
#print axioms ShrincsGolfCandidate.ShrincsSignRawXmssRecovery.next_message
