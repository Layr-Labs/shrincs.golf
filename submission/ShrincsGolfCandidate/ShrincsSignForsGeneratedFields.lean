import ShrincsGolfCandidate.ShrincsSignForsRawSignature
import ShrincsGolfCandidate.ShrincsSignForsGenerationValues
import ShrincsGolfCandidate.ShrincsVerifyReferenceFormula
/-! The generated signing prefix and ten FORS trees are the corresponding reference signature fields. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGeneratedFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsRawSignature (signature)
open ShrincsSignForsDecodeEntry (digestAnswer)
open ShrincsSignForsSignatureValues (nodeAt)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem reference (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsSignForsGenerationValues.reference hash (digestAnswer hash (loaded sk msg)) (ShrincsCompact.secretSeed sk) =
      (signature hash sk msg).fors := by
  rw [ShrincsSignForsRawSignature.fors_field]
  unfold ShrincsSignForsGenerationValues.reference ShrincsSignForsTreeIndices.baseAddress
  rw [ShrincsVerifyReferenceFormula.address_eq]
  rfl

theorem fors (hash : Hash) (sk : SecretKey) (msg : Message) :
    (Vector.ofFn fun j : Fin 10 => ShrincsSignatureMemory.forsTree (ShrincsSignForsGeneration.result hash (loaded sk msg)) j) =
      (signature hash sk msg).fors := by
  rw [ShrincsSignForsGenerationValues.signature, ShrincsSignForsDecodeInputs.seed, reference]

theorem randomness (hash : Hash) (sk : SecretKey) (msg : Message) :
    nodeAt (ShrincsSignForsGeneration.result hash (loaded sk msg)) 224 = (signature hash sk msg).randomness := by
  let t := ShrincsSignForsEntry.result hash (loaded sk msg)
  have h (addr : Word) (ha : addr.toNat < 240) :
      (ShrincsSignForsGeneration.result hash (loaded sk msg)).getMem addr = t.getMem addr :=
    ShrincsSignForsGenerationMemory.generation_outside hash 10 0 t addr (by omega) (Or.inl (by simpa using ha))
  have hnode : nodeAt (ShrincsSignForsGeneration.result hash (loaded sk msg)) 224 = nodeAt t 224 :=
    congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (congrArg₂ (fun hi lo : Word => hi ++ lo)
      (h 232#64 (by decide)) (h 224#64 (by decide)))
  exact hnode.trans ((ShrincsSignForsDecodeInputs.randomizer hash sk msg).trans
    (ShrincsSignForsRawSignature.randomness_field hash sk msg).symm)
end ShrincsGolfCandidate.ShrincsSignForsGeneratedFields
#print axioms ShrincsGolfCandidate.ShrincsSignForsGeneratedFields.fors
#print axioms ShrincsGolfCandidate.ShrincsSignForsGeneratedFields.randomness
