import ShrincsGolfCandidate.ShrincsSecurityDigestSignature
import ShrincsGolfCandidate.ShrincsSignRawHypertreeField
/-! A real signing answer carries exactly the two reference fields for its public digest coordinate. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignedDigestFields
open ShrincsGolf SLHDSA ShrincsWotsSecurity ShrincsSecurityDigestSignature ShrincsSecurityRecoveryTransport
open ShrincsSignForsRawSignature (signature randomness keys key_parts)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000

abbrev answer (hash : Hash) (sk : SecretKey) (m : Message) : ShrincsGolf.Bytes 5776 :=
  evalWithAnswerFn hash (ShrincsRawOracle.sign ShrincsMachine.publicSeed sk m)

def coordinate (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) : Query :=
  ShrincsRawOracle.request (.publicHash (.hmsg (ShrincsSignatureSlices.decode bits).randomness ShrincsMachine.publicSeed
    (ShrincsBytes.unpack (pk hash sk)) (ShrincsBytes.unpack m).toList))

theorem parts_at (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) :
    parts hash sk m bits = ShrincsForsRefinement.digestParts (hash (coordinate hash sk m bits)) := rfl

theorem signed_parts (hash : Hash) (sk : SecretKey) (m : Message) :
    parts hash sk m (answer hash sk m) = ShrincsSignRawHypertreeField.parts hash sk m := by
  let bits := answer hash sk m
  let a := ShrincsSignForsDecodeEntry.digestAnswer hash (ShrincsSignLoadedInputs.loaded sk m)
  have hv := ShrincsVerifyReferenceFormula.public_digest hash m (pk hash sk) bits
  have hs := ShrincsSignForsRawSignature.digest hash sk m
  rw [(key_parts hash sk).2.2.2] at hs
  have hr : (ShrincsSignatureSlices.decode bits).randomness = randomness hash sk m := ShrincsSignForsRawSignature.randomness_field hash sk m
  rw [hr] at hv
  exact congrArg (splitDigest ShrincsSha2.params) (hv.symm.trans hs)

private theorem reverse_fors {p : Params} (core : CorePrimitives p) (handler : QueryImpl (ShrincsFullOracle.spec core) Id)
    (s : ForsSigCore p (ShrincsFullOracle.FixedAnswer.primitives core handler).core) :
    (Vector.ofFn (fun i : Fin p.k => (⟨s[i.val].sk,s[i.val].auth⟩ : ForsTreeSigCore p core))).map (treeSig core handler) = s := by
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map,Vector.getElem_ofFn]
  rfl

theorem forest_field (hash : Hash) (sk : SecretKey) (m : Message) :
    wireForest hash (answer hash sk m) = honestForest hash sk (parts hash sk m (answer hash sk m)) := by
  rw [signed_parts]
  change (signature hash sk m).fors.map _ = _
  rw [ShrincsSignForsRawSignature.fors_field]
  exact reverse_fors _ _ _

private theorem reverse_xmss {p : Params} (core : CorePrimitives p) (handler : QueryImpl (ShrincsFullOracle.spec core) Id)
    {n : Nat} (s : Vector (XmssSig p (ShrincsFullOracle.FixedAnswer.primitives core handler).core) n) :
    (s.map (ShrincsFullOracle.FixedAnswer.originalXmss core handler)).map (xmssSig core handler) = s := by
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map,Vector.getElem_map]; rfl

theorem hypertree_field (hash : Hash) (sk : SecretKey) (m : Message) :
    wireHypertree hash (answer hash sk m) = honestHypertree hash sk (parts hash sk m (answer hash sk m)) := by
  let p := ShrincsSignRawHypertreeField.parts hash sk m
  have hf := forest_field hash sk m
  rw [signed_parts] at hf ⊢
  have hm : ShrincsSignRawHypertreeField.message hash sk m = forestKey hash p (honestForest hash sk p) := by
    have ht := forest ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash) (signature hash sk m).fors
      p.md.toList ShrincsMachine.publicSeed p.forsAdrs
    exact ht.trans (congrArg (forestKey hash p) hf)
  change (signature hash sk m).hypertree.map _ = _
  rw [ShrincsSignRawHypertreeField.hypertree_field,hm]
  exact reverse_xmss _ _ _
end ShrincsGolfCandidate.ShrincsSecuritySignedDigestFields
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignedDigestFields.forest_field
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignedDigestFields.hypertree_field
