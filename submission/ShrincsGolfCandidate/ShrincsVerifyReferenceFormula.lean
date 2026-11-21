import ShrincsGolfCandidate.ShrincsForsLoaded

/-! The functional verifier's acceptance predicate for a fixed raw hash function. -/
namespace ShrincsGolfCandidate.ShrincsVerifyReferenceFormula
open ShrincsGolf
open ShrincsForsAuthRecovery (publicPrimitives)
open ShrincsForsRefinement (digestParts)
open ShrincsForsLoopSetup (digestAnswer)
open ShrincsSignatureSlices (decode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def root (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) : ShrincsSha2.Node :=
  let parts := digestParts (digestAnswer hash message pk bits)
  SLHDSA.GeneralHypertree.pkFromSig ShrincsSha2.validated (publicPrimitives hash)
    (SLHDSA.forsPkFromSig (publicPrimitives hash) (decode bits).fors parts.md.toList
      ShrincsMachine.publicSeed parts.forsAdrs)
    (decode bits).hypertree ShrincsMachine.publicSeed parts

theorem public_digest (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    (publicPrimitives hash).Hmsg (decode bits).randomness ShrincsMachine.publicSeed
      (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList =
      ShrincsBytes.unpack ((digestAnswer hash message pk bits).extractLsb' 0 192) := rfl

theorem address_eq (a : BitVec 256) :
    ShrincsBoundedAddress.address 0 (ShrincsForsLoaded.treeBits a) 3
      (ShrincsForsLoaded.leafBits a) 0 0 = (digestParts a).forsAdrs := by
  have ht : (digestParts a).idxTree.val < 2^36 := (digestParts a).idxTree.isLt
  have hl : (digestParts a).idxLeaf.val < 2^9 := (digestParts a).idxLeaf.isLt
  simp only [ShrincsBoundedAddress.address, ShrincsForsLoaded.treeBits, ShrincsForsLoaded.leafBits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hl,
    SLHDSA.DigestParts.forsAdrs, SLHDSA.Adrs.setTreeAddress, SLHDSA.Adrs.setTypeAndClear,
    SLHDSA.Adrs.setKeyPairAddress, SLHDSA.Adrs.zero, SLHDSA.AddrType.toCode]
  rfl

theorem interpreted_verify (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed message pk bits) =
      SLHDSA.GeneralScheme.verifyInternal ShrincsSha2.validated (publicPrimitives hash)
        (ShrincsBytes.unpack message).toList (decode bits)
        (ShrincsCompact.publicKey ShrincsMachine.publicSeed pk) := by
  change simulateQ hash (ShrincsRawOracle.lower
    (ShrincsCompactOracle.verify ShrincsMachine.publicSeed message pk bits)) = _
  rw [ShrincsRawOracle.interpret_lower, ShrincsCompactOracle.verify, ShrincsFullOracle.verify,
    ShrincsFullOracle.FixedAnswer.public_interpret]
  rfl

theorem reference_formula (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    SLHDSA.GeneralScheme.verifyInternal ShrincsSha2.validated (publicPrimitives hash)
      (ShrincsBytes.unpack message).toList (decode bits)
      (ShrincsCompact.publicKey ShrincsMachine.publicSeed pk) =
      decide (root hash message pk bits = ShrincsBytes.unpack pk) := by
  simp only [SLHDSA.GeneralScheme.verifyInternal, SLHDSA.GeneralScheme.verifyInternalM,
    SLHDSA.PublicHash.impl_withPublicHash, simulateQ_bind,
    SLHDSA.simulateQ_forsPkFromSigM_withPublicHash,
    SLHDSA.GeneralHypertree.simulateQ_verifyM_withPublicHash,
    SLHDSA.PublicHash.hmsg, simulateQ_HasQuery_query]
  change SLHDSA.GeneralHypertree.verify ShrincsSha2.validated (publicPrimitives hash)
    (SLHDSA.forsPkFromSig (publicPrimitives hash) (decode bits).fors
      (SLHDSA.splitDigest ShrincsSha2.params
        ((publicPrimitives hash).Hmsg (decode bits).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)).md.toList
      ShrincsMachine.publicSeed
      (SLHDSA.splitDigest ShrincsSha2.params
        ((publicPrimitives hash).Hmsg (decode bits).randomness ShrincsMachine.publicSeed
          (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList)).forsAdrs)
    (decode bits).hypertree ShrincsMachine.publicSeed
    (SLHDSA.splitDigest ShrincsSha2.params
      ((publicPrimitives hash).Hmsg (decode bits).randomness ShrincsMachine.publicSeed
        (ShrincsBytes.unpack pk) (ShrincsBytes.unpack message).toList))
    (ShrincsBytes.unpack pk) = _
  rw [public_digest, SLHDSA.GeneralHypertree.verify_eq_decide]
  rfl

theorem raw_formula (hash : Hash) (message : Message) (pk : PublicKey) (bits : Bytes 5776) :
    evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed message pk bits) =
      decide (root hash message pk bits = ShrincsBytes.unpack pk) :=
  (interpreted_verify hash message pk bits).trans (reference_formula hash message pk bits)

end ShrincsGolfCandidate.ShrincsVerifyReferenceFormula
#print axioms ShrincsGolfCandidate.ShrincsVerifyReferenceFormula.raw_formula
