import ShrincsGolfCandidate.ShrincsSecurityDigestPacked

/-! Identify the uniformly distributed bit fields with the typed SHA2
message-digest parser called by the candidate signer and verifier. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
open ShrincsSecurityDigestUniform LegacyGolf OracleComp
set_option backward.isDefEq.respectTransparency false

abbrev digest (a : BitVec 256) := SLHDSA.splitDigest ShrincsSha2.params
  (ShrincsBytes.unpack (a.extractLsb' 0 184))

theorem tree (a : BitVec 256) : (digest a).idxTree.val = (parse a).1.1.toNat := by
  rw [digest, ShrincsDigestPosition.tree_spec, ShrincsDigestPosition.treeWord_extract184]
  simp (disch := decide) only [parse, ShrincsVerifyDigest.treeWord, Nat.zero_add,
    BitVec.toNat_setWidth_of_le, BitVec.toNat_setWidth, Nat.mod_mod]

theorem leaf (a : BitVec 256) : (digest a).idxLeaf.val = (parse a).1.2.toNat := by
  rw [digest, ShrincsDigestPosition.leaf_spec, ShrincsDigestPosition.leafWord_extract184]
  simp (disch := decide) only [parse, ShrincsVerifyDigest.leafWord, Nat.zero_add,
    BitVec.toNat_setWidth_of_le, BitVec.toNat_setWidth, Nat.mod_mod]

theorem index (a : BitVec 256) (i : Fin 8) :
    SLHDSA.forsIdx ShrincsSha2.params (digest a).md.toList i.val = ((parse a).2 i).toNat := by
  rw [digest, ShrincsForsParsing.fors_index_spec]
  simp only [ShrincsForsIndices.indexBits, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32), parse]

end ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.tree
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.leaf
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSemantics.index
