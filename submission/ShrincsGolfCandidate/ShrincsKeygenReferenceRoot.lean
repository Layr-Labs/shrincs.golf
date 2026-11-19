import ShrincsGolfCandidate.ShrincsKeygenLeafRefinement
/-! The functional key generator returns the reference XMSS root. -/
namespace ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
open ShrincsGolf OracleComp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem keygen_root (hash : Hash) (publicSeed : ShrincsSha2.Node) (sk : SecretKey) :
    evalWithAnswerFn hash (ShrincsRawOracle.keygen publicSeed sk) =
      ShrincsBytes.pack (SLHDSA.xmssRoot (ShrincsWotsSecurity.rawPrimitives hash)
        (ShrincsCompact.secretSeed sk) publicSeed (ShrincsKeygenEncoding.address 0 0 0 0)) := by
  change simulateQ hash (ShrincsRawOracle.keygen publicSeed sk) = _
  rw [ShrincsRawOracle.keygen, ShrincsRawOracle.interpret_lower]
  simp only [ShrincsCompactOracle.keygen, ShrincsFullOracle.keygen, simulateQ_bind,
    simulateQ_pure, ShrincsFullOracle.FixedAnswer.xmssRoot_interpret]
  rfl
end ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
#print axioms ShrincsGolfCandidate.ShrincsKeygenReferenceRoot.keygen_root
