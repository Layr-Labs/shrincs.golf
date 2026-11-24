import ShrincsGolfCandidate.ShrincsSecurityFirstDigest
import ShrincsGolfCandidate.ShrincsPrivateSigning

/-! Expose the checked two-call first-signing comparison through the candidate's
actual ideal signer entry point. Signing may continue adaptively after the digest. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignerDigest
open ShrincsGolf SLHDSA OracleSpec OracleComp ShrincsPrivateCoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def suffix (randomness : ShrincsSha2.Node) (digest : SLHDSA.Bytes ShrincsSha2.params.m) :
    ShrincsCompactOracle.Program ShrincsCompact.Signature := do
  let core := ShrincsSha2.primitives.core
  let pk := ShrincsMachine.publicSeed
  let parts := splitDigest ShrincsSha2.params digest
  let forsSig ← ShrincsFullOracle.forsSignature core parts.md.toList
    (ShrincsBytes.unpack (0 : BitVec 128)) pk parts.forsAdrs
  let forsPk ← ShrincsFullOracle.publicProgram core
    (forsPkFromSigM core forsSig parts.md.toList pk parts.forsAdrs)
  let htSig ← ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core forsPk
    (ShrincsBytes.unpack (0 : BitVec 128)) pk parts
  return ShrincsCompact.signatureWire ⟨randomness,forsSig,htSig⟩

def afterDigest (r d : BitVec 256) : ShrincsPrivateSigning.SplitProgram ShrincsCompact.Signature :=
  ShrincsPrivateSigning.lower (suffix (ShrincsBytes.unpack (r.extractLsb' 0 128))
    (ShrincsBytes.unpack (d.extractLsb' 0 192)))

theorem after_randomizer (message : Message) (root : ShrincsSha2.Node) (r : BitVec 256) :
    ShrincsPrivateSigning.afterRandomness message root (ShrincsBytes.unpack (r.extractLsb' 0 128)) =
      ((query (spec := SplitSpec) (.inl (ShrincsSecurityDigestPrior.request root message r)) :
          ShrincsPrivateSigning.SplitProgram (BitVec 256)) >>= afterDigest r) := by
  unfold ShrincsPrivateSigning.afterRandomness
  change simulateQ ShrincsPrivateSigning.handler
    (ShrincsFullOracle.publicProgram _ (PublicHash.hmsg _ _ _ _ _) >>= suffix _) = _
  simp only [simulateQ_bind, ShrincsFullOracle.publicProgram, PublicHash.hmsg,
    simulateQ_HasQuery_query, ShrincsPrivateSigning.handler, ShrincsPrivateSigning.embed,
    ShrincsRawOracle.handler, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc]
  rfl

/-- The signed-message root computation is performed in its usual position,
followed by the two SHA2 randomizer/digest oracle coordinates and the actual
functional signing suffix. -/
theorem sign_prefix (message : Message) : ShrincsPrivateSigning.sign message =
    (do let root ← ShrincsPrivateSigning.root
        let r ← query (spec := SplitSpec) (.inr (.inr message))
        let d ← query (spec := SplitSpec) (.inl (ShrincsSecurityDigestPrior.request root message r))
        afterDigest r d) := by
  simp only [ShrincsPrivateSigning.sign, after_randomizer]

noncomputable def idealImpl : QueryImpl SplitSpec (StateT Cache ProbComp) :=
  fun q => ordinary false 0 (.inr q)

/-- The post-root signing interaction is precisely the local actual two-call
computation, for every continuation of the resulting signature and cache. -/
theorem actual_after_root {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (k : ShrincsCompact.Signature → Cache → ProbComp α) :
    ((simulateQ idealImpl ((query (spec := SplitSpec) (.inr (.inr m)) :
      ShrincsPrivateSigning.SplitProgram (BitVec 256)) >>= fun r =>
        ShrincsPrivateSigning.afterRandomness m root (ShrincsBytes.unpack (r.extractLsb' 0 128)))).run cache
      >>= fun result => k result.1 result.2) =
    ShrincsSecurityFirstDigest.first root m cache (fun r d c => do
      let result ← (simulateQ idealImpl (afterDigest r d)).run c
      k result.1 result.2) := by
  simp only [after_randomizer, simulateQ_bind, simulateQ_HasQuery_query,
    StateT.run_bind, ShrincsSecurityFirstDigest.first, idealImpl, bind_assoc]
  rfl

/-- Reprogramming the exact candidate signer after its root has been produced
preserves every continuation, with a charge only for matching past H_msg guesses. -/
theorem signer_after_root_le {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (prior : List Query) (fresh : cache (.inr (.inr m)) = none)
    (logged : ∀ q, cache (.inl q) ≠ none → q ∈ prior)
    (k : ShrincsCompact.Signature → Cache → ProbComp α) (event : α → Prop) :
    Pr[event | ((simulateQ idealImpl ((query (spec := SplitSpec) (.inr (.inr m)) :
      ShrincsPrivateSigning.SplitProgram (BitVec 256)) >>= fun r =>
        ShrincsPrivateSigning.afterRandomness m root (ShrincsBytes.unpack (r.extractLsb' 0 128)))).run cache
      >>= fun result => k result.1 result.2)] ≤
      Pr[event | ShrincsSecurityFirstDigest.programmed root m cache (fun r d c => do
        let result ← (simulateQ idealImpl (afterDigest r d)).run c
        k result.1 result.2)] + (ShrincsSecurityDigestPrior.priorCount root m prior : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  rw [actual_after_root]
  exact ShrincsSecurityFirstDigest.first_le_programmed root m cache prior fresh logged _ event

end ShrincsGolfCandidate.ShrincsSecuritySignerDigest
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignerDigest.sign_prefix
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignerDigest.actual_after_root

#print axioms ShrincsGolfCandidate.ShrincsSecuritySignerDigest.signer_after_root_le
