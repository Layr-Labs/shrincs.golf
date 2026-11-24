import ShrincsGolfCandidate.ShrincsSecurityPreplantHalves
import ShrincsGolfCandidate.ShrincsSecurityCircuitTrees
import ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
import ShrincsGolfCandidate.ShrincsSecuritySignerDigest
/-! Evaluate honest split-oracle computations by one raw hash. Only the actual internally keyed secret-seed PRF frames at key zero are redirected. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHonestSplit
open ShrincsGolf OracleComp OracleSpec
open ShrincsPrivateEncoding (Input)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHashSites
open ShrincsSecurityDomainRates (tag)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12288

abbrev Answer := QueryImpl ShrincsPrivateCoupling.SplitSpec Id

noncomputable def merged (f : Answer) : Hash := fun q =>
  match ShrincsPrivateEncoding.decode 0 q with
  | some (.inl addr) => f (.inr (.inl addr))
  | _ => f (.inl q)

theorem prf (f : Answer) (a : ShrincsSecretPrfEncoding.Address) :
    merged f (ShrincsPrivateEncoding.request 0 (.inl a)) = f (.inr (.inl a)) := by simp [merged]

theorem other (f : Answer) (q : Query) (h : tag q ≠ 1) : merged f q = f (.inl q) := by
  unfold merged
  cases hc : ShrincsPrivateEncoding.decode 0 q with
  | none => rfl
  | some inp =>
    cases inp with
    | inr m => rfl
    | inl a =>
      rw [←(ShrincsPrivateEncoding.decode_some_iff _ _ _).1 hc] at h
      exact (h (ShrincsSecretPrfEncoding.request_domain _ _ a)).elim

private theorem embedded (f : Answer) (q : ShrincsRawOracle.TypedRequest)
    (h : tag (ShrincsRawOracle.request q) ≠ 1) :
    evalWithAnswerFn f (ShrincsPrivateSigning.embed (ShrincsRawOracle.handler q)) =
    evalWithAnswerFn (merged f) (ShrincsRawOracle.handler q) := by
  change simulateQ f (simulateQ _ (ShrincsRawOracle.output q <$> query (spec := HashSpec) (ShrincsRawOracle.request q))) =
    simulateQ (merged f) (ShrincsRawOracle.output q <$> query (spec := HashSpec) (ShrincsRawOracle.request q))
  simp only [simulateQ_map,simulateQ_HasQuery_query]
  change ShrincsRawOracle.output q (f (.inl (ShrincsRawOracle.request q))) =
    ShrincsRawOracle.output q (merged f (ShrincsRawOracle.request q))
  rw [other _ _ h]

private theorem handler (f : Answer) (q : ShrincsRawOracle.TypedRequest) :
    evalWithAnswerFn f (ShrincsPrivateSigning.handler q) =
    evalWithAnswerFn (merged f) (simulateQ (ShrincsPrivateSigning.realize 0) (ShrincsPrivateSigning.handler q)) := by
  cases q with
  | publicHash q =>
    rw [ShrincsPrivateSigning.handler,ShrincsPrivateSigning.realize_embed]
    apply embedded
    change (ShrincsOracleWire.domainOf _).toNat % 4 ≠ 1
    rw [ShrincsRawEncoding.kind_request]
    cases q <;> simp [ShrincsRawEncoding.kind]
  | prfmsg key r m =>
    rw [ShrincsPrivateSigning.handler,ShrincsPrivateSigning.realize_embed]
    apply embedded
    rw [tag,ShrincsRawEncoding.kind_request]; exact (by decide : (2 : Nat) ≠ 1)
  | prf pk sk a =>
    change simulateQ f (ShrincsPrivateSigning.handler (.prf pk sk a)) =
      simulateQ (merged f) (simulateQ (ShrincsPrivateSigning.realize 0) (ShrincsPrivateSigning.handler (.prf pk sk a)))
    simp only [ShrincsPrivateSigning.handler,simulateQ_bind,simulateQ_pure,simulateQ_HasQuery_query,
      ShrincsPrivateSigning.realize,ShrincsPrivateEncoding.wire,prf]

theorem lower {α : Type} (f : Answer) (p : ShrincsCompactOracle.Program α) :
    evalWithAnswerFn f (ShrincsPrivateSigning.lower p) =
    evalWithAnswerFn (merged f) (simulateQ (ShrincsPrivateSigning.realize 0) (ShrincsPrivateSigning.lower p)) := by
  change simulateQ f (simulateQ ShrincsPrivateSigning.handler p) =
    simulateQ (merged f) (simulateQ (ShrincsPrivateSigning.realize 0) (simulateQ ShrincsPrivateSigning.handler p))
  simp only [←QueryImpl.simulateQ_compose]
  congr 1
  funext q
  exact handler f q

theorem keygen (f : Answer) :
    evalWithAnswerFn f ShrincsPrivateSigning.keygen =
    evalWithAnswerFn (merged f) (ShrincsRawOracle.keygen ShrincsMachine.publicSeed 0) := by
  rw [←ShrincsPrivateSigning.realize_keygen]
  simp only [ShrincsPrivateSigning.keygen,simulateQ_map,evalWithAnswerFn_map]
  exact congrArg ShrincsBytes.pack (lower f _)

abbrev top : ShrincsSecurityHashSites.Site := ShrincsSecurityCircuitTrees.xmssSite 4 0 9 (by decide) 0

theorem root (f : Answer) :
    evalWithAnswerFn f ShrincsPrivateSigning.root =
    ShrincsSecurityCircuitWots.label (merged f) (ShrincsCompact.secretSeed 0) top := by
  have h := keygen f
  rw [ShrincsPrivateSigning.keygen,evalWithAnswerFn_map,ShrincsKeygenReferenceRoot.keygen_root,
    SLHDSA.xmssRoot_eq_node,SLHDSA.xmssNode_eq_merkleRoot] at h
  rw [top,ShrincsSecurityCircuitTrees.xmss _ _ _ _ 9 _ _ (by decide)]
  have e := congrArg ShrincsBytes.unpack h
  simp only [ShrincsBytes.unpack_pack] at e
  exact e

end ShrincsGolfCandidate.ShrincsSecurityHonestSplit
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestSplit.root
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestSplit.lower
