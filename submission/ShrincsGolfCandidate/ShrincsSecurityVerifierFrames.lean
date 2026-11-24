import ShrincsGolfCandidate.ShrincsSecurityDigestSignature
import ShrincsGolfCandidate.ShrincsSecurityCircuitTrees
/-! Frames reached in the FORS, WOTS and XMSS computations of this verifier invocation. -/
namespace ShrincsGolfCandidate.ShrincsSecurityVerifierFrames
open ShrincsGolf SLHDSA ShrincsWotsSecurity ShrincsSecurityDigestSignature ShrincsSecurityClimbQueries ShrincsSecurityLayerTrajectory
open ShrincsSecurityHashSites (Site address payload)
open ShrincsSecurityCircuitWots (pub secrets label)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def frame (hash : Hash) (a : Adrs) (xs : List Node) : Query :=
  ShrincsRawOracle.request (.publicHash (.thash pub ((rawPrimitives hash).adrsToKey a) xs))

def Reached (hash : Hash) (p : Parts) (f : FSig hash) (s : HSig hash) (q : Query) : Prop :=
  let start := forestKey hash p f
  q = frame hash (forsPkAdrs p.forsAdrs) (ShrincsForsSecurity.recoveredRoots (rawPrimitives hash) pub p.forsAdrs p.md.toList f).toList ∨
  (∃ i : Fin 10, q = frame hash (forsNodeAdrs p.forsAdrs 0 (ShrincsForsSecurity.index (p:=ShrincsSha2.params) p.md.toList i)) [f[i.val].sk]) ∨
  (∃ i : Fin 10, ∃ c ∈ ShrincsSecurityForsEndpoint.pathCalls (rawPrimitives hash) pub p.forsAdrs p.md.toList f i,
    q = frame hash (forsNodeAdrs p.forsAdrs c.height c.index) [c.left,c.right]) ∨
  ∃ t ∈ trajectory hash p start s, let a := wotsLeafAdrs t.pos.toAdrs t.pos.leaf.val
    q = frame hash (wotsPkAdrs a) (wotsPkFromSigTops (rawPrimitives hash) t.sig.wots t.message pub a).toList ∨
    (∃ i : Fin 35, ∃ j, chainStepsCore (rawPrimitives hash).core t.message i.val ≤ j ∧ j<15 ∧ q = frame hash
      ((wotsChainAdrs a i.val).setHashAddress j) [ShrincsSecurityWotsEndpoint.value hash pub a t.message t.sig.wots i j]) ∨
    ∃ c ∈ ShrincsSecurityXmssEndpoint.path hash pub t.pos.toAdrs t.pos.leaf.val t.message t.sig,
      q = frame hash (xmssNodeAdrs t.pos.toAdrs c.height c.index) [c.left,c.right]

def canonical (hash : Hash) (sk : SecretKey) (v : Site) : List Node :=
  let sec := secrets hash (ShrincsCompact.secretSeed sk)
  payload sec (ShrincsSecurityHashCircuit.row hash sec) v

def residual (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash) : Prop :=
  ∃ v : Site, ∃ xs : List Node, let q := frame hash (address v) xs
    Reached hash p f s q ∧ xs ≠ canonical hash sk v ∧ ShrincsSecurityHashSites.low (hash q) = label hash (ShrincsCompact.secretSeed sk) v

theorem residual_of_hit (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash) (v : Site) (a : Adrs) (xs ys : List Node)
    (ha : a = address v) (hy : ys=canonical hash sk v) (hit : ShrincsSecurityForsEndpoint.Hit hash pub a xs ys)
    (call : Reached hash p f s (frame hash a xs)) : residual hash sk p f s := by
  subst a ys
  obtain ⟨hne,he⟩ := hit
  refine ⟨v,xs,call,fun eq => hne (congrArg (frame hash (address v)) eq),?_⟩
  have same : ShrincsSecurityHashSites.low (hash (frame hash (address v) xs)) =
    ShrincsSecurityHashSites.low (hash (frame hash (address v) (canonical hash sk v))) := congrArg (@ShrincsBytes.unpack 16) he
  refine same.trans ?_
  have eqn := ShrincsSecurityHashCircuit.query_value hash (secrets hash (ShrincsCompact.secretSeed sk)) v
  rw [frame]
  change ShrincsSecurityHashSites.low (hash (ShrincsRawOracle.request (.publicHash (.thash pub
    (ShrincsSha2.primitives.core.adrsToKey (address v)) (canonical hash sk v))))) = _
  rw [ShrincsSecurityCircuitWots.address_key]
  exact congrArg ShrincsSecurityHashSites.low eqn.symm
end ShrincsGolfCandidate.ShrincsSecurityVerifierFrames
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifierFrames.residual_of_hit
