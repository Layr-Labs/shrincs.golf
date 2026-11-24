import ShrincsGolfCandidate.ShrincsSecurityXmssEndpoint
import ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport
import ShrincsGolfCandidate.ShrincsVerifyReferenceFormula
import ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
/-! Classify an accepted wire signature against the honest FORS and hypertree signatures for the verification digest itself. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestSignature
open SLHDSA SLHDSA.GeneralHypertree ShrincsWotsSecurity ShrincsGolf
open ShrincsSecurityRecoveryTransport ShrincsSecurityLayerTrajectory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000
abbrev Node := ShrincsSha2.Node
abbrev FSig (hash : Hash) := ShrincsSecurityForsEndpoint.Sig hash
abbrev HSig (hash : Hash) := Signature ShrincsSha2.validated (rawPrimitives hash).core
abbrev Parts := DigestParts ShrincsSha2.params

def forestKey (hash : Hash) (p : Parts) (f : FSig hash) :=
  forsPkFromSig (rawPrimitives hash) f p.md.toList ShrincsMachine.publicSeed p.forsAdrs

def honestForest (hash : Hash) (secret : SecretKey) (p : Parts) : FSig hash :=
  forsSign (rawPrimitives hash) p.md.toList (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed p.forsAdrs

def honestHypertree (hash : Hash) (secret : SecretKey) (p : Parts) : HSig hash :=
  GeneralHypertree.sign ShrincsSha2.validated (rawPrimitives hash) (forestKey hash p (honestForest hash secret p))
    (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed p

def trajectory (hash : Hash) (p : Parts) (m : Node) (s : HSig hash) :=
  components ShrincsSha2.validated (rawPrimitives hash) ShrincsMachine.publicSeed (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl) m s

def LayerHit (hash : Hash) (p : Parts) (actual honest : Node) (s s' : HSig hash) : Prop :=
  ∃ q ∈ trajectory hash p actual s, ∃ t ∈ trajectory hash p honest s', q.pos=t.pos ∧
    ShrincsSecurityXmssEndpoint.result hash ShrincsMachine.publicSeed q.pos.toAdrs q.pos.leaf.val q.message t.message q.sig t.sig

def ForestHit (hash : Hash) (p : Parts) (f f' : FSig hash) : Prop :=
  let roots := ShrincsForsSecurity.recoveredRoots (rawPrimitives hash) ShrincsMachine.publicSeed p.forsAdrs p.md.toList
  ShrincsSecurityForsEndpoint.Hit hash ShrincsMachine.publicSeed (forsPkAdrs p.forsAdrs) (roots f).toList (roots f').toList ∨
    ∃ i, ShrincsSecurityForsEndpoint.SelectedHit hash ShrincsMachine.publicSeed p.forsAdrs p.md.toList f f' i

def Outcome (hash : Hash) (secret : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash) : Prop :=
  let f' := honestForest hash secret p
  let s' := honestHypertree hash secret p
  (f=f' ∧ s=s') ∨ ForestHit hash p f f' ∨ LayerHit hash p (forestKey hash p f) (forestKey hash p f') s s'

private theorem layer_hit (hash : Hash) (p : Parts) (m m' : Node) (s s' : HSig hash)
    (diff : (m,s) ≠ (m',s'))
    (same : pkFromSig ShrincsSha2.validated (rawPrimitives hash) m s ShrincsMachine.publicSeed p =
      pkFromSig ShrincsSha2.validated (rawPrimitives hash) m' s' ShrincsMachine.publicSeed p) : LayerHit hash p m m' s s' := by
  rw [pkFromSig_eq_recoverFromPosition,pkFromSig_eq_recoverFromPosition] at same
  obtain ⟨q,hq,t,ht,hp,hd,he⟩ := locate ShrincsSha2.validated (rawPrimitives hash) ShrincsMachine.publicSeed
    (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl) m m' s s' diff same
  change xmssPkFromSig _ q.pos.leaf.val q.sig q.message _ q.pos.toAdrs = xmssPkFromSig _ t.pos.leaf.val t.sig t.message _ t.pos.toAdrs at he
  rw [← hp] at he
  exact ⟨q,hq,t,ht,hp,ShrincsSecurityXmssEndpoint.classify hash ShrincsMachine.publicSeed q.pos.toAdrs q.pos.leaf.val q.message t.message q.sig t.sig hd he⟩

theorem typed (hash : Hash) (secret : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash)
    (accept : pkFromSig ShrincsSha2.validated (rawPrimitives hash) (forestKey hash p f) s ShrincsMachine.publicSeed p =
      GeneralHypertree.root ShrincsSha2.validated (rawPrimitives hash) (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed) : Outcome hash secret p f s := by
  let f' := honestForest hash secret p
  let s' := honestHypertree hash secret p
  by_cases eq : (forestKey hash p f,s) = (forestKey hash p f',s')
  · have fs : forestKey hash p f = forestKey hash p f' := congrArg Prod.fst eq
    have hs : s = s' := congrArg Prod.snd eq
    have trust := forsPkFromSig_forsSign (rawPrimitives hash) p.md.toList (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed p.forsAdrs
    rcases ShrincsSecurityForsEndpoint.field hash (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed p.forsAdrs p.md.toList f (fs.trans trust) with known | hit
    · exact Or.inl ⟨known,hs⟩
    · exact Or.inr (Or.inl hit)
  · exact Or.inr (Or.inr (layer_hit hash p _ _ s s' eq (accept.trans (pkFromSig_sign ShrincsSha2.validated
      (rawPrimitives hash) (forestKey hash p f') (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed p).symm)))

def pk (hash : Hash) (secret : SecretKey) : PublicKey := evalWithAnswerFn hash (ShrincsRawOracle.keygen ShrincsMachine.publicSeed secret)

def parts (hash : Hash) (secret : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) : Parts :=
  ShrincsForsRefinement.digestParts (ShrincsForsLoopSetup.digestAnswer hash m (pk hash secret) sig)

def wireForest (hash : Hash) (sig : ShrincsGolf.Bytes 5776) : FSig hash :=
  (ShrincsSignatureSlices.decode sig).fors.map (treeSig ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))

def wireHypertree (hash : Hash) (sig : ShrincsGolf.Bytes 5776) : HSig hash :=
  (ShrincsSignatureSlices.decode sig).hypertree.map (xmssSig ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash))

private theorem reindex (hash : Hash) (secret : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) :
    ShrincsVerifyReferenceFormula.root hash m (pk hash secret) sig =
    pkFromSig ShrincsSha2.validated (rawPrimitives hash) (forestKey hash (parts hash secret m sig) (wireForest hash sig))
      (wireHypertree hash sig) ShrincsMachine.publicSeed (parts hash secret m sig) := by
  unfold ShrincsVerifyReferenceFormula.root
  rw [hypertree ShrincsSha2.validated ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash),forest ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)]
  rfl

private theorem public_key (hash : Hash) (secret : SecretKey) : ShrincsBytes.unpack (pk hash secret) = GeneralHypertree.root
    ShrincsSha2.validated (rawPrimitives hash) (ShrincsCompact.secretSeed secret) ShrincsMachine.publicSeed := by
  rw [pk,ShrincsKeygenReferenceRoot.keygen_root,ShrincsBytes.unpack_pack,root_eq_xmssRoot]
  rfl

theorem wire (hash : Hash) (secret : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776)
    (accepted : evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m (pk hash secret) sig) = true) :
    Outcome hash secret (parts hash secret m sig) (wireForest hash sig) (wireHypertree hash sig) := by
  rw [ShrincsVerifyReferenceFormula.raw_formula,decide_eq_true_eq] at accepted
  exact typed hash secret _ _ _ ((reindex hash secret m sig).symm.trans (accepted.trans (public_key hash secret)))
end ShrincsGolfCandidate.ShrincsSecurityDigestSignature
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestSignature.wire
