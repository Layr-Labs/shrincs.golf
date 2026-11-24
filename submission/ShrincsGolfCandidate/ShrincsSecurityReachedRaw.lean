import ShrincsGolfCandidate.ShrincsSecurityVerifierTraceTransport
import ShrincsGolfCandidate.ShrincsSecurityForsQueryPath
import ShrincsGolfCandidate.ShrincsSecurityLayerQueryPath
import ShrincsGolfCandidate.ShrincsSecurityVerifierFrames
/-! Each classified verification frame really occurs in the raw oracle computation started from the submitted bit string. -/
namespace ShrincsGolfCandidate.ShrincsSecurityReachedRaw
open ShrincsGolf SLHDSA OracleComp ShrincsSecurityDigestSignature ShrincsSecurityQueryPath ShrincsSecurityLayerTrajectory
open ShrincsSecurityVerifierTraceTransport
open ShrincsSecurityVerifierFrames (Reached frame)
open ShrincsSecurityPublicVerifierPath (core Public prim handler)
open ShrincsSecurityCircuitWots (pub)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

private theorem impl (hash : Hash) : PublicHash.impl (prim hash) = handler hash := by funext q; cases q <;> rfl

private theorem in_forest (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (a : Adrs) (xs : List Node)
    (h : let p := parts hash sk m bits; ShrincsSecurityForsQueryPath.localQuery (prim hash) pub p.forsAdrs p.md.toList
      (ShrincsSignatureSlices.decode bits).fors (.thash pub ((prim hash).adrsToKey a) xs)) :
    VerifiedQuery hash m (pk hash sk) bits (frame hash a xs) := by
  apply ShrincsSecurityPublicVerifierPath.include_fors _ _ _ _ (.thash pub ((prim hash).adrsToKey a) xs)
  have mem := ShrincsSecurityForsQueryPath.fors_mem _ _ _ _ _ _ h
  rw [impl hash] at mem
  exact mem

private theorem in_layers (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (a : Adrs) (xs : List Node)
    (c : Component ShrincsSha2.validated (prim hash))
    (hc : let p := parts hash sk m bits; c ∈ components ShrincsSha2.validated (prim hash) pub (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl)
      (forestKey hash p (wireForest hash bits)) (ShrincsSignatureSlices.decode bits).hypertree)
    (h : ShrincsSecurityLayerQueryPath.localQuery (prim hash) pub c.pos.toAdrs c.pos.leaf.val c.sig c.message (.thash pub ((prim hash).adrsToKey a) xs)) :
    VerifiedQuery hash m (pk hash sk) bits (frame hash a xs) := by
  apply ShrincsSecurityPublicVerifierPath.include_layers _ _ _ _ (.thash pub ((prim hash).adrsToKey a) xs)
  have mem := ShrincsSecurityLayerQueryPath.layers ShrincsSha2.validated (prim hash) pub _ 5 _ _ _ c _ hc h
  rw [impl hash] at mem
  exact mem

attribute [local irreducible] chain wotsPkFromSigTops ShrincsForsSecurity.recoveredRoots ShrincsSecurityClimbQueries.calls components parts forestKey ShrincsRawOracle.request

private theorem forest_roots (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) :
    let p := parts hash sk m bits
    VerifiedQuery hash m (pk hash sk) bits (frame hash (forsPkAdrs p.forsAdrs) (ShrincsForsSecurity.recoveredRoots (ShrincsWotsSecurity.rawPrimitives hash) pub p.forsAdrs p.md.toList (wireForest hash bits)).toList) := by
  dsimp only
  apply in_forest hash sk m bits _ _; left
  have e := roots core (ShrincsRawOracle.answers hash) pub (parts hash sk m bits).forsAdrs (parts hash sk m bits).md.toList (ShrincsSignatureSlices.decode bits).fors
  rw [e]; rfl

private theorem forest_leaf (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (i : Fin 10) :
    let p := parts hash sk m bits
    VerifiedQuery hash m (pk hash sk) bits (frame hash (forsNodeAdrs p.forsAdrs 0 (ShrincsForsSecurity.index (p:=ShrincsSha2.params) p.md.toList i)) [(wireForest hash bits)[i.val].sk]) := by
  dsimp only; apply in_forest hash sk m bits _ _; right; left; refine ⟨i,?_⟩; simp only [wireForest,Vector.getElem_map,ShrincsSecurityRecoveryTransport.treeSig]

private theorem forest_node (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (i : Fin 10) (c : ShrincsSecurityClimbQueries.Call Node)
    (h : let p := parts hash sk m bits; c ∈ ShrincsSecurityForsEndpoint.pathCalls (ShrincsWotsSecurity.rawPrimitives hash) pub p.forsAdrs p.md.toList (wireForest hash bits) i) :
    VerifiedQuery hash m (pk hash sk) bits (frame hash (forsNodeAdrs (parts hash sk m bits).forsAdrs c.height c.index) [c.left,c.right]) := by
  apply in_forest hash sk m bits _ _; right; right; refine ⟨i,c,?_,rfl⟩
  exact (forest_path core (ShrincsRawOracle.answers hash) pub _ _ (ShrincsSignatureSlices.decode bits).fors i) ▸ h

private theorem layer_frame (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (q : Query) (c : Component ShrincsSha2.validated (prim hash))
    (hc : let p := parts hash sk m bits; c ∈ components ShrincsSha2.validated (prim hash) pub (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl) (forestKey hash p (wireForest hash bits)) (ShrincsSignatureSlices.decode bits).hypertree)
    (h : let t := convert ShrincsSha2.validated core (ShrincsRawOracle.answers hash) c
         let a := wotsLeafAdrs t.pos.toAdrs t.pos.leaf.val
         q=frame hash (wotsPkAdrs a) (wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash) t.sig.wots t.message pub a).toList ∨
         (∃ i : Fin 35, ∃ j, chainStepsCore (ShrincsWotsSecurity.rawPrimitives hash).core t.message i.val ≤ j ∧ j<15 ∧ q = frame hash ((wotsChainAdrs a i.val).setHashAddress j) [ShrincsSecurityWotsEndpoint.value hash pub a t.message t.sig.wots i j]) ∨
         ∃ d ∈ ShrincsSecurityXmssEndpoint.path hash pub t.pos.toAdrs t.pos.leaf.val t.message t.sig, q=frame hash (xmssNodeAdrs t.pos.toAdrs d.height d.index) [d.left,d.right]) : VerifiedQuery hash m (pk hash sk) bits q := by
  let a := wotsLeafAdrs c.pos.toAdrs c.pos.leaf.val
  let ans := ShrincsRawOracle.answers hash
  rcases h with rfl | ⟨i,j,lo,hi,rfl⟩ | ⟨d,hd,rfl⟩
  · apply in_layers hash sk m bits _ _ c hc; left; left; rw [tops core ans pub a c.sig.wots c.message]; rfl
  · apply in_layers hash sk m bits _ _ c hc; left; right; refine ⟨i,j,lo,hi,?_⟩
    exact congrArg (fun x : Node => PublicHashQuery.thash pub ((prim hash).adrsToKey ((wotsChainAdrs a i.val).setHashAddress j)) [x])
      (ShrincsFullOracle.FixedAnswer.chain_public_eq core ans pub _ _ _ _).symm
  · apply in_layers hash sk m bits _ _ c hc; right; refine ⟨d,?_,rfl⟩
    exact (nodes core ans pub c.pos.toAdrs c.pos.leaf.val c.sig c.message) ▸ hd

theorem member (hash : Hash) (sk : SecretKey) (m : Message) (bits : ShrincsGolf.Bytes 5776) (q : Query)
    (hr : Reached hash (parts hash sk m bits) (wireForest hash bits) (wireHypertree hash bits) q) : VerifiedQuery hash m (pk hash sk) bits q := by
  let p := parts hash sk m bits
  rcases hr with rfl | ⟨i,rfl⟩ | ⟨i,c,hc,rfl⟩ | ⟨t,ht,htq⟩
  · exact forest_roots hash sk m bits
  · exact forest_leaf hash sk m bits i
  · exact forest_node hash sk m bits i c hc
  · have he := traces ShrincsSha2.validated core (ShrincsRawOracle.answers hash) pub (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl)
      (forestKey hash p (wireForest hash bits)) (ShrincsSignatureSlices.decode bits).hypertree
    unfold trajectory wireHypertree at ht
    rw [←he,List.mem_map] at ht
    obtain ⟨c,hc,rfl⟩ := ht
    exact layer_frame hash sk m bits q c hc htq
end ShrincsGolfCandidate.ShrincsSecurityReachedRaw
#print axioms ShrincsGolfCandidate.ShrincsSecurityReachedRaw.member
