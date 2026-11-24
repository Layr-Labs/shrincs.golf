import ShrincsGolfCandidate.ShrincsSecurityXmssPayload
/-! Canonical WOTS chain inputs and ordered endpoint payloads at each honest signing component. -/
namespace ShrincsGolfCandidate.ShrincsSecurityWotsPayload
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityClimbQueries ShrincsSecurityLayerTrajectory
open ShrincsSecurityCircuitWots (label pub chain_prefix)
open ShrincsSecurityHashSites (Site address)
open ShrincsSecurityVerifierFrames (canonical)
open ShrincsSecurityXmssPayload (Pos C wots_base)
open ShrincsHypertreePosition (treeBits leafBits)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

def chainSite (pos : Pos) (i : Fin 35) (j : Fin 15) := Site.chain pos.layer (treeBits pos) (leafBits pos) i j

def a (pos : Pos) := wotsLeafAdrs pos.toAdrs pos.leaf.val

def prefixAt (hash : Hash) (sk : SecretKey) (pos : Pos) (i : Fin 35) (k : Nat) :=
  chain (rawPrimitives hash) pub (wotsChainAdrs (a pos) i.val) ((rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (wotsSkAdrs (a pos) i.val)) 0 k

theorem prefix_label (hash : Hash) (sk : SecretKey) (pos : Pos) (i : Fin 35) (j : Fin 15) :
    prefixAt hash sk pos i (j.val+1) = label hash (ShrincsCompact.secretSeed sk) (chainSite pos i j) := by
  unfold prefixAt a; rw [wots_base]; exact (chain_prefix _ _ _ _ _ _ _).symm

theorem prefix_payload (hash : Hash) (sk : SecretKey) (pos : Pos) (i : Fin 35) (j : Fin 15) :
    [prefixAt hash sk pos i j.val] = canonical hash sk (chainSite pos i j) := by
  obtain ⟨n,hn⟩ := j
  cases n with
  | zero => unfold prefixAt a; rw [chain_zero,wots_base]; rfl
  | succ n =>
    have he := prefix_label hash sk pos i ⟨n,by omega⟩
    change [prefixAt hash sk pos i (n+1)] = _; rw [he]; rfl

theorem chain_address (pos : Pos) (i : Fin 35) (j : Fin 15) : ((wotsChainAdrs (a pos) i.val).setHashAddress j.val)=address (chainSite pos i j) := by
  unfold a; rw [wots_base]; rfl

theorem actual_honest (hash : Hash) (sk : SecretKey) (p : Parts) (t : C hash) (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p))
    (i : Fin 35) (j : Nat) (fits : chainStepsCore (rawPrimitives hash).core t.message i.val ≤ j) :
    ShrincsSecurityWotsEndpoint.value hash pub (a t.pos) t.message t.sig.wots i j = prefixAt hash sk t.pos i j := by
  let k := chainStepsCore (rawPrimitives hash).core t.message i.val
  have hs : t.sig.wots[i.val] = prefixAt hash sk t.pos i k := ShrincsSecurityHonestLayer.signed_chain hash sk p t ht i
  change chain _ _ _ t.sig.wots[i.val] k (j-k) = _
  rw [hs]
  have he := chain_compose (rawPrimitives hash) pub (wotsChainAdrs (a t.pos) i.val)
    ((rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (wotsSkAdrs (a t.pos) i.val)) 0 k (j-k)
  rw [Nat.zero_add,Nat.add_sub_of_le fits] at he
  exact he

theorem endpoints (hash : Hash) (sk : SecretKey) (p : Parts) (t : C hash) (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p)) :
    (wotsPkFromSigTops (rawPrimitives hash) t.sig.wots t.message pub (a t.pos)).toList =
    canonical hash sk (.wots t.pos.layer (treeBits t.pos) (leafBits t.pos)) := by
  have hs := ShrincsSecurityHonestLayer.signature hash sk p t ht
  have hsig : t.sig.wots = wotsSign (rawPrimitives hash) t.message (ShrincsCompact.secretSeed sk) pub (a t.pos) := by
    rw [hs,xmssSign_eq_pair]; rfl
  rw [hsig,wotsPkFromSigTops_wotsSign,wotsPkGenTops_eq_ofFn,Vector.toList_ofFn]
  change List.ofFn _ = (List.ofFn (fun i : Fin 35 => (Sum.inr (Site.chain t.pos.layer (treeBits t.pos) (leafBits t.pos) i 14) : ShrincsSecurityHashSites.Source))).map _
  rw [List.map_ofFn]
  apply congrArg (fun f : Fin 35 → Node => List.ofFn f); funext i
  exact prefix_label hash sk t.pos i 14
end ShrincsGolfCandidate.ShrincsSecurityWotsPayload
#print axioms ShrincsGolfCandidate.ShrincsSecurityWotsPayload.actual_honest
#print axioms ShrincsGolfCandidate.ShrincsSecurityWotsPayload.endpoints
