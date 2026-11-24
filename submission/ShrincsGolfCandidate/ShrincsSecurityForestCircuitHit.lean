import ShrincsGolfCandidate.ShrincsSecurityForestPayload
/-! Each FORS endpoint hit is an actual recovered-signature frame hitting the honest circuit label via a different payload. -/
namespace ShrincsGolfCandidate.ShrincsSecurityForestCircuitHit
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityForestPayload
open ShrincsSecurityHashSites (Site address)
open ShrincsSecurityVerifierFrames (canonical Reached residual residual_of_hit frame)
open ShrincsSecurityCircuitWots (pub)
open ShrincsSecurityCircuitTrees (forestBase)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem leaf (hash : Hash) (sk : SecretKey) (p : Parts) (i : Fin 10) :
    ∃ v : Site, forsNodeAdrs p.forsAdrs 0 (index p i) = address v ∧ [(honestForest hash sk p)[i.val].sk] = canonical hash sk v := by
  let n := index p i
  let z := BitVec.ofNat 17 n
  have he : z.toNat=n := Nat.mod_eq_of_lt (bound p i)
  refine ⟨.forest (tree p) (keypair p) 0 z,?_,?_⟩
  · rw [base]; change _ = (⟨0,(tree p).toNat,3,(keypair p).toNat,0,z.toNat⟩ : Adrs); rw [he]; rfl
  · rw [honestForest,forsSign_eq_ofFn]; dsimp only; rw [Vector.getElem_ofFn]
    change [(rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (forsSkAdrs p.forsAdrs n)] =
      [(rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (⟨0,(tree p).toNat,6,(keypair p).toNat,0,z.toNat⟩ : Adrs)]
    rw [he,base]; rfl

theorem realized (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash)
    (hit : ForestHit hash p f (honestForest hash sk p)) : residual hash sk p f s := by
  rcases hit with comp | ⟨i,leafHit | pathHit⟩
  · apply residual_of_hit hash sk p f s (.roots (tree p) (keypair p)) _ _ _ _ (roots_payload hash sk p) comp (Or.inl rfl)
    rw [base]; rfl
  · obtain ⟨v,ha,hy⟩ := leaf hash sk p i
    exact residual_of_hit hash sk p f s v _ _ _ ha hy leafHit (Or.inr (Or.inl ⟨i,rfl⟩))
  · obtain ⟨q,hq,t,ht,hh,hi,coll⟩ := pathHit
    obtain ⟨v,ha,hy⟩ := children hash sk p i t ht
    rw [← hh,← hi] at ha
    exact residual_of_hit hash sk p f s v _ _ _ ha hy coll (Or.inr (Or.inr (Or.inl ⟨i,q,hq,rfl⟩)))
end ShrincsGolfCandidate.ShrincsSecurityForestCircuitHit
#print axioms ShrincsGolfCandidate.ShrincsSecurityForestCircuitHit.realized
