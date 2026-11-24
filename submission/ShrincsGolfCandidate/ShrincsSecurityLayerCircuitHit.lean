import ShrincsGolfCandidate.ShrincsSecurityWotsPayload
import ShrincsGolfCandidate.ShrincsSecurityBlindPayload
/-! Match every hypertree witness to a residual circuit target or a canonical earlier WOTS input. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLayerCircuitHit
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityClimbQueries ShrincsSecurityLayerTrajectory
open ShrincsSecurityCircuitWots (label pub)
open ShrincsSecurityHashSites (Site address)
open ShrincsSecurityVerifierFrames (canonical Reached residual residual_of_hit frame)
open ShrincsSecurityXmssPayload (Pos C wots_base)
open ShrincsSecurityWotsPayload (a chainSite prefixAt prefix_label prefix_payload chain_address actual_honest endpoints)
open ShrincsHypertreePosition (treeBits leafBits)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

/-- The exact query is one WOTS step before the honest disclosed position and uses the canonical parent value. -/
def earlier (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash) : Prop :=
  ∃ q ∈ trajectory hash p (forestKey hash p f) s,
  ∃ t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p), q.pos = t.pos ∧
  ∃ i : Fin 35, ∃ j : Fin 15, chainStepsCore (rawPrimitives hash).core q.message i.val ≤ j.val ∧
    chainStepsCore (rawPrimitives hash).core t.message i.val = j.val+1 ∧
    let xs := [ShrincsSecurityWotsEndpoint.value hash pub (a q.pos) q.message q.sig.wots i j.val]
    xs = canonical hash sk (chainSite q.pos i j) ∧ Reached hash p f s (frame hash (address (chainSite q.pos i j)) xs)

private theorem chain_call (hash : Hash) (p : Parts) (f : FSig hash) (s : HSig hash) (q : C hash)
    (hq : q ∈ trajectory hash p (forestKey hash p f) s) (i : Fin 35) (j : Fin 15)
    (lo : chainStepsCore (rawPrimitives hash).core q.message i.val ≤ j.val) :
    Reached hash p f s (frame hash ((wotsChainAdrs (a q.pos) i.val).setHashAddress j.val)
      [ShrincsSecurityWotsEndpoint.value hash pub (a q.pos) q.message q.sig.wots i j.val]) :=
  Or.inr (Or.inr (Or.inr ⟨q,hq,Or.inr (Or.inl ⟨i,j.val,lo,j.isLt,rfl⟩)⟩))

private theorem queried (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash) (v : Site) (xs : List Node)
    (call : Reached hash p f s (frame hash (address v) xs)) (eq : (rawPrimitives hash).Tl pub (address v) xs = label hash (ShrincsCompact.secretSeed sk) v)
    (ne : xs ≠ canonical hash sk v) : residual hash sk p f s := by
  refine ⟨v,xs,call,ne,?_⟩
  have he := ShrincsSecurityCircuitWots.value hash v xs
  change ShrincsSecurityHashSites.low (hash (ShrincsRawOracle.request (.publicHash (.thash pub
    (ShrincsSha2.primitives.core.adrsToKey (address v)) xs)))) = _
  rw [ShrincsSecurityCircuitWots.address_key]; exact he.trans eq

theorem realized (hash : Hash) (sk : SecretKey) (p : Parts) (f : FSig hash) (s : HSig hash)
    (hit : LayerHit hash p (forestKey hash p f) (forestKey hash p (honestForest hash sk p)) s (honestHypertree hash sk p)) :
    residual hash sk p f s ∨ earlier hash sk p f s := by
  obtain ⟨q,hq,t,ht,hp,h⟩ := hit
  rcases h with w | merkle
  · rcases w with comp | chain | preimage
    · let v := Site.wots q.pos.layer (treeBits q.pos) (leafBits q.pos)
      have ha : wotsPkAdrs (a q.pos) = address v := by unfold a; rw [wots_base]; rfl
      have hy := endpoints hash sk p t ht
      rw [←hp] at hy
      exact Or.inl (residual_of_hit hash sk p f s v _ _ _ ha hy comp (Or.inr (Or.inr (Or.inr ⟨q,hq,Or.inl rfl⟩))))
    · obtain ⟨i,j,lo,lo',hj,he⟩ := chain
      let k : Fin 15 := ⟨j,hj⟩
      have hy := (congrArg (fun v : Node => [v]) (actual_honest hash sk p t ht i j lo')).trans (prefix_payload hash sk t.pos i k)
      rw [←hp] at hy
      exact Or.inl (residual_of_hit hash sk p f s (chainSite q.pos i k) _ _ _ (chain_address q.pos i k) hy he (chain_call hash p f s q hq i k lo))
    · obtain ⟨i,earlierDigit,he⟩ := preimage
      let first := chainStepsCore (rawPrimitives hash).core q.message i.val
      let signed := chainStepsCore (rawPrimitives hash).core t.message i.val
      change first<signed at earlierDigit
      have fits : signed ≤ 15 := chainStepsCore_le (rawPrimitives hash).core t.message i.val
      let k : Fin 15 := ⟨signed-1,by omega⟩
      have kr : signed = k.val+1 := by dsimp [k]; omega
      let v := chainSite q.pos i k
      let xs := [ShrincsSecurityWotsEndpoint.value hash pub (a q.pos) q.message q.sig.wots i k.val]
      have hs : t.sig.wots[i.val] = label hash (ShrincsCompact.secretSeed sk) v := by
        have htval := ShrincsSecurityHonestLayer.signed_chain hash sk p t ht i
        change t.sig.wots[i.val] = prefixAt hash sk t.pos i signed at htval
        rw [kr,← hp] at htval; exact htval.trans (prefix_label hash sk q.pos i k)
      have ha := chain_address q.pos i k
      have good : (rawPrimitives hash).Tl pub (address v) xs = label hash (ShrincsCompact.secretSeed sk) v := by
        rw [←ha]; exact he.trans hs
      have lo : first≤k.val := by dsimp [k]; omega
      have call := chain_call hash p f s q hq i k lo
      rw [ha] at call
      by_cases known : xs = canonical hash sk v
      · exact Or.inr ⟨q,hq,t,ht,hp,i,k,lo,kr,known,call⟩
      · exact Or.inl (queried hash sk p f s v xs call good known)
  · obtain ⟨c,hc,d,hd,hh,hi,he⟩ := merkle
    rw [hp] at hd
    obtain ⟨v,ha,hy⟩ := ShrincsSecurityXmssPayload.children hash sk p t ht d hd
    rw [←hp,←hh,←hi] at ha
    exact Or.inl (residual_of_hit hash sk p f s v _ _ _ ha hy he (Or.inr (Or.inr (Or.inr ⟨q,hq,Or.inr (Or.inr ⟨c,hc,rfl⟩)⟩))))
end ShrincsGolfCandidate.ShrincsSecurityLayerCircuitHit
#print axioms ShrincsGolfCandidate.ShrincsSecurityLayerCircuitHit.realized
