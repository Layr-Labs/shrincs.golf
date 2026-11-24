import ShrincsGolfCandidate.ShrincsSecurityReachedRaw
import ShrincsGolfCandidate.ShrincsSecurityForestCircuitHit
import ShrincsGolfCandidate.ShrincsSecurityHonestPosition
import ShrincsGolfCandidate.ShrincsSecuritySigningRows
import ShrincsGolfCandidate.ShrincsSecurityBlindDisclosure
/-! Any fresh accepted output on the good blinded execution needs a covered digest at a new, actually queried H_msg address. -/
namespace ShrincsGolfCandidate.ShrincsSecurityGoodVerifier
open ShrincsGolf SLHDSA OracleComp ShrincsSecurityDigestSignature ShrincsSecuritySignedDigestFields
open ShrincsSecurityVerifierFrames
open ShrincsSecurityHashSites (Source Site address inputs low)
open ShrincsSecurityCircuitWots (label pub)
open ShrincsSecurityLabelFields (Read)
open ShrincsSecurityQueryPath (VerifiedQuery)
open ShrincsSecurityLabelPolicy (Allowed Table atPos digit)
open ShrincsSecurityBlindDisclosure (Within)
open ShrincsSecurityBlindHandler (State visible)
open ShrincsSecurityBlindPayload (inspect Sound)
open ShrincsSecuritySigningRows (Row positions)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 32768
abbrev Bits := ShrincsGolf.Bytes 5776
abbrev Log := ShrincsSecurityExactDigestFresh.Log

def Good (hash : Hash) (sk : SecretKey) (rs : List Row) (m : Message) (sig : Bits) :=
  ∀ (v : Site) (xs : List Node),
    let q := frame hash (address v) xs
    VerifiedQuery hash m (pk hash sk) sig q → low (hash q) = label hash (ShrincsCompact.secretSeed sk) v →
    ∃ st : State, Within (Allowed (positions rs) (Read hash sk)) st ∧ Sound (Read hash sk) (visible st) ∧ inspect (visible st) (inputs v) xs = .known

theorem frame_wire (hash : Hash) (v : Site) (xs : List Node) : frame hash (address v) xs = ShrincsSecurityCandidateTargets.wire (ShrincsSecurityHashSites.coordinate v xs) := by
  unfold frame; change ShrincsRawOracle.request (.publicHash (.thash pub (ShrincsSha2.primitives.core.adrsToKey (address v)) xs)) = _
  rw [ShrincsSecurityCircuitWots.address_key]; rfl

private theorem canonical_low (hash : Hash) (sk : SecretKey) (v : Site) : low (hash (frame hash (address v) (canonical hash sk v))) = label hash (ShrincsCompact.secretSeed sk) v := by
  rw [frame_wire]; exact congrArg low (ShrincsSecurityHashCircuit.query_value hash (ShrincsSecurityCircuitWots.secrets hash (ShrincsCompact.secretSeed sk)) v).symm

private theorem known (hash : Hash) (sk : SecretKey) (rs : List Row) (m : Message) (sig : Bits) (good : Good hash sk rs m sig) (v : Site) (xs : List Node)
    (hq : Reached hash (parts hash sk m sig) (wireForest hash sig) (wireHypertree hash sig) (frame hash (address v) xs))
    (he : low (hash (frame hash (address v) xs)) = label hash (ShrincsCompact.secretSeed sk) v) :
    xs=canonical hash sk v ∧ ∀ u ∈ inputs v, Allowed (positions rs) (Read hash sk) u := by
  obtain ⟨st,hw,hs,hi⟩ := good v xs (ShrincsSecurityReachedRaw.member _ _ _ _ _ hq) he
  have agree := ShrincsSecurityBlindPayload.inspect_sound (Read hash sk) (visible st) hs (inputs v) xs; rw [hi] at agree
  refine ⟨agree,fun u hu => hw u fun hn => ShrincsSecurityBlindDisclosure.parents hi u hu (by simp [visible,hn])⟩

private theorem exact_fields (hash : Hash) (sk : SecretKey) (rs : List Row) (m : Message) (sig : Bits) (good : Good hash sk rs m sig)
    (accept : evalWithAnswerFn hash (ShrincsRawOracle.verify pub m (pk hash sk) sig)=true) : ShrincsSecurityExactDigestFresh.Exact hash sk m sig := by
  let p := parts hash sk m sig
  let f := wireForest hash sig
  let s := wireHypertree hash sig
  have none : ¬residual hash sk p f s := by
    rintro ⟨v,xs,call,ne,eq⟩; exact ne (known _ _ _ _ _ good v xs call eq).1
  rcases wire hash sk m sig accept with exacts | fh | lh
  · exact exacts
  · exact (none (ShrincsSecurityForestCircuitHit.realized hash sk p f s fh)).elim
  · rcases ShrincsSecurityLayerCircuitHit.realized hash sk p f s lh with r | early
    · exact (none r).elim
    obtain ⟨q,hq,t,ht,pos,i,j,_,hd,xsEq,call⟩ := early
    let v := ShrincsSecurityWotsPayload.chainSite q.pos i j
    let xs := [ShrincsSecurityWotsEndpoint.value hash pub (ShrincsSecurityWotsPayload.a q.pos) q.message q.sig.wots i j.val]
    have he : low (hash (frame hash (address v) xs)) = label hash (ShrincsCompact.secretSeed sk) v := by rw [show xs=canonical hash sk v from xsEq]; exact canonical_low _ _ _
    have allow := (known _ _ _ _ _ good v xs call he).2
    have hm := ShrincsSecurityHonestPosition.message hash sk p t ht
    have hv : digit (Read hash sk) q.pos.layer (ShrincsHypertreePosition.treeBits q.pos) (ShrincsHypertreePosition.leafBits q.pos) i = j.val+1 := by rw [pos]; change chainStepsCore ShrincsSha2.primitives.core (Read hash sk (atPos t.pos)) i.val = _; rw [←hm]; exact hd
    obtain ⟨u,hu,hnu⟩ := ShrincsSecurityLabelPolicy.earlier_hidden (positions rs) (Read hash sk) q.pos i j hv
    exact (hnu (allow u hu)).elim

private theorem disclosed (hash : Hash) (sk : SecretKey) (rs : List Row) (m : Message) (sig : Bits) (good : Good hash sk rs m sig)
    (hf : wireForest hash sig = honestForest hash sk (parts hash sk m sig)) (i : Fin 10) : Allowed (positions rs) (Read hash sk) (ShrincsSecurityLabelSign.forestSecret (parts hash sk m sig) i) := by
  let p := parts hash sk m sig
  let n := ShrincsSecurityForestPayload.index p i
  let z := BitVec.ofNat 17 n
  let v := Site.forest (ShrincsSecurityForestPayload.tree p) (ShrincsSecurityForestPayload.keypair p) 0 z
  let xs := [(wireForest hash sig)[i.val].sk]
  have zn : z.toNat = n := Nat.mod_eq_of_lt (ShrincsSecurityForestPayload.bound p i)
  have ha : forsNodeAdrs p.forsAdrs 0 n = address v := by rw [ShrincsSecurityForestPayload.base]; change _ = (⟨0,_,3,_,0,z.toNat⟩ : Adrs); rw [zn]; rfl
  have hq : Reached hash p (wireForest hash sig) (wireHypertree hash sig) (frame hash (address v) xs) := by rw [←ha]; exact Or.inr (Or.inl ⟨i,rfl⟩)
  have eq : xs = canonical hash sk v := by
    change [(wireForest hash sig)[i.val].sk] = _; rw [hf,honestForest,forsSign_eq_ofFn,Vector.getElem_ofFn]
    change [(ShrincsWotsSecurity.rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (forsSkAdrs p.forsAdrs n)] = [(ShrincsWotsSecurity.rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (⟨0,_,6,_,0,z.toNat⟩ : Adrs)]
    rw [zn,ShrincsSecurityForestPayload.base]; rfl
  apply (known _ _ _ _ _ good v xs hq (by rw [eq]; exact canonical_low _ _ _)).2
  exact List.mem_singleton_self _

theorem digest_query (hash : Hash) (sk : SecretKey) (m : Message) (sig : Bits) : VerifiedQuery hash m (pk hash sk) sig (coordinate hash sk m sig) := by
  apply ShrincsSecurityPublicVerifierPath.final_mem _ _ _ _ (.hmsg (ShrincsSignatureSlices.decode sig).randomness pub (ShrincsBytes.unpack (pk hash sk)) (ShrincsBytes.unpack m).toList)
  rw [GeneralScheme.verifyInternalM,ShrincsSecurityQueryPath.bind_path]; exact List.mem_append_left _ (List.mem_singleton_self _)

theorem covered (hash : Hash) (sk : SecretKey) (rs : List Row) (log : Log) (m : Message) (sig : Bits)
    (recorded : ∀ e ∈ rs, hash (ShrincsSecuritySigningRows.request hash sk e)=e.digest)
    (signed : ∀ e ∈ rs, log.Contains e.message (ShrincsSecurityLabelSignature.honestWire hash sk e.randomizer e.digest))
    (fresh : ¬log.Contains m sig) (accept : evalWithAnswerFn hash (ShrincsRawOracle.verify pub m (pk hash sk) sig)=true) (good : Good hash sk rs m sig) :
    let q := coordinate hash sk m sig
    VerifiedQuery hash m (pk hash sk) sig q ∧ (∀ e ∈ rs, q ≠ ShrincsSecuritySigningRows.request hash sk e) ∧
      ShrincsSecurityDigestCoverage.covered (ShrincsSecuritySigningRows.history rs) (ShrincsSecurityDigestUniform.parse (hash q)) := by
  have h := exact_fields hash sk rs m sig good accept
  exact ⟨digest_query _ _ _ _,ShrincsSecuritySigningRows.fresh recorded signed fresh h.1 h.2,
    ShrincsSecuritySigningRows.covered_of_allowed rs (Read hash sk) _ (disclosed _ _ _ _ _ good h.1)⟩
end ShrincsGolfCandidate.ShrincsSecurityGoodVerifier
#print axioms ShrincsGolfCandidate.ShrincsSecurityGoodVerifier.covered
