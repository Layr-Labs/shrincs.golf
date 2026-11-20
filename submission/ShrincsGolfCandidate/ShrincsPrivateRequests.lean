import ShrincsGolfCandidate.ShrincsSecretPrfEncoding

/-! Both hidden-key request families share one guessing budget. A fixed raw
query can name a seed request or a message-randomizer request, never both. -/
namespace ShrincsGolfCandidate.ShrincsPrivateRequests
open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

abbrev Input := ShrincsSecretPrfEncoding.Address ⊕ Message

def request (publicSeed : ShrincsSha2.Node) (secret : SecretKey) : Input → Query
  | .inl address => ShrincsSecretPrfEncoding.request publicSeed
      (secret.extractLsb' 0 128) address
  | .inr message => ShrincsRandomizerEncoding.request
      (secret.extractLsb' 128 128) message

theorem request_injective (publicSeed : ShrincsSha2.Node) (secret : SecretKey) :
    Function.Injective (request publicSeed secret) := by
  intro left right h
  cases left with
  | inl address =>
    cases right with
    | inl address' =>
      exact congrArg Sum.inl (ShrincsSecretPrfEncoding.request_injective h).2.2
    | inr message =>
      exact False.elim (ShrincsSecretPrfEncoding.randomizer_separate publicSeed _ _ address message h)
  | inr message =>
    cases right with
    | inl address =>
      exact False.elim (ShrincsSecretPrfEncoding.randomizer_separate publicSeed _ _ address message h.symm)
    | inr message' =>
      exact congrArg Sum.inr (ShrincsRandomizerEncoding.request_injective h).2

theorem uniform_high_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 128 128 = target |
      ($ᵗ BitVec 256)] = ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  let splitHigh := ShrincsRawSecurity.splitAnswer.trans (Equiv.prodComm (BitVec 128) (BitVec 128))
  have hsplit := evalSPMF_map_bijective_uniform_cross (BitVec 256)
    splitHigh splitHigh.bijective
  have hhigh := congrArg (fun distribution => Prod.fst <$> distribution) hsplit
  have heval :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 128 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitHigh <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map]
        rfl
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using hhigh
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map]
  rw [probOutput_def, heval]
  change Pr[= target | ($ᵗ BitVec 128)] = _
  norm_num [probOutput_uniformSample]

/-- The two independent secret halves do not incur two guessing terms:
domain separation makes the events mutually exclusive for every fixed query.
This lemma is for a query independent of the sampled secret. -/
theorem uniform_key_guess (publicSeed : ShrincsSha2.Node) (q : Query) :
    Pr[fun secret : SecretKey => ∃ input, request publicSeed secret input = q |
      ($ᵗ SecretKey)] ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  classical
  by_cases hs : ∃ seed address, ShrincsSecretPrfEncoding.request publicSeed seed address = q
  · obtain ⟨seed, address, he⟩ := hs
    calc
      _ ≤ Pr[fun secret : SecretKey => secret.extractLsb' 0 128 = seed | ($ᵗ SecretKey)] := by
        apply probEvent_mono''
        rintro secret ⟨input, hi⟩
        cases input with
        | inl addr =>
          exact (ShrincsSecretPrfEncoding.request_injective (hi.trans he.symm)).2.1
        | inr message =>
          exact False.elim (ShrincsSecretPrfEncoding.randomizer_separate publicSeed seed
            (secret.extractLsb' 128 128) address message (he.trans hi.symm))
      _ = _ := ShrincsRawSecurity.uniform_low_answer seed
  · by_cases hr : ∃ key message, ShrincsRandomizerEncoding.request key message = q
    · obtain ⟨key, message, he⟩ := hr
      calc
        _ ≤ Pr[fun secret : SecretKey => secret.extractLsb' 128 128 = key | ($ᵗ SecretKey)] := by
          apply probEvent_mono''
          rintro secret ⟨input, hi⟩
          cases input with
          | inl address => exact False.elim (hs ⟨secret.extractLsb' 0 128, address, hi⟩)
          | inr msg => exact (ShrincsRandomizerEncoding.request_injective (hi.trans he.symm)).1
        _ = _ := uniform_high_answer key
    · have hn : (fun secret : SecretKey => ∃ input, request publicSeed secret input = q) =
          (fun _ => False) := by
        funext secret
        apply propext
        constructor
        · rintro ⟨input, hi⟩
          cases input with
          | inl address => exact hs ⟨secret.extractLsb' 0 128, address, hi⟩
          | inr message => exact hr ⟨secret.extractLsb' 128 128, message, hi⟩
        · exact False.elim
      rw [hn]
      simp

end ShrincsGolfCandidate.ShrincsPrivateRequests
#print axioms ShrincsGolfCandidate.ShrincsPrivateRequests.request_injective
#print axioms ShrincsGolfCandidate.ShrincsPrivateRequests.uniform_key_guess
