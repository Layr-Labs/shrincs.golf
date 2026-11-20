import ShrincsGolfCandidate.ShrincsRandomizerEncoding

/-! Exact hidden-seed requests for the secret PRF. The proof interface uses the
serialized address, so it introduces no aliases from unbounded address fields. -/
namespace ShrincsGolfCandidate.ShrincsSecretPrfEncoding
open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

abbrev Address := SLHDSA.Bytes 22

def request (publicSeed : ShrincsSha2.Node) (key : BitVec 128) (address : Address) : Query :=
  ShrincsRawOracle.tweakRequest 1 5 publicSeed address (ShrincsBytes.unpack (n := 16) key).toList

theorem typed_request (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (address : SLHDSA.Adrs) :
    ShrincsRawOracle.request (.prf publicSeed (ShrincsBytes.unpack key) address) =
      request publicSeed key (ShrincsRawOracle.addressBytes address) := rfl

theorem request_injective {publicSeed publicSeed' : ShrincsSha2.Node}
    {key key' : BitVec 128} {address address' : Address}
    (h : request publicSeed key address = request publicSeed' key' address') :
    publicSeed = publicSeed' ∧ key = key' ∧ address = address' := by
  obtain ⟨hp, ha, hk⟩ :=
    ShrincsRawEncoding.tweakRequest_injective (by decide : (1 : BitVec 8) ≠ 5) h
  refine ⟨hp, ?_, ha⟩
  have hk' := Vector.toList_inj.mp hk
  simpa only [ShrincsBytes.pack_unpack] using congrArg ShrincsBytes.pack hk'

/-- A partial inverse of precisely the secret-PRF frames under this seed. -/
noncomputable def decode (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (q : Query) : Option Address := by
  classical
  exact if h : ∃ address, request publicSeed key address = q
    then some (Classical.choose h) else none

theorem decode_some_iff (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (q : Query) (address : Address) :
    decode publicSeed key q = some address ↔ request publicSeed key address = q := by
  classical
  unfold decode
  split
  · rename_i h
    have hc := Classical.choose_spec h
    constructor
    · intro he
      exact (Option.some.inj he) ▸ hc
    · intro he
      congr 1
      exact (request_injective (hc.trans he.symm)).2.2
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun he => h ⟨address, he⟩

@[simp] theorem decode_request (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (address : Address) :
    decode publicSeed key (request publicSeed key address) = some address :=
  (decode_some_iff _ _ _ _).2 rfl

theorem decode_none_iff (publicSeed : ShrincsSha2.Node) (key : BitVec 128) (q : Query) :
    decode publicSeed key q = none ↔ ¬ ∃ address, request publicSeed key address = q := by
  classical
  unfold decode
  split <;> simp_all

theorem unique_key {publicSeed : ShrincsSha2.Node} {key key' : BitVec 128}
    {q : Query} {address address' : Address}
    (h : decode publicSeed key q = some address)
    (h' : decode publicSeed key' q = some address') : key = key' :=
  (request_injective (((decode_some_iff _ _ _ _).1 h).trans
    ((decode_some_iff _ _ _ _).1 h').symm)).2.1

/-- A fixed raw query can name at most one uniformly sampled secret seed.
The query is arbitrary, including malformed or noncanonical encodings. -/
theorem uniform_key_guess (publicSeed : ShrincsSha2.Node) (q : Query) :
    Pr[fun key : BitVec 128 => ∃ address, request publicSeed key address = q |
      ($ᵗ BitVec 128)] ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  classical
  by_cases h : ∃ key address, request publicSeed key address = q
  · obtain ⟨key, address, he⟩ := h
    have hp : (fun candidate : BitVec 128 => ∃ addr, request publicSeed candidate addr = q) =
        (fun candidate => candidate = key) := by
      funext candidate
      apply propext
      constructor
      · rintro ⟨addr, ha⟩
        exact (request_injective (ha.trans he.symm)).2.1
      · rintro rfl
        exact ⟨address, he⟩
    rw [hp, probEvent_eq_eq_probOutput]
    norm_num [probOutput_uniformSample]
  · have hp : (fun candidate : BitVec 128 => ∃ addr, request publicSeed candidate addr = q) =
        (fun _ => False) := by
      funext candidate
      apply propext
      exact ⟨fun ha => h ⟨candidate, ha⟩, False.elim⟩
    rw [hp]
    simp

theorem request_domain (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (address : Address) :
    (ShrincsOracleWire.domainOf (request publicSeed key address)).toNat % 4 = 1 := by
  unfold request
  cases h : ShrincsRawOracle.encodeAddress address <;>
    simp [ShrincsRawOracle.tweakRequest, h, ShrincsRawOracle.frame]

theorem randomizer_separate (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (address : Address) (message : Message) :
    request publicSeed seed address ≠ ShrincsRandomizerEncoding.request key message := by
  intro h
  have ht := congrArg (fun q => (ShrincsOracleWire.domainOf q).toNat % 4) h
  rw [request_domain] at ht
  have hr := ShrincsRawEncoding.kind_request (.prfmsg (ShrincsBytes.unpack key)
    ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack message).toList)
  change (ShrincsOracleWire.domainOf (ShrincsRandomizerEncoding.request key message)).toNat % 4 = 2 at hr
  omega

end ShrincsGolfCandidate.ShrincsSecretPrfEncoding
#print axioms ShrincsGolfCandidate.ShrincsSecretPrfEncoding.uniform_key_guess
#print axioms ShrincsGolfCandidate.ShrincsSecretPrfEncoding.randomizer_separate
