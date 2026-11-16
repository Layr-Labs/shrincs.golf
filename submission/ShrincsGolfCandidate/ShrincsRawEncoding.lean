import ShrincsGolfCandidate.ShrincsRawOracle

/-!
# Request separation for the raw oracle

The raw oracle samples by the entire encoded request. A reduction using separate
typed primitives therefore needs to know that encoding cannot identify different
requests. This module proves that property, including compact/full addresses and
the concatenation of fixed-width nodes.

Structured secret-PRF addresses must fit the 22-byte SHA2 address format before
compression. The checked 10-byte optimization preserves all 22 bytes, but cannot
recover bits already lost by the earlier structured-address serialization.
These are encoding lemmas, not an aggregate unforgeability reduction.
-/

namespace ShrincsGolfCandidate.ShrincsRawEncoding

open SLHDSA ShrincsRawOracle

/-- The block count and length header together determine the payload length,
even beyond the 32-bit length header's range. -/
theorem encodeInput_injective : Function.Injective ShrincsOracleWire.encodeInput := by
  rintro ⟨na, da, pa⟩ ⟨nb, db, pb⟩ h
  have hblocks := congrArg ShrincsGolf.Query.blocks h
  simp only [ShrincsOracleWire.encodeInput, ShrincsOracleWire.encoded_blocks,
    ShrincsOracleWire.blocks] at hblocks
  have hlength := congrArg ShrincsOracleWire.lengthOf h
  have length_mod (n : Nat) (d : BitVec 8) (p : ShrincsGolf.Bytes n) :
      ShrincsOracleWire.lengthOf (ShrincsOracleWire.encode d p) = n % 2^32 := by
    unfold ShrincsOracleWire.lengthOf ShrincsOracleWire.encode
    rw [BitVec.extractLsb'_setWidth_of_le (by
      have := ShrincsOracleWire.blocks_pos n; omega)]
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_append_eq_left]
    rfl
  simp only [ShrincsOracleWire.encodeInput, length_mod] at hlength
  have hlen : na = nb := by omega
  cases hlen
  have hdom := congrArg ShrincsOracleWire.domainOf h
  simp only [ShrincsOracleWire.encodeInput, ShrincsOracleWire.domainOf_encode] at hdom
  have hdata := congrArg (ShrincsOracleWire.payloadOf na) h
  simp only [ShrincsOracleWire.encodeInput, ShrincsOracleWire.payloadOf_encode] at hdata
  cases hdom
  cases hdata
  rfl

/-- No domain or payload (including its length and trailing zeros) is lost. -/
theorem frame_injective {da db : BitVec 8} {a b : List Byte}
    (h : frame da a = frame db b) : da = db ∧ a = b := by
  have hi := @encodeInput_injective
    ⟨a.length, da, ShrincsBytes.pack ⟨a.toArray, by simp⟩⟩
    ⟨b.length, db, ShrincsBytes.pack ⟨b.toArray, by simp⟩⟩ h
  have hp := congrArg (fun input : ShrincsOracleWire.Input =>
    (input.2.1, (ShrincsBytes.unpack input.2.2).toList)) hi
  simpa only [ShrincsBytes.unpack_pack, Vector.toList_mk, List.toList_toArray,
    Prod.mk.injEq] using hp

private theorem fixed_prefix {n : Nat} {a b : Bytes n} {xs ys : List Byte}
    (h : a.toList ++ xs = b.toList ++ ys) : a = b ∧ xs = ys := by
  have hp := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp hp.1, hp.2⟩

/-- Concatenating nonempty fixed-width nodes preserves arity and node boundaries. -/
theorem flatten_nodes_injective : Function.Injective
    (fun xs : List ShrincsSha2.Node => xs.flatMap Vector.toList) := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hl := congrArg List.length h
          simp at hl
          omega
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil =>
          have hl := congrArg List.length h
          simp at hl
      | cons y ys =>
          have hp := fixed_prefix h
          exact congrArg₂ List.cons hp.1 (ih hp.2)

/-- Public seed, original 22 address bytes and tail all survive either branch of
the checked compact-address optimization. Distinct branch domains are required. -/
theorem tweakRequest_injective {smallDomain fullDomain : BitVec 8}
    (hd : smallDomain ≠ fullDomain) {pk₁ pk₂ : ShrincsSha2.Node}
    {a₁ a₂ : Bytes 22} {tail₁ tail₂ : List Byte}
    (h : tweakRequest smallDomain fullDomain pk₁ a₁ tail₁ =
      tweakRequest smallDomain fullDomain pk₂ a₂ tail₂) :
    pk₁ = pk₂ ∧ a₁ = a₂ ∧ tail₁ = tail₂ := by
  cases ha : encodeAddress a₁ with
  | inl small₁ =>
      cases hb : encodeAddress a₂ with
      | inl small₂ =>
          simp only [tweakRequest, ha, hb] at h
          have hp := (frame_injective h).2
          simp only [List.append_assoc] at hp
          obtain ⟨hpk, hrest⟩ := fixed_prefix hp
          obtain ⟨hsmall, htail⟩ := fixed_prefix hrest
          have hs : small₁ = small₂ := (ShrincsBytes.equiv 10).symm.injective hsmall
          have he : encodeAddress a₁ = encodeAddress a₂ := by rw [ha, hb, hs]
          exact ⟨hpk, encodeAddress_injective he, htail⟩
      | inr full₂ =>
          simp only [tweakRequest, ha, hb] at h
          exact False.elim (hd (frame_injective h).1)
  | inr full₁ =>
      cases hb : encodeAddress a₂ with
      | inl small₂ =>
          simp only [tweakRequest, ha, hb] at h
          exact False.elim (hd (frame_injective h).1.symm)
      | inr full₂ =>
          simp only [tweakRequest, ha, hb] at h
          have hp := (frame_injective h).2
          simp only [List.append_assoc] at hp
          obtain ⟨hpk, hrest⟩ := fixed_prefix hp
          obtain ⟨hfull, htail⟩ := fixed_prefix hrest
          have he : encodeAddress a₁ = encodeAddress a₂ := by rw [ha, hb, hfull]
          exact ⟨hpk, encodeAddress_injective he, htail⟩

/-- Exact representability required before the first address serialization. -/
def AddressFits (a : Adrs) : Prop :=
  a.layer < 2^8 ∧ a.tree < 2^64 ∧ a.type < 2^8 ∧
    a.word1 < 2^32 ∧ a.word2 < 2^32 ∧ a.word3 < 2^32

theorem compactFits_addressFits {a : Adrs} (h : CompactFits a) : AddressFits a := by
  unfold CompactFits at h
  unfold AddressFits
  omega

theorem addressBytes_injective {a b : Adrs} (ha : AddressFits a) (hb : AddressFits b)
    (h : addressBytes a = addressBytes b) : a = b := by
  apply Adrs.compressSha2_injective_of_fits
  all_goals first
    | exact congrArg Vector.toList h
    | simp only [Adrs.Fits, decide_eq_true_eq]; unfold AddressFits at ha hb; omega

theorem thash_injective {pk₁ pk₂ : ShrincsSha2.Node} {a₁ a₂ : Bytes 22}
    {xs₁ xs₂ : List ShrincsSha2.Node}
    (h : request (.publicHash (.thash pk₁ a₁ xs₁)) =
      request (.publicHash (.thash pk₂ a₂ xs₂))) :
    pk₁ = pk₂ ∧ a₁ = a₂ ∧ xs₁ = xs₂ := by
  obtain ⟨hp, ha, hx⟩ := tweakRequest_injective (by decide : (0 : BitVec 8) ≠ 4) h
  exact ⟨hp, ha, flatten_nodes_injective hx⟩

theorem hmsg_injective {r₁ r₂ pk₁ pk₂ root₁ root₂ : ShrincsSha2.Node}
    {m₁ m₂ : List Byte}
    (h : request (.publicHash (.hmsg r₁ pk₁ root₁ m₁)) =
      request (.publicHash (.hmsg r₂ pk₂ root₂ m₂))) :
    r₁ = r₂ ∧ pk₁ = pk₂ ∧ root₁ = root₂ ∧ m₁ = m₂ := by
  have hp := (frame_injective h).2
  simp only [List.append_assoc] at hp
  obtain ⟨hr, hp⟩ := fixed_prefix hp
  obtain ⟨hpk, hp⟩ := fixed_prefix hp
  obtain ⟨hroot, hm⟩ := fixed_prefix hp
  exact ⟨hr, hpk, hroot, hm⟩

theorem prf_injective {pk₁ pk₂ sk₁ sk₂ : ShrincsSha2.Node} {a₁ a₂ : Adrs}
    (ha₁ : AddressFits a₁) (ha₂ : AddressFits a₂)
    (h : request (.prf pk₁ sk₁ a₁) = request (.prf pk₂ sk₂ a₂)) :
    pk₁ = pk₂ ∧ sk₁ = sk₂ ∧ a₁ = a₂ := by
  obtain ⟨hp, ha, hs⟩ := tweakRequest_injective (by decide : (1 : BitVec 8) ≠ 5) h
  exact ⟨hp, Vector.toList_inj.mp hs, addressBytes_injective ha₁ ha₂ ha⟩

theorem prfmsg_injective {sk₁ sk₂ r₁ r₂ : ShrincsSha2.Node} {m₁ m₂ : List Byte}
    (h : request (.prfmsg sk₁ r₁ m₁) = request (.prfmsg sk₂ r₂ m₂)) :
    sk₁ = sk₂ ∧ r₁ = r₂ ∧ m₁ = m₂ := by
  have hp := (frame_injective h).2
  simp only [List.append_assoc] at hp
  obtain ⟨hs, hp⟩ := fixed_prefix hp
  obtain ⟨hr, hm⟩ := fixed_prefix hp
  exact ⟨hs, hr, hm⟩

/-- A tag recoverable from the raw domain byte, independent of address format. -/
def kind : TypedRequest → Nat
  | .publicHash (.thash _ _ _) => 0
  | .prf _ _ _ => 1
  | .prfmsg _ _ _ => 2
  | .publicHash (.hmsg _ _ _ _) => 3

theorem kind_request (q : TypedRequest) :
    (ShrincsOracleWire.domainOf (request q)).toNat % 4 = kind q := by
  cases q with
  | publicHash q =>
      cases q with
      | thash pk a xs =>
          cases h : encodeAddress a <;>
            simp [request, tweakRequest, h, frame, kind]
      | hmsg r pk root m => simp [request, frame, kind]
  | prf pk sk a =>
      cases h : encodeAddress (addressBytes a) <;>
        simp [request, tweakRequest, h, frame, kind]
  | prfmsg sk r m => simp [request, frame, kind]

/-- Only secret PRFs accept an unbounded structured address. Public hashes
already carry exactly 22 bytes. Node lists and messages need no length premise. -/
def Admissible : TypedRequest → Prop
  | .prf _ _ a => AddressFits a
  | _ => True

/-- Equal raw requests imply equal typed requests on the representable domain.
This includes separation between all four primitive families, both address
formats, all node arities, and every message length. -/
theorem request_injective {a b : TypedRequest} (ha : Admissible a) (hb : Admissible b)
    (h : request a = request b) : a = b := by
  have hk := congrArg (fun q => (ShrincsOracleWire.domainOf q).toNat % 4) h
  rw [kind_request, kind_request] at hk
  rcases a with (⟨pk₁, a₁, xs₁⟩ | ⟨r₁, pk₁, root₁, m₁⟩) |
    ⟨pk₁, sk₁, a₁⟩ | ⟨sk₁, r₁, m₁⟩
  all_goals
    rcases b with (⟨pk₂, a₂, xs₂⟩ | ⟨r₂, pk₂, root₂, m₂⟩) |
      ⟨pk₂, sk₂, a₂⟩ | ⟨sk₂, r₂, m₂⟩
  all_goals simp [kind] at hk
  · obtain ⟨rfl, rfl, rfl⟩ := thash_injective h
    rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hmsg_injective h
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := prf_injective ha hb h
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := prfmsg_injective h
    rfl

/-- The injective query map available to a future random-oracle reduction. -/
def requestEmbedding : {q : TypedRequest // Admissible q} ↪ ShrincsGolf.Query where
  toFun q := request q.val
  inj' := fun a b h => Subtype.ext (request_injective a.property b.property h)

/-- The representability premise cannot be dropped: the first serialization
truncates the layer before the checked compact/full choice sees the address.
This is outside Candidate 1's layers 0..4. -/
theorem layer_overflow_alias (pk sk : ShrincsSha2.Node) :
    request (.prf pk sk Adrs.zero) =
      request (.prf pk sk (Adrs.zero.setLayerAddress 256)) := by
  have h : addressBytes Adrs.zero = addressBytes (Adrs.zero.setLayerAddress 256) := by
    decide
  simp only [request, h]

end ShrincsGolfCandidate.ShrincsRawEncoding

#print axioms ShrincsGolfCandidate.ShrincsRawEncoding.encodeInput_injective
#print axioms ShrincsGolfCandidate.ShrincsRawEncoding.request_injective
#print axioms ShrincsGolfCandidate.ShrincsRawEncoding.layer_overflow_alias
