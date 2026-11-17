import ShrincsGolfCandidate.SlhDsa.WotsInjectivity
import ShrincsGolfCandidate.ShrincsFullOracleCorrectness
import ShrincsGolfCandidate.ShrincsRawEncoding

/-!
# WOTS+ forgery extraction

Deterministic witnesses for a WOTS+ security reduction, using the actual
SLH-DSA chain and message encoding. These lemmas do not assume hash injectivity
and do not assert a probability bound. The collision/preimage witnesses must
still be connected to the shared-oracle transcript and its probability law.
-/

namespace ShrincsGolfCandidate.ShrincsWotsSecurity

open SLHDSA OracleComp

set_option backward.isDefEq.respectTransparency false

variable {p : Params}

/-- Two unequal starts which merge at a common chain endpoint exhibit a
collision at a specific common hash-step address. -/
theorem chain_collision (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (x y : prims.Y) (start steps : Nat) (different : x ≠ y)
    (sameEnd : chain prims pk adrs x start steps = chain prims pk adrs y start steps) :
    ∃ j, j < steps ∧
      chain prims pk adrs x start j ≠ chain prims pk adrs y start j ∧
      prims.F pk (adrs.setHashAddress (start + j)) (chain prims pk adrs x start j) =
        prims.F pk (adrs.setHashAddress (start + j)) (chain prims pk adrs y start j) := by
  induction steps with
  | zero => exact (different sameEnd).elim
  | succ steps ih =>
      by_cases h : chain prims pk adrs x start steps = chain prims pk adrs y start steps
      · obtain ⟨j, hj, hd, he⟩ := ih h
        exact ⟨j, Nat.lt_succ_of_lt hj, hd, he⟩
      · exact ⟨steps, Nat.lt_succ_self _, h, by simpa only [chain_succ] using sameEnd⟩

/-- A chain started earlier than a disclosed value either computes a preimage
of that disclosed value, or collides with the honest continuation later.
The preimage target is the fixed disclosed value, not an existential output
chosen after seeing a fresh oracle answer. -/
theorem earlier_chain_witness (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (forged disclosed : prims.Y) (first signed last : Nat)
    (earlier : first < signed) (fits : signed ≤ last)
    (sameEnd : chain prims pk adrs forged first (last - first) =
      chain prims pk adrs disclosed signed (last - signed)) :
    (prims.F pk (adrs.setHashAddress (signed - 1))
      (chain prims pk adrs forged first (signed - first - 1)) = disclosed) ∨
    (∃ j, j < last - signed ∧
      let middle := chain prims pk adrs forged first (signed - first)
      chain prims pk adrs middle signed j ≠ chain prims pk adrs disclosed signed j ∧
      prims.F pk (adrs.setHashAddress (signed + j)) (chain prims pk adrs middle signed j) =
        prims.F pk (adrs.setHashAddress (signed + j)) (chain prims pk adrs disclosed signed j)) := by
  let middle := chain prims pk adrs forged first (signed - first)
  have hcontinue :
      chain prims pk adrs middle signed (last - signed) =
        chain prims pk adrs disclosed signed (last - signed) := by
    have h := chain_compose prims pk adrs forged first (signed - first) (last - signed)
    have hstart : first + (signed - first) = signed := by omega
    have hsteps : signed - first + (last - signed) = last - first := by omega
    rw [hstart, hsteps] at h
    exact h.trans sameEnd
  by_cases h : middle = disclosed
  · left
    have hsteps : signed - first = (signed - first - 1) + 1 := by omega
    have hstart : first + (signed - first - 1) = signed - 1 := by omega
    change chain prims pk adrs forged first (signed - first) = disclosed at h
    rw [hsteps, chain_succ, hstart] at h
    exact h
  · right
    obtain ⟨j, hj, hd, he⟩ := chain_collision prims pk adrs middle disclosed
      signed (last - signed) h hcontinue
    exact ⟨j, hj, hd, he⟩

/-- The final WOTS public-key compression either has identical chain endpoints,
or itself supplies a collision on two different ordered node lists. -/
theorem recovery_equal_or_collision (prims : Primitives p)
    (sig sig' : WotsSig p prims.core) (msg msg' : prims.Y)
    (pk : prims.PkSeed) (adrs : Adrs)
    (sameKey : wotsPkFromSig prims sig msg pk adrs =
      wotsPkFromSig prims sig' msg' pk adrs) :
    wotsPkFromSigTops prims sig msg pk adrs =
      wotsPkFromSigTops prims sig' msg' pk adrs ∨
    (∃ xs ys : List prims.Y, xs ≠ ys ∧
      prims.Tl pk (wotsPkAdrs adrs) xs = prims.Tl pk (wotsPkAdrs adrs) ys) := by
  by_cases h : wotsPkFromSigTops prims sig msg pk adrs =
      wotsPkFromSigTops prims sig' msg' pk adrs
  · exact Or.inl h
  · right
    refine ⟨(wotsPkFromSigTops prims sig msg pk adrs).toList,
      (wotsPkFromSigTops prims sig' msg' pk adrs).toList, ?_, ?_⟩
    · exact fun he => h (Vector.toList_inj.mp he)
    · simpa only [wotsPkFromSig_eq_tl] using sameKey

def ChainCollision (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) : Prop :=
  ∃ i : Fin p.len, ∃ j, j < p.w - 1 ∧ ∃ x y : prims.Y, x ≠ y ∧
    prims.F pk ((wotsChainAdrs adrs i.val).setHashAddress j) x =
      prims.F pk ((wotsChainAdrs adrs i.val).setHashAddress j) y

def CompressionCollision (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) : Prop :=
  ∃ xs ys : List prims.Y, xs ≠ ys ∧
    prims.Tl pk (wotsPkAdrs adrs) xs = prims.Tl pk (wotsPkAdrs adrs) ys

def DisclosedPreimage (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (forged signed : prims.Y) (forgery signature : WotsSig p prims.core) : Prop :=
  ∃ i : Fin p.len,
    chainStepsCore prims.core forged i.val < chainStepsCore prims.core signed i.val ∧
    prims.F pk ((wotsChainAdrs adrs i.val).setHashAddress
      (chainStepsCore prims.core signed i.val - 1))
      (chain prims pk (wotsChainAdrs adrs i.val) forgery[i.val]
        (chainStepsCore prims.core forged i.val)
        (chainStepsCore prims.core signed i.val - chainStepsCore prims.core forged i.val - 1)) =
      signature[i.val]

/-- Different messages with the same recovered WOTS key yield either a preimage
of a disclosed chain value or a collision at a chain/compression address.
There is no random-oracle or collision-freedom assumption in this extraction. -/
theorem changed_message_witness (prims : Primitives p) (valid : p.Valid)
    (laws : prims.core.ByteLaws) (pk : prims.PkSeed) (adrs : Adrs)
    (forged signed : prims.Y) (forgery signature : WotsSig p prims.core)
    (different : forged ≠ signed)
    (sameKey : wotsPkFromSig prims forgery forged pk adrs =
      wotsPkFromSig prims signature signed pk adrs) :
    DisclosedPreimage prims pk adrs forged signed forgery signature ∨
      ChainCollision prims pk adrs ∨ CompressionCollision prims pk adrs := by
  rcases recovery_equal_or_collision prims forgery signature forged signed pk adrs sameKey with
    sameTops | collision
  · obtain ⟨i, hi, earlier⟩ := chainStepsCore_two_encodings valid laws different
    have sameEnd := congrArg (fun tops : Vector prims.Y p.len => tops[i]) sameTops
    simp only [wotsPkFromSigTops_eq_ofFn, Vector.getElem_ofFn] at sameEnd
    rcases earlier_chain_witness prims pk (wotsChainAdrs adrs i)
      forgery[i] signature[i] _ _ (p.w - 1) earlier
      (chainStepsCore_le prims.core signed i) sameEnd with preimage | collision
    · exact Or.inl ⟨⟨i, hi⟩, earlier, preimage⟩
    · obtain ⟨j, hj, hd, he⟩ := collision
      exact Or.inr (Or.inl ⟨⟨i, hi⟩, chainStepsCore prims.core signed i + j,
        by omega, _, _, hd, he⟩)
  · exact Or.inr (Or.inr collision)

/-- A different signature on the same message cannot be dismissed as a replay.
If it has the same recovered WOTS key, it supplies a hash collision. -/
theorem changed_signature_witness (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (message : prims.Y) (forgery signature : WotsSig p prims.core)
    (different : forgery ≠ signature)
    (sameKey : wotsPkFromSig prims forgery message pk adrs =
      wotsPkFromSig prims signature message pk adrs) :
    ChainCollision prims pk adrs ∨ CompressionCollision prims pk adrs := by
  rcases recovery_equal_or_collision prims forgery signature message message pk adrs sameKey with
    sameTops | collision
  · have differentEntry : ∃ i : Fin p.len, forgery[i.val] ≠ signature[i.val] := by
      by_contra h
      push Not at h
      apply different
      apply Vector.ext
      intro i hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hd⟩ := differentEntry
    have sameEnd := congrArg (fun tops : Vector prims.Y p.len => tops[i.val]) sameTops
    simp only [wotsPkFromSigTops_eq_ofFn, Vector.getElem_ofFn] at sameEnd
    obtain ⟨j, hj, hdiff, he⟩ := chain_collision prims pk (wotsChainAdrs adrs i.val)
      forgery[i.val] signature[i.val] (chainStepsCore prims.core message i.val)
      (p.w - 1 - chainStepsCore prims.core message i.val) hd sameEnd
    exact Or.inl ⟨i, chainStepsCore prims.core message i.val + j, by omega, _, _, hdiff, he⟩
  · exact Or.inr collision

/-- Strong one-time forgery extraction for the actual message encoding.
Both a new message and a new signature on the old message are covered. -/
theorem strong_forgery_witness (prims : Primitives p) (valid : p.Valid)
    (laws : prims.core.ByteLaws) (pk : prims.PkSeed) (adrs : Adrs)
    (forged signed : prims.Y) (forgery signature : WotsSig p prims.core)
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameKey : wotsPkFromSig prims forgery forged pk adrs =
      wotsPkFromSig prims signature signed pk adrs) :
    DisclosedPreimage prims pk adrs forged signed forgery signature ∨
      ChainCollision prims pk adrs ∨ CompressionCollision prims pk adrs := by
  by_cases sameMessage : forged = signed
  · subst forged
    exact Or.inr (changed_signature_witness prims pk adrs signed forgery signature
      (fun h => fresh (by rw [h])) sameKey)
  · exact changed_message_witness prims valid laws pk adrs forged signed forgery signature
      sameMessage sameKey

/-- This checksum/encoding fact is for Candidate 1's actual node bytes.
Every changed message needs at least one chain position earlier than the
position disclosed in the signature on the old message. -/
theorem candidate_earlier_digit (forged signed : ShrincsSha2.Node) (different : forged ≠ signed) :
    ∃ i, i < 35 ∧
      chainStepsCore ShrincsSha2.primitives.core forged i <
        chainStepsCore ShrincsSha2.primitives.core signed i :=
  chainStepsCore_two_encodings ShrincsSha2.params_valid
    (Concrete.sha2Primitives_byteLaws _) different

/-- Both public and secret primitives use the contest's actual framed hash. -/
abbrev rawPrimitives (hash : ShrincsGolf.Hash) : Primitives ShrincsSha2.params :=
  ShrincsFullOracle.FixedAnswer.primitives ShrincsSha2.primitives.core
    (ShrincsRawOracle.answers hash)

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) :
    f <$> x = f x := rfl

/-- Different node lists at a common WOTS address really are different raw
queries, and equality of their node outputs is equality of the actual low
128 bits. This is not inferred from a typed-oracle assumption. -/
theorem raw_public_collision (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node)
    (adrs : (rawPrimitives hash).AdrsKey) (xs ys : List ShrincsSha2.Node)
    (different : xs ≠ ys)
    (sameAnswer : (rawPrimitives hash).Thash pk adrs xs =
      (rawPrimitives hash).Thash pk adrs ys) :
    let qx := ShrincsRawOracle.request (.publicHash (.thash pk adrs xs))
    let qy := ShrincsRawOracle.request (.publicHash (.thash pk adrs ys))
    qx ≠ qy ∧ (hash qx).extractLsb' 0 128 = (hash qy).extractLsb' 0 128 := by
  dsimp only
  constructor
  · intro h
    exact different (ShrincsRawEncoding.thash_injective h).2.2
  · simp only [rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
      ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
      simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output] at sameAnswer
    simpa only [ShrincsBytes.pack_unpack] using congrArg ShrincsBytes.pack sameAnswer

/-- Instantiation for Candidate 1's raw-oracle implementation. This is an
extraction statement; the existential witnesses alone are not a security bound.
`earlier_chain_witness` identifies the computed chain values needed when proving
that the extracted witness belongs to a verifier's query trace. -/
theorem candidate_strong_forgery_witness (hash : ShrincsGolf.Hash)
    (pk : ShrincsSha2.Node) (adrs : Adrs) (forged signed : ShrincsSha2.Node)
    (forgery signature : WotsSig ShrincsSha2.params (rawPrimitives hash).core)
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameKey : wotsPkFromSig (rawPrimitives hash) forgery forged pk adrs =
      wotsPkFromSig (rawPrimitives hash) signature signed pk adrs) :
    DisclosedPreimage (rawPrimitives hash) pk adrs forged signed forgery signature ∨
      ChainCollision (rawPrimitives hash) pk adrs ∨ CompressionCollision (rawPrimitives hash) pk adrs :=
  strong_forgery_witness (rawPrimitives hash) ShrincsSha2.params_valid
    ⟨fun _ _ h => h⟩ pk adrs forged signed forgery signature fresh sameKey

end ShrincsGolfCandidate.ShrincsWotsSecurity

#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.earlier_chain_witness
#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.recovery_equal_or_collision
#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.candidate_earlier_digit
#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.strong_forgery_witness
#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.candidate_strong_forgery_witness
#print axioms ShrincsGolfCandidate.ShrincsWotsSecurity.raw_public_collision
