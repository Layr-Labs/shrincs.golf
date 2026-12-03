import ShrincsGolfCandidate.ShrincsRawEncoding

/-!
# Structured addresses at both encoding boundaries

The public SHA2 address projection checks canonicality before producing 22 bytes;
an invalid address produces the zero key. The later compact/raw encoding cannot
undo that alias. Here we prove the domain conditions for Candidate 1's address
constructors and injectivity through both boundaries on that domain.

These are representation facts. They do not assume collision resistance of the
hash output, nor establish the signature scheme's forgery bound.
-/

namespace ShrincsGolfCandidate.ShrincsAddressDomain

open SLHDSA ShrincsRawOracle ShrincsRawEncoding

abbrev core := ShrincsSha2.primitives.core

/-- Fields retained by the component constructors. Other fields are reset. -/
def BaseFits (a : Adrs) : Prop :=
  a.layer < 5 ∧ a.tree < 2^36 ∧ a.word1 < 512

/-- Both the checked SHA2 projection and the short raw format accept the address. -/
def Valid (a : Adrs) : Prop := a.isCanonical = true ∧ CompactFits a

theorem key_eq_bytes {a : Adrs} (ha : Valid a) :
    core.adrsToKey a = addressBytes a := by
  apply Concrete.sha2AdrsKey_eq_compressed
  · exact ha.1
  all_goals
    simp only [Adrs.Fits]
    have := ha.2
    unfold CompactFits at this
    norm_num
    omega

theorem encoded_compact {a : Adrs} (ha : Valid a) :
    encodeAddress (core.adrsToKey a) = .inl (compactAddress (addressBytes a)) := by
  rw [key_eq_bytes ha, encodeAddress_compact a ha.2]

/-- A structured public address remains distinguishable through the complete
request encoding, including seed, node arity and node order. -/
theorem public_request_injective {a b : Adrs} (ha : Valid a) (hb : Valid b)
    {pk₁ pk₂ : ShrincsSha2.Node} {xs₁ xs₂ : List ShrincsSha2.Node}
    (h : request (.publicHash (.thash pk₁ (core.adrsToKey a) xs₁)) =
      request (.publicHash (.thash pk₂ (core.adrsToKey b) xs₂))) :
    pk₁ = pk₂ ∧ a = b ∧ xs₁ = xs₂ := by
  obtain ⟨hp, hab, hx⟩ := thash_injective h
  rw [key_eq_bytes ha, key_eq_bytes hb] at hab
  exact ⟨hp, addressBytes_injective (compactFits_addressFits ha.2)
    (compactFits_addressFits hb.2) hab, hx⟩

/-- In particular, different address types cannot alias even with different data. -/
theorem public_roles_separate {a b : Adrs} (ha : Valid a) (hb : Valid b)
    (ht : a.type ≠ b.type) (pk₁ pk₂ : ShrincsSha2.Node)
    (xs₁ xs₂ : List ShrincsSha2.Node) :
    request (.publicHash (.thash pk₁ (core.adrsToKey a) xs₁)) ≠
      request (.publicHash (.thash pk₂ (core.adrsToKey b) xs₂)) := by
  intro h
  exact ht (congrArg Adrs.type (public_request_injective ha hb h).2.1)

theorem wots_step_valid (a : Adrs) (ha : BaseFits a) (chain step : Nat)
    (hc : chain < 35) (hs : step < 15) :
    Valid ((wotsChainAdrs a chain).setHashAddress step) := by
  rcases ha with ⟨hl, ht, hk⟩
  change Valid ⟨a.layer, a.tree, 0, a.word1, chain, step⟩
  simp [Valid, CompactFits, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  omega

theorem wots_pk_valid (a : Adrs) (ha : BaseFits a) : Valid (wotsPkAdrs a) := by
  rcases ha with ⟨hl, ht, hk⟩
  change Valid ⟨a.layer, a.tree, 1, a.word1, 0, 0⟩
  simp [Valid, CompactFits, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  omega

theorem xmss_node_valid (a : Adrs) (ha : BaseFits a) (height index : Nat)
    (hh : height ≤ 9) (hi : index < 512) :
    Valid (xmssNodeAdrs a height index) := by
  rcases ha with ⟨hl, ht, hk⟩
  change Valid ⟨a.layer, a.tree, 2, 0, height, index⟩
  simp [Valid, CompactFits, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  omega

theorem fors_node_valid (a : Adrs) (ha : BaseFits a) (height index : Nat)
    (hh : height ≤ 16) (hi : index < 524288) :
    Valid (forsNodeAdrs a height index) := by
  rcases ha with ⟨hl, ht, hk⟩
  change Valid ⟨a.layer, a.tree, 3, a.word1, height, index⟩
  simp [Valid, CompactFits, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  omega

theorem fors_pk_valid (a : Adrs) (ha : BaseFits a) : Valid (forsPkAdrs a) := by
  rcases ha with ⟨hl, ht, hk⟩
  change Valid ⟨a.layer, a.tree, 4, a.word1, 0, 0⟩
  simp [Valid, CompactFits, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  omega

theorem wots_leaf_base (a : Adrs) (ha : BaseFits a) (i : Nat) (hi : i < 512) :
    BaseFits (wotsLeafAdrs a i) := by
  simpa [BaseFits, wotsLeafAdrs, Adrs.setKeyPairAddress, Adrs.setTypeAndClear]
    using And.intro ha.1 (And.intro ha.2.1 hi)

theorem position_base (pos : LayerPosition ShrincsSha2.validated) : BaseFits pos.toAdrs := by
  have hl : pos.layer.val < 5 := pos.layer.isLt
  have ht := pos.tree.isLt
  have hb : 2 ^ layerTreeHeight ShrincsSha2.validated pos.layer.val ≤ 2^36 := by
    apply Nat.pow_le_pow_right (by decide)
    change (5 - (pos.layer.val + 1)) * 9 ≤ 36
    omega
  simp only [BaseFits, LayerPosition.toAdrs, Adrs.zero, Adrs.setLayerAddress,
    Adrs.setTreeAddress]
  omega

theorem fors_base (parts : DigestParts ShrincsSha2.params) : BaseFits parts.forsAdrs := by
  have ht : parts.idxTree.val < 2^36 := parts.idxTree.isLt
  have hl : parts.idxLeaf.val < 512 := parts.idxLeaf.isLt
  simp only [BaseFits, DigestParts.forsAdrs, Adrs.zero, Adrs.setTreeAddress,
    Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  omega

/-- Canonicality is essential independently of the numeric widths: a nonzero
unused word fails the first check and aliases the genuine zero WOTS address.
The component lemmas above rule out this case. -/
theorem noncanonical_alias :
    core.adrsToKey (Adrs.zero.setTypeAndClear .wotsPk |>.setTreeIndex 1) =
      core.adrsToKey Adrs.zero := by
  change Concrete.sha2AdrsKey ((Adrs.zero.setTypeAndClear .wotsPk).setTreeIndex 1) =
    Concrete.sha2AdrsKey Adrs.zero
  decide

end ShrincsGolfCandidate.ShrincsAddressDomain

#print axioms ShrincsGolfCandidate.ShrincsAddressDomain.public_request_injective
#print axioms ShrincsGolfCandidate.ShrincsAddressDomain.public_roles_separate
#print axioms ShrincsGolfCandidate.ShrincsAddressDomain.noncanonical_alias
