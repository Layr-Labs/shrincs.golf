import ShrincsGolfCandidate.ShrincsRawEncoding

/-!
# Candidate 1 stays inside the injective request domain

Every query of keygen, signing (including root reconstruction), and verification
is admissible for `ShrincsRawEncoding.requestEmbedding`, for every possible
typed-oracle answer. In particular, no secret-PRF address loses high bits in its
initial 22-byte serialization. The Merkle traversal proofs cover all leaves of
each visited subtree, rather than just the message-selected leaf.

Public queries already carry an encoded address. This does not prove that the
earlier conversion from every structured public address preserves its meaning,
nor does it supply a probabilistic security reduction.
-/

namespace ShrincsGolfCandidate.ShrincsQueryDomain

open SLHDSA OracleComp ShrincsRawOracle ShrincsRawEncoding

private abbrev core := ShrincsSha2.primitives.core
private abbrev Good {α : Type} (p : OracleComp TypedSpec α) :=
  AllQueriesSatisfy p Admissible

private theorem good_pure {α : Type} (x : α) : Good (pure x) := by trivial

private theorem good_bind {α β : Type} (p : OracleComp TypedSpec α)
    (f : α → OracleComp TypedSpec β) (hp : Good p) (hf : ∀ x, Good (f x)) :
    Good (p >>= f) := allQueriesSatisfy_bind hp hf

private theorem public_good {α : Type} (p : OracleComp (publicHashSpec core) α) :
    Good (ShrincsFullOracle.publicProgram core p) := by
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q next ih =>
      simp only [ShrincsFullOracle.publicProgram, simulateQ_bind, simulateQ_query]
      exact ⟨by cases q <;> trivial, ih⟩

private theorem prf_good (pk sk : ShrincsSha2.Node) (a : Adrs) (ha : AddressFits a) :
    Good (ShrincsFullOracle.prf core pk sk a) := ⟨ha, fun _ => trivial⟩

private def BaseFits (a : Adrs) : Prop :=
  a.layer < 2^8 ∧ a.tree < 2^64 ∧ a.word1 < 2^32

private theorem wots_address (a : Adrs) (ha : BaseFits a) (i : Fin 35) :
    AddressFits (wotsSkAdrs a i.val) := by
  simp only [AddressFits, wotsSkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
    Adrs.setChainAddress, Adrs.getKeyPairAddress, AddrType.toCode]
  unfold BaseFits at ha
  have := i.isLt
  omega

private theorem wotsTops_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.wotsTops core sk pk a) := by
  apply allQueriesSatisfy_ofFnM
  intro i
  exact good_bind _ _ (prf_good pk sk _ (wots_address a ha i)) (fun _ => public_good _)

private theorem wotsPk_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.wotsPk core sk pk a) :=
  good_bind _ _ (wotsTops_good sk pk a ha) (fun _ => public_good _)

private theorem wotsSignature_good (m sk pk : ShrincsSha2.Node) (a : Adrs)
    (ha : BaseFits a) : Good (ShrincsFullOracle.wotsSignature core m sk pk a) := by
  apply allQueriesSatisfy_ofFnM
  intro i
  exact good_bind _ _ (prf_good pk sk _ (wots_address a ha i)) (fun _ => public_good _)

private theorem wotsLeaf_base (a : Adrs) (ha : BaseFits a) (i : Nat) (hi : i < 512) :
    BaseFits (wotsLeafAdrs a i) := by
  simp only [BaseFits, wotsLeafAdrs, Adrs.setKeyPairAddress, Adrs.setTypeAndClear]
  unfold BaseFits at ha
  omega

private theorem xmssLeaf_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (i : Nat) (hi : i < 512) : Good (ShrincsFullOracle.xmssLeaf core sk pk a i) :=
  wotsPk_good sk pk _ (wotsLeaf_base a ha i hi)

private theorem xmssRoot_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.xmssRoot core sk pk a) := by
  apply PerfectMerkleTree.merkleRootM_pred_of_subtree
    (fun p => Good p) (fun _ _ => good_bind _ _)
  · intro i hi
    apply xmssLeaf_good sk pk a ha i
    change i / 512 = 0 at hi
    omega
  · intros
    exact public_good _

private theorem xmssSignature_good (m sk pk : ShrincsSha2.Node) (a : Adrs)
    (ha : BaseFits a) (i : Nat) (hi : i < 512) :
    Good (ShrincsFullOracle.xmssSignature core m sk pk a i) := by
  apply good_bind
  · apply PerfectMerkleTree.intrinsicAuthPathM_pred_of_tree
      (fun p => Good p) good_pure (fun _ _ => good_bind _ _)
    · intro j hj
      apply xmssLeaf_good sk pk a ha j
      change j / 512 = i / 512 at hj
      omega
    · intros
      exact public_good _
  · intro path
    exact good_bind _ _
      (wotsSignature_good m sk pk _ (wotsLeaf_base a ha i hi)) (fun _ => good_pure _)

private theorem fors_address (a : Adrs) (ha : BaseFits a) (i : Nat) (hi : i < 524288) :
    AddressFits (forsSkAdrs a i) := by
  simp only [AddressFits, forsSkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
    Adrs.setTreeIndex, Adrs.getKeyPairAddress, AddrType.toCode]
  unfold BaseFits at ha
  omega

private theorem forsLeaf_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (i : Nat) (hi : i < 524288) : Good (ShrincsFullOracle.forsLeaf core sk pk a i) :=
  good_bind _ _ (prf_good pk sk _ (fors_address a ha i hi)) (fun _ => public_good _)

private theorem forsSignature_good_gen {p : Params} (c : CorePrimitives p)
    (P : ShrincsFullOracle.Request c → Prop)
    (hpub : ∀ {α} (q : OracleComp (publicHashSpec c) α), AllQueriesSatisfy (ShrincsFullOracle.publicProgram c q) P)
    (hprf : ∀ pk sk adrs, AddressFits adrs → AllQueriesSatisfy (ShrincsFullOracle.prf c pk sk adrs) P)
    (m : List Byte) (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs) (ha : BaseFits a)
    (hk : p.k = 8) (hpa : p.a = 16) :
    AllQueriesSatisfy (ShrincsFullOracle.forsSignature c m sk pk a) P := by
  have hpow : 2 ^ p.a = 65536 := by rw [hpa]; decide
  unfold ShrincsFullOracle.forsSignature
  apply allQueriesSatisfy_ofFnM
  intro i
  have hi : i.val < 8 := hk ▸ i.isLt
  have hidx : forsIdx p m i.val < 65536 := hpow ▸ forsIdx_lt p m i.val
  apply allQueriesSatisfy_bind
  · apply PerfectMerkleTree.intrinsicAuthPathM_pred_of_tree
      (fun q => AllQueriesSatisfy q P) (fun _ => by trivial) (fun _ _ => allQueriesSatisfy_bind)
    · intro j hj
      rw [hpow] at hj
      exact allQueriesSatisfy_bind (hprf pk sk _ (fors_address a ha j (by omega))) (fun _ => hpub _)
    · intros
      exact hpub _
  · intro path
    exact allQueriesSatisfy_bind
      (hprf pk sk _ (fors_address a ha _ (by rw [hpow]; omega)))
      (fun _ => by trivial)

private theorem forsSignature_good (m : List Byte) (sk pk : ShrincsSha2.Node) (a : Adrs)
    (ha : BaseFits a) : Good (ShrincsFullOracle.forsSignature core m sk pk a) :=
  forsSignature_good_gen core Admissible (fun _ => public_good _) (fun pk sk adrs h => prf_good pk sk adrs h)
    m sk pk a ha rfl rfl

private theorem position_base (pos : LayerPosition ShrincsSha2.validated) :
    BaseFits pos.toAdrs := by
  have hl : pos.layer.val < 5 := pos.layer.isLt
  have ht := pos.tree.isLt
  have hb : 2 ^ layerTreeHeight ShrincsSha2.validated pos.layer.val ≤ 2^36 := by
    apply Nat.pow_le_pow_right (by decide)
    change (5 - (pos.layer.val + 1)) * 9 ≤ 36
    omega
  simp only [BaseFits, LayerPosition.toAdrs, Adrs.zero, Adrs.setLayerAddress,
    Adrs.setTreeAddress]
  omega

private theorem fors_base (parts : DigestParts ShrincsSha2.params) :
    BaseFits parts.forsAdrs := by
  have ht : parts.idxTree.val < 2^36 := parts.idxTree.isLt
  have hl : parts.idxLeaf.val < 512 := parts.idxLeaf.isLt
  simp only [BaseFits, DigestParts.forsAdrs, Adrs.zero, Adrs.setTreeAddress,
    Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  omega

private theorem signLayers_good (sk pk : ShrincsSha2.Node) (recoverFinal : Bool)
    (pos : LayerPosition ShrincsSha2.validated) (layers : Nat)
    (h : pos.layer.val + layers = 5) (m : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.signLayers ShrincsSha2.validated core sk pk
      recoverFinal pos layers h m) := by
  induction layers using Nat.twoStepInduction generalizing pos recoverFinal m with
  | zero => trivial
  | one =>
      apply good_bind _ _ (xmssSignature_good m sk pk _ (position_base pos) _ pos.leaf.isLt)
      intro sig
      cases recoverFinal
      · exact good_pure _
      · exact good_bind _ _ (public_good _) (fun _ => good_pure _)
  | more layers _ ih =>
      apply good_bind _ _ (xmssSignature_good m sk pk _ (position_base pos) _ pos.leaf.isLt)
      intro sig
      apply good_bind _ _ (public_good _)
      intro root
      exact good_bind _ _ (ih _ _ _ _) (fun _ => good_pure _)

theorem typed_keygen_admissible (sk prfSeed pk : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.keygen ShrincsSha2.validated core sk prfSeed pk) := by
  apply good_bind _ _ (xmssRoot_good sk pk _ ?_) (fun _ => good_pure _)
  unfold BaseFits
  decide

theorem typed_sign_admissible (m : List Byte) (sk : SecretKeyCore core)
    (randomizer : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.sign ShrincsSha2.validated core m sk randomizer) := by
  apply good_bind
  · exact ⟨trivial, fun _ => trivial⟩
  · intro randomness
    apply good_bind _ _ (public_good _)
    intro digest
    apply good_bind _ _ (forsSignature_good _ sk.skSeed sk.pkSeed _ (fors_base _))
    intro forsSig
    apply good_bind _ _ (public_good _)
    intro forsPk
    exact good_bind _ _ (signLayers_good _ _ _ _ _ _ _) (fun _ => good_pure _)

theorem keygen_admissible (publicSeed : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey) :
    AllQueriesSatisfy (ShrincsCompactOracle.keygen publicSeed secret) Admissible :=
  good_bind _ _ (typed_keygen_admissible _ _ _) (fun _ => good_pure _)

theorem sign_admissible (publicSeed : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey)
    (message : LegacyGolf.Message) :
    AllQueriesSatisfy (ShrincsCompactOracle.sign publicSeed secret message) Admissible :=
  good_bind _ _ (typed_keygen_admissible _ _ _) (fun keys =>
    good_bind _ _ (typed_sign_admissible _ keys.2 _) (fun _ => good_pure _))

theorem verify_admissible (publicSeed : ShrincsSha2.Node) (message : LegacyGolf.Message)
    (root : LegacyGolf.PublicKey) (sig : ShrincsCompact.Signature) :
    AllQueriesSatisfy (ShrincsCompactOracle.verify publicSeed message root sig) Admissible :=
  public_good _

end ShrincsGolfCandidate.ShrincsQueryDomain

#print axioms ShrincsGolfCandidate.ShrincsQueryDomain.keygen_admissible
#print axioms ShrincsGolfCandidate.ShrincsQueryDomain.sign_admissible
#print axioms ShrincsGolfCandidate.ShrincsQueryDomain.verify_admissible
