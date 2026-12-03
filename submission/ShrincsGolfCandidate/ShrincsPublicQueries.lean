import ShrincsGolfCandidate.ShrincsAddressDomain
import ShrincsGolfCandidate.ShrincsQueryDomain
import ShrincsGolfCandidate.ShrincsRawSigningBounds

/-!
# Public address provenance throughout Candidate 1

Every public tweak in keygen, signing and verification is the encoding of a
canonical address fitting the short format. The proofs follow the actual
component constructors, including every leaf in the signing subtrees and every
ancestor during verification. They hold for all oracle answers and arbitrary
fixed-width signatures, not only honest accepting runs.

Together with `ShrincsAddressDomain.public_request_injective`, these facts close
the representation gap before the public address is reduced to 22 bytes. They
do not supply a probabilistic security reduction.
-/

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace ShrincsGolfCandidate.ShrincsPublicQueries

open SLHDSA OracleComp ShrincsRawOracle ShrincsAddressDomain

private abbrev core := ShrincsSha2.primitives.core
private abbrev vp : ValidatedParams := ⟨ShrincsSha2.params, ShrincsSha2.params_valid⟩

/-- Public tweaks have a canonical structured origin; the other primitive
families do not pass through the checked public-address projection. -/
def Reachable : TypedRequest → Prop
  | .publicHash (.thash _ key _) => ∃ a, Valid a ∧ core.adrsToKey a = key
  | _ => True

private abbrev Good {α : Type} (p : OracleComp TypedSpec α) :=
  AllQueriesSatisfy p Reachable

private theorem good_pure {α : Type} (x : α) : Good (pure x) := by trivial

private theorem good_bind {α β : Type} (p : OracleComp TypedSpec α)
    (f : α → OracleComp TypedSpec β) (hp : Good p) (hf : ∀ x, Good (f x)) :
    Good (p >>= f) := allQueriesSatisfy_bind hp hf

private theorem thash_good (pk : ShrincsSha2.Node) (a : Adrs) (ha : Valid a)
    (xs : List ShrincsSha2.Node) :
    Good (ShrincsFullOracle.tl core pk a xs) :=
  ⟨⟨a, ha, rfl⟩, fun _ => trivial⟩

private theorem prf_good (pk sk : ShrincsSha2.Node) (a : Adrs) :
    Good (ShrincsFullOracle.prf core pk sk a) := ⟨trivial, fun _ => trivial⟩

private theorem chain_good (pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (chain : Nat) (hc : chain < 35) (x : ShrincsSha2.Node) (start count : Nat)
    (hs : start + count ≤ 15) :
    Good (ShrincsFullOracle.publicProgram core (chainWith (PublicHash.f core pk) (wotsChainAdrs a chain) x start count)) := by
  induction count with
  | zero => trivial
  | succ count ih =>
      simp only [chainWith, public_bind]
      exact good_bind _ _ (ih (by omega)) (fun y =>
        thash_good pk _ (wots_step_valid a ha chain (start + count) hc (by omega)) [y])

private theorem wotsTops_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.wotsTops core sk pk a) := by
  apply allQueriesSatisfy_ofFnM
  intro i
  exact good_bind _ _ (prf_good pk sk _) (fun x =>
    chain_good pk a ha i.val i.isLt x 0 15 (by decide))

private theorem wotsPk_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.wotsPk core sk pk a) :=
  good_bind _ _ (wotsTops_good sk pk a ha)
    (fun tops => thash_good pk _ (wots_pk_valid a ha) tops.toList)

private theorem wotsSign_good (m sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.wotsSignature core m sk pk a) := by
  apply allQueriesSatisfy_ofFnM
  intro i
  exact good_bind _ _ (prf_good pk sk _) (fun x =>
    chain_good pk a ha i.val i.isLt x 0 _ (by
      have hb := chainStepsCore_le core m i.val
      change chainStepsCore core m i.val ≤ 15 at hb
      omega))

private theorem wotsRecovery_good (sig : WotsSig ShrincsSha2.params core)
    (m pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.publicProgram core (wotsPkFromSigM core sig m pk a)) := by
  unfold wotsPkFromSigM wotsPkFromSigWith
  rw [public_bind]
  apply good_bind
  · unfold wotsPkFromSigTopsWith
    rw [public_ofFnM]
    apply allQueriesSatisfy_ofFnM
    intro i
    apply chain_good pk a ha i.val i.isLt
    have hb := chainStepsCore_le core m i.val
    change chainStepsCore core m i.val ≤ 15 at hb
    change chainStepsCore core m i.val + (15 - chainStepsCore core m i.val) ≤ 15
    omega
  · intro tops
    exact thash_good pk _ (wots_pk_valid a ha) tops.toList

/-- Every internal-node index stays inside the containing tree's leaf range.
FORS uses ten trees at height 13; XMSS uses one tree at height 9. -/
private theorem subtree_index_lt (height nodeHeight index tree cap : Nat)
    (_hh : nodeHeight ≤ height) (ht : tree < cap)
    (hi : index / 2^(height - nodeHeight) = tree) :
    index < cap * 2^height := by
  have hpow : 0 < 2^(height - nodeHeight) := pow_pos (by decide) _
  have hdiv : index / 2^(height - nodeHeight) < cap := by omega
  have hi' := (Nat.div_lt_iff_lt_mul hpow).mp hdiv
  have hp : 2^(height - nodeHeight) ≤ 2^height :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact lt_of_lt_of_le hi' (Nat.mul_le_mul_left cap hp)

private theorem xmssLeaf_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (i : Nat) (hi : i < 512) :
    Good (ShrincsFullOracle.xmssLeaf core sk pk a i) :=
  wotsPk_good sk pk _ (wots_leaf_base a ha i hi)

private theorem xmssNode_good (pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (h i : Nat) (hh : h ≤ 9) (hi : i < 512) (l r : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.xmssNode core pk a h i l r) :=
  thash_good pk _ (xmss_node_valid a ha h i hh hi) [l, r]

private theorem xmssRoot_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.xmssRoot core sk pk a) := by
  apply PerfectMerkleTree.merkleRootM_pred_of_subtree
    (fun p => Good p) (fun _ _ => good_bind _ _)
  · intro i hi
    apply xmssLeaf_good sk pk a ha i
    change i / 512 = 0 at hi
    omega
  · intro h i _ hh hi l r
    exact xmssNode_good pk a ha h i hh
      (subtree_index_lt 9 h i 0 1 hh (by decide) hi) l r

private theorem xmssSign_good (m sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (idx : Nat) (hi : idx < 512) :
    Good (ShrincsFullOracle.xmssSignature core m sk pk a idx) := by
  apply good_bind
  · apply PerfectMerkleTree.intrinsicAuthPathM_pred_of_tree
      (fun p => Good p) good_pure (fun _ _ => good_bind _ _)
    · intro i hj
      apply xmssLeaf_good sk pk a ha i
      change i / 512 = idx / 512 at hj
      omega
    · intro h i _ hh hj l r
      exact xmssNode_good pk a ha h i hh
        (subtree_index_lt 9 h i (idx / 512) 1 hh (by omega) hj) l r
  · intro path
    exact good_bind _ _ (wotsSign_good m sk pk _ (wots_leaf_base a ha idx hi))
      (fun _ => good_pure _)

private theorem xmssRecovery_good (m pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (idx : Nat) (hi : idx < 512) (sig : XmssSig ShrincsSha2.params core) :
    Good (ShrincsFullOracle.publicProgram core (xmssPkFromSigM core idx sig m pk a)) := by
  unfold xmssPkFromSigM xmssPkFromSigWith
  rw [public_bind]
  apply good_bind _ _ (wotsRecovery_good sig.wots m pk _ (wots_leaf_base a ha idx hi))
  intro leaf
  rw [public_climb]
  apply PerfectMerkleTree.climbM_pred_of_ancestors
    (fun p => Good p) good_pure (fun _ _ => good_bind _ _)
  intro h _ hh l r
  have hh' : h ≤ 9 := by simpa only [Vector.length_toList, ShrincsSha2.params] using hh
  exact xmssNode_good pk a ha h (idx / 2^h) hh'
    (lt_of_le_of_lt (Nat.div_le_self _ _) hi) l r

private theorem forsLeaf_good (sk pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (idx : Nat) (hi : idx < 524288) :
    Good (ShrincsFullOracle.forsLeaf core sk pk a idx) :=
  good_bind _ _ (prf_good pk sk _) (fun x =>
    thash_good pk _ (fors_node_valid a ha 0 idx (by decide) hi) [x])

private theorem forsNode_good (pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a)
    (h i : Nat) (hh : h ≤ 16) (hi : i < 524288) (l r : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.forsNode core pk a h i l r) :=
  thash_good pk _ (fors_node_valid a ha h i hh hi) [l, r]

private theorem forsSign_good_gen {p : Params} (c : CorePrimitives p)
    (P : ShrincsFullOracle.Request c → Prop)
    (sk : c.SkSeed) (pk : c.PkSeed) (a : Adrs)
    (hleaf : ∀ j, j < 524288 → AllQueriesSatisfy (ShrincsFullOracle.forsLeaf c sk pk a j) P)
    (hnode : ∀ h j l r, h ≤ 16 → j < 524288 → AllQueriesSatisfy (ShrincsFullOracle.forsNode c pk a h j l r) P)
    (hprf : ∀ adrs, AllQueriesSatisfy (ShrincsFullOracle.prf c pk sk adrs) P)
    (m : List Byte) (hk : p.k = 8) (hpa : p.a = 16) :
    AllQueriesSatisfy (ShrincsFullOracle.forsSignature c m sk pk a) P := by
  have hpow : 2 ^ p.a = 65536 := by rw [hpa]; decide
  unfold ShrincsFullOracle.forsSignature
  apply allQueriesSatisfy_ofFnM
  intro i
  have hi : i.val < 8 := hk ▸ i.isLt
  have hf : forsIdx p m i.val < 65536 := hpow ▸ forsIdx_lt p m i.val
  apply allQueriesSatisfy_bind
  · apply PerfectMerkleTree.intrinsicAuthPathM_pred_of_tree
      (fun q => AllQueriesSatisfy q P) (fun _ => by trivial) (fun _ _ => allQueriesSatisfy_bind)
    · intro j hj
      rw [hpow] at hj
      exact hleaf j (by omega)
    · intro h j _ hh' hj l r
      rw [hpow] at hj
      have hsub := subtree_index_lt p.a h j ((i.val * 65536 + forsIdx p m i.val) / 65536) 8 hh' (by omega) hj
      rw [hpow] at hsub
      exact hnode h j l r (by omega) (by omega)
  · intro path
    exact allQueriesSatisfy_bind (hprf _) (fun _ => by trivial)

private theorem forsSign_good (m : List Byte) (sk pk : ShrincsSha2.Node) (a : Adrs)
    (ha : BaseFits a) :
    Good (ShrincsFullOracle.forsSignature core m sk pk a) :=
  forsSign_good_gen core Reachable sk pk a
    (fun j hj => forsLeaf_good sk pk a ha j hj)
    (fun h j l r hh hj => forsNode_good pk a ha h j hh hj l r)
    (fun adrs => prf_good pk sk adrs)
    m rfl rfl

private theorem forsRecovery_good (sig : ForsSigCore ShrincsSha2.params core)
    (m : List Byte) (pk : ShrincsSha2.Node) (a : Adrs) (ha : BaseFits a) :
    Good (ShrincsFullOracle.publicProgram core (forsPkFromSigM core sig m pk a)) := by
  unfold forsPkFromSigM forsPkFromSigWith
  rw [public_bind]
  apply good_bind
  · rw [public_ofFnM]
    apply allQueriesSatisfy_ofFnM
    intro i
    have hi : i.val < 8 := i.isLt
    have hpa : 2 ^ ShrincsSha2.params.a = 65536 := by decide
    have hf : forsIdx ShrincsSha2.params m i.val < 65536 := by
      simpa [hpa] using forsIdx_lt ShrincsSha2.params m i.val
    have hidx : i.val * 2 ^ ShrincsSha2.params.a + forsIdx ShrincsSha2.params m i.val < 524288 := by
      rw [hpa]; omega
    rw [public_bind]
    apply good_bind _ _ (thash_good pk _ (fors_node_valid a ha 0 _ (by decide) hidx) _)
    intro leaf
    rw [public_climb]
    apply PerfectMerkleTree.climbM_pred_of_ancestors
      (fun p => Good p) good_pure (fun _ _ => good_bind _ _)
    intro h _ hh l r
    have hh' : h ≤ 16 := by simpa only [Vector.length_toList, ShrincsSha2.params] using hh
    exact forsNode_good pk a ha h _ hh'
      (lt_of_le_of_lt (Nat.div_le_self _ _) hidx) l r
  · intro roots
    exact thash_good pk _ (fors_pk_valid a ha) roots.toList

private theorem signLayers_good (sk pk : ShrincsSha2.Node) (recoverFinal : Bool)
    (pos : LayerPosition vp) (layers : Nat)
    (h : pos.layer.val + layers = 5) (m : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.signLayers vp core sk pk
      recoverFinal pos layers h m) := by
  induction layers using Nat.twoStepInduction generalizing pos recoverFinal m with
  | zero => trivial
  | one =>
      apply good_bind _ _ (xmssSign_good m sk pk _ (position_base pos) _ pos.leaf.isLt)
      intro sig
      cases recoverFinal
      · exact good_pure _
      · exact good_bind _ _
          (xmssRecovery_good m pk _ (position_base pos) _ pos.leaf.isLt sig)
          (fun _ => good_pure _)
  | more layers _ ih =>
      apply good_bind _ _ (xmssSign_good m sk pk _ (position_base pos) _ pos.leaf.isLt)
      intro sig
      apply good_bind _ _
        (xmssRecovery_good m pk _ (position_base pos) _ pos.leaf.isLt sig)
      intro root
      exact good_bind _ _ (ih _ _ _ _) (fun _ => good_pure _)

private theorem recoverLayers_good (pk : ShrincsSha2.Node)
    (pos : LayerPosition vp) (layers : Nat)
    (h : pos.layer.val + layers = 5) (m : ShrincsSha2.Node)
    (sigs : Vector (XmssSig ShrincsSha2.params core) layers) :
    Good (ShrincsFullOracle.publicProgram core (GeneralHypertree.recoverFromPositionM
      vp core pk pos layers h m sigs)) := by
  induction layers using Nat.twoStepInduction generalizing pos m with
  | zero => trivial
  | one => exact xmssRecovery_good m pk _ (position_base pos) _ pos.leaf.isLt sigs.head
  | more layers _ ih =>
      change Good (ShrincsFullOracle.publicProgram core (_ >>= _))
      rw [public_bind]
      exact good_bind _ _
        (xmssRecovery_good m pk _ (position_base pos) _ pos.leaf.isLt sigs.head)
        (fun root => ih _ _ _ sigs.tail)

theorem typed_keygen_reachable (sk prfSeed pk : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.keygen vp core sk prfSeed pk) :=
  good_bind _ _ (xmssRoot_good sk pk _ (by unfold BaseFits; decide))
    (fun _ => good_pure _)

theorem typed_sign_reachable (m : List Byte) (sk : SecretKeyCore core)
    (randomizer : ShrincsSha2.Node) :
    Good (ShrincsFullOracle.sign vp core m sk randomizer) := by
  apply good_bind
  · exact ⟨trivial, fun _ => trivial⟩
  · intro randomness
    apply good_bind
    · exact ⟨trivial, fun _ => trivial⟩
    · intro digest
      apply good_bind _ _ (forsSign_good _ sk.skSeed sk.pkSeed _ (fors_base _))
      intro forsSig
      apply good_bind _ _ (forsRecovery_good forsSig _ sk.pkSeed _ (fors_base _))
      intro forsPk
      exact good_bind _ _ (signLayers_good _ _ _ _ _ _ _) (fun _ => good_pure _)

theorem typed_verify_reachable (m : List Byte) (sig : ShrincsSha2.Signature)
    (pk : ShrincsSha2.PublicKey) :
    Good (ShrincsFullOracle.verify vp core m sig pk) := by
  unfold ShrincsFullOracle.verify GeneralScheme.verifyInternalM
  rw [public_bind]
  apply good_bind
  · exact ⟨trivial, fun _ => trivial⟩
  · intro digest
    rw [public_bind]
    apply good_bind _ _ (forsRecovery_good sig.fors _ pk.pkSeed _ (fors_base _))
    intro forsPk
    unfold GeneralHypertree.verifyM
    rw [public_bind]
    exact good_bind _ _ (recoverLayers_good pk.pkSeed _ 5 _ forsPk sig.hypertree)
      (fun _ => good_pure _)

theorem keygen_reachable (pk : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey) :
    AllQueriesSatisfy (ShrincsCompactOracle.keygen pk secret) Reachable :=
  good_bind _ _ (typed_keygen_reachable _ _ _) (fun _ => good_pure _)

theorem sign_reachable (pk : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey)
    (m : LegacyGolf.Message) :
    AllQueriesSatisfy (ShrincsCompactOracle.sign pk secret m) Reachable :=
  good_bind _ _ (typed_keygen_reachable _ _ _) (fun keys =>
    good_bind _ _ (typed_sign_reachable _ keys.2 _) (fun _ => good_pure _))

theorem verify_reachable (pk : ShrincsSha2.Node) (m : LegacyGolf.Message)
    (root : LegacyGolf.PublicKey) (sig : ShrincsCompact.Signature) :
    AllQueriesSatisfy (ShrincsCompactOracle.verify pk m root sig) Reachable :=
  typed_verify_reachable _ _ _

/-- An observable consequence: every reachable public tweak takes the short raw
encoding branch. This includes all rejecting verification paths. -/
theorem reachable_compact {pk : ShrincsSha2.Node} {key : Bytes 22}
    {xs : List ShrincsSha2.Node} (h : Reachable (.publicHash (.thash pk key xs))) :
    ∃ small, encodeAddress key = .inl small := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨_, encoded_compact ha⟩

end ShrincsGolfCandidate.ShrincsPublicQueries

#print axioms ShrincsGolfCandidate.ShrincsPublicQueries.keygen_reachable
#print axioms ShrincsGolfCandidate.ShrincsPublicQueries.sign_reachable
#print axioms ShrincsGolfCandidate.ShrincsPublicQueries.verify_reachable
