import ShrincsGolfCandidate.ShrincsWotsSecurity

/-! Strong XMSS forgery extraction, including changes confined to the authentication path.
These are deterministic witnesses; their query-trace membership and probability bounds
remain obligations of the security reduction. -/
namespace ShrincsGolfCandidate.ShrincsXmssSecurity

open SLHDSA OracleComp
open AddressedMerkleTree BinaryTree PerfectMerkleTree

set_option backward.isDefEq.respectTransparency false

/-- Unequal openings at one leaf index with equal recovered roots expose a
collision at a common ancestor, even when their leaf values are identical. -/
theorem opening_collision {Y : Type} {height : Nat}
    (hash : Nat → Nat → Y → Y → Y) (idx : Nat) (x y : Y)
    (path path' : Vector Y height)
    (different : (x, path) ≠ (y, path'))
    (sameRoot : climb hash idx x path.toList = climb hash idx y path'.toList) :
    ∃ h, 0 < h ∧ h ≤ height ∧ ∃ left right : Y × Y,
      left ≠ right ∧ hash h (idx / 2 ^ h) left.1 left.2 =
        hash h (idx / 2 ^ h) right.1 right.2 := by
  classical
  let leaf := SkeletonLeafIndex.ofNat height idx
  let first : List.Vector Y leaf.depth := ⟨path.toList.reverse, by simp [leaf]⟩
  let second : List.Vector Y leaf.depth := ⟨path'.toList.reverse, by simp [leaf]⟩
  have hd : (x, first) ≠ (y, second) := by
    intro he
    apply different
    have hxy : x = y := congrArg Prod.fst he
    refine Prod.ext hxy ?_
    have hp := congrArg (fun pair : Y × List.Vector Y leaf.depth => pair.2.val) he
    have hp' : path.toList = path'.toList := by
      simpa only [first, second, List.reverse_reverse] using congrArg List.reverse hp
    exact Vector.toList_inj.mp hp'
  have hr : getPutativeRootAddressedWithHash (nodeHashAt hash height (idx / 2 ^ height))
      leaf x first = getPutativeRootAddressedWithHash
        (nodeHashAt hash height (idx / 2 ^ height)) leaf y second := by
    rw [climb_eq hash idx x path.toList (by simp : path.toList.length = height),
      climb_eq hash idx y path'.toList (by simp : path'.toList.length = height)] at sameRoot
    exact sameRoot
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (findCollisionAddressed_isSome_of_opening_ne _ leaf first second x y hr hd)
  have hs := findCollisionAddressed_sound _ leaf first second x y w hw
  have ha := findCollisionAddressed_isAncestorOf _ leaf first second x y w hw
  have hi := natAddr_index_of_isAncestorOf_ofNat ha
  have hh := w.1.natAddr_height_pos_le (idx / 2 ^ height)
  refine ⟨(w.1.natAddr (idx / 2 ^ height)).height, hh.1, hh.2,
    (w.2.1, w.2.2.1), (w.2.2.2.1, w.2.2.2.2), hs.1, ?_⟩
  simpa only [nodeHashAt, hi] using hs.2

variable {p : Params}

def TreeCollision (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (idx : Nat) : Prop :=
  ∃ h, 0 < h ∧ h ≤ p.hp ∧ ∃ left right : prims.Y × prims.Y,
    left ≠ right ∧
    prims.H pk (xmssNodeAdrs adrs h (idx / 2 ^ h)) left.1 left.2 =
      prims.H pk (xmssNodeAdrs adrs h (idx / 2 ^ h)) right.1 right.2

/-- Equal recovered XMSS roots either have the same WOTS key and path,
or yield a collision on the authentication path. -/
theorem recovery_equal_or_collision (prims : Primitives p) (pk : prims.PkSeed)
    (adrs : Adrs) (idx : Nat) (message message' : prims.Y)
    (sig sig' : XmssSig p prims)
    (sameRoot : xmssPkFromSig prims idx sig message pk adrs =
      xmssPkFromSig prims idx sig' message' pk adrs) :
    (wotsPkFromSig prims sig.wots message pk (wotsLeafAdrs adrs idx) =
      wotsPkFromSig prims sig'.wots message' pk (wotsLeafAdrs adrs idx) ∧ sig.auth = sig'.auth) ∨
      TreeCollision prims pk adrs idx := by
  classical
  by_cases he : (wotsPkFromSig prims sig.wots message pk (wotsLeafAdrs adrs idx), sig.auth) =
      (wotsPkFromSig prims sig'.wots message' pk (wotsLeafAdrs adrs idx), sig'.auth)
  · exact Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · right
    rw [xmssPkFromSig_eq_climb, xmssPkFromSig_eq_climb] at sameRoot
    exact opening_collision (xmssNodeHash prims pk adrs) idx _ _ sig.auth sig'.auth he sameRoot

/-- A fresh XMSS message/signature pair recovering the same root either
breaks the underlying WOTS instance or supplies an authentication-path collision. -/
theorem strong_forgery_witness (prims : Primitives p) (valid : p.Valid)
    (laws : prims.core.ByteLaws) (pk : prims.PkSeed) (adrs : Adrs) (idx : Nat)
    (forged signed : prims.Y) (forgery signature : XmssSig p prims)
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameRoot : xmssPkFromSig prims idx forgery forged pk adrs =
      xmssPkFromSig prims idx signature signed pk adrs) :
    ShrincsWotsSecurity.DisclosedPreimage prims pk (wotsLeafAdrs adrs idx)
        forged signed forgery.wots signature.wots ∨
      ShrincsWotsSecurity.ChainCollision prims pk (wotsLeafAdrs adrs idx) ∨
      ShrincsWotsSecurity.CompressionCollision prims pk (wotsLeafAdrs adrs idx) ∨
      TreeCollision prims pk adrs idx := by
  rcases recovery_equal_or_collision prims pk adrs idx forged signed forgery signature sameRoot with
    ⟨sameKey, samePath⟩ | collision
  · have freshWots : (forged, forgery.wots) ≠ (signed, signature.wots) := by
      intro he
      apply fresh
      have hm : forged = signed := congrArg Prod.fst he
      apply Prod.ext hm
      cases forgery
      cases signature
      simp_all only [Prod.mk.injEq]
    rcases ShrincsWotsSecurity.strong_forgery_witness prims valid laws pk
      (wotsLeafAdrs adrs idx) forged signed forgery.wots signature.wots freshWots sameKey with
      preimage | chain | compression
    · exact Or.inl preimage
    · exact Or.inr (Or.inl chain)
    · exact Or.inr (Or.inr (Or.inl compression))
  · exact Or.inr (Or.inr (Or.inr collision))

/-- A tree collision is a collision on distinct framed raw requests, not
merely on a typed abstraction of the public hash. -/
theorem raw_tree_collision (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node)
    (adrs : Adrs) (idx : Nat)
    (collision : TreeCollision (ShrincsWotsSecurity.rawPrimitives hash) pk adrs idx) :
    ∃ h, 0 < h ∧ h ≤ ShrincsSha2.params.hp ∧ ∃ left right : ShrincsSha2.Node × ShrincsSha2.Node,
      left ≠ right ∧
      let address := (ShrincsWotsSecurity.rawPrimitives hash).adrsToKey
        (xmssNodeAdrs adrs h (idx / 2 ^ h))
      let q := ShrincsRawOracle.request (.publicHash (.thash pk address [left.1, left.2]))
      let q' := ShrincsRawOracle.request (.publicHash (.thash pk address [right.1, right.2]))
      q ≠ q' ∧ (hash q).extractLsb' 0 128 = (hash q').extractLsb' 0 128 := by
  obtain ⟨h, positive, bound, left, right, different, same⟩ := collision
  refine ⟨h, positive, bound, left, right, different, ?_⟩
  apply ShrincsWotsSecurity.raw_public_collision
  · intro he
    apply different
    simp only [List.cons.injEq, and_true] at he
    exact Prod.ext he.1 he.2
  · exact same

/-- Specialization to the candidate's actual byte encoding and raw oracle. -/
theorem candidate_strong_forgery_witness (hash : ShrincsGolf.Hash)
    (pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat) (forged signed : ShrincsSha2.Node)
    (forgery signature : XmssSig ShrincsSha2.params (ShrincsWotsSecurity.rawPrimitives hash))
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameRoot : xmssPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) idx forgery forged pk adrs =
      xmssPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) idx signature signed pk adrs) :
    ShrincsWotsSecurity.DisclosedPreimage (ShrincsWotsSecurity.rawPrimitives hash) pk
        (wotsLeafAdrs adrs idx) forged signed forgery.wots signature.wots ∨
      ShrincsWotsSecurity.ChainCollision (ShrincsWotsSecurity.rawPrimitives hash) pk (wotsLeafAdrs adrs idx) ∨
      ShrincsWotsSecurity.CompressionCollision (ShrincsWotsSecurity.rawPrimitives hash) pk (wotsLeafAdrs adrs idx) ∨
      TreeCollision (ShrincsWotsSecurity.rawPrimitives hash) pk adrs idx :=
  strong_forgery_witness (ShrincsWotsSecurity.rawPrimitives hash) ShrincsSha2.params_valid
    ⟨fun _ _ h => h⟩ pk adrs idx forged signed forgery signature fresh sameRoot

end ShrincsGolfCandidate.ShrincsXmssSecurity

#print axioms ShrincsGolfCandidate.ShrincsXmssSecurity.strong_forgery_witness

#print axioms ShrincsGolfCandidate.ShrincsXmssSecurity.raw_tree_collision
#print axioms ShrincsGolfCandidate.ShrincsXmssSecurity.candidate_strong_forgery_witness
