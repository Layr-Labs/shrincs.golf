import ShrincsGolfCandidate.ShrincsXmssSecurity

/-! Deterministic FORS extraction against the honestly committed forest.
The preimage alternative includes replayed disclosed secrets; the probabilistic
reduction must distinguish covered indices from fresh ones. -/
namespace ShrincsGolfCandidate.ShrincsForsSecurity

open SLHDSA PerfectMerkleTree

set_option backward.isDefEq.respectTransparency false

variable {p : Params}

def index (message : List Byte) (i : Fin p.k) : Nat :=
  i.val * 2 ^ p.a + forsIdx p message i.val

def recoveredRoots (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (message : List Byte) (sig : ForsSigCore p prims.core) : Vector prims.Y p.k :=
  Vector.ofFn fun i => climb (forsNodeHash prims pk adrs) (index message i)
    (prims.F pk (forsNodeAdrs adrs 0 (index message i)) (sig[i.val]).sk)
    (sig[i.val]).auth.toList

def honestRoots (prims : Primitives p) (sk : prims.SkSeed) (pk : prims.PkSeed)
    (adrs : Adrs) : Vector prims.Y p.k :=
  Vector.ofFn fun i => forsRoot prims sk pk adrs i.val

def CompressionCollision (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) : Prop :=
  ∃ roots : Vector prims.Y p.k, roots ≠ honestRoots prims sk pk adrs ∧
    prims.Tl pk (forsPkAdrs adrs) roots.toList =
      prims.Tl pk (forsPkAdrs adrs) (honestRoots prims sk pk adrs).toList

/-- The target input pair is fixed by the honest forest at the stated node. -/
def TreeCollision (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (idx : Nat) : Prop :=
  ∃ h, 0 < h ∧ h ≤ p.a ∧ ∃ pair : prims.Y × prims.Y,
    let left := merkleRoot (forsLeaf prims sk pk adrs) (forsNodeHash prims pk adrs)
      (h - 1) (2 * (idx / 2 ^ h))
    let right := merkleRoot (forsLeaf prims sk pk adrs) (forsNodeHash prims pk adrs)
      (h - 1) (2 * (idx / 2 ^ h) + 1)
    (left, right) ≠ pair ∧
      prims.H pk (forsNodeAdrs adrs h (idx / 2 ^ h)) left right =
        prims.H pk (forsNodeAdrs adrs h (idx / 2 ^ h)) pair.1 pair.2

theorem roots_equal_or_collision (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (message : List Byte)
    (sig : ForsSigCore p prims.core)
    (accepted : forsPkFromSig prims sig message pk adrs = forsPkGen prims sk pk adrs) :
    recoveredRoots prims pk adrs message sig = honestRoots prims sk pk adrs ∨
      CompressionCollision prims sk pk adrs := by
  classical
  by_cases h : recoveredRoots prims pk adrs message sig = honestRoots prims sk pk adrs
  · exact Or.inl h
  · refine Or.inr ⟨_, h, ?_⟩
    simpa only [forsPkFromSig_eq_tl, forsPkGen_eq_tl, recoveredRoots, honestRoots, index] using accepted

/-- Each correctly recovered tree gives a preimage of the honest selected
leaf, unless the authentication path produces an oriented tree collision. -/
theorem tree_preimage_or_collision (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (message : List Byte)
    (sig : ForsSigCore p prims.core) (i : Fin p.k)
    (sameRoot : (recoveredRoots prims pk adrs message sig)[i.val] =
      (honestRoots prims sk pk adrs)[i.val]) :
    prims.F pk (forsNodeAdrs adrs 0 (index message i)) (sig[i.val]).sk =
        forsLeaf prims sk pk adrs (index message i) ∨
      TreeCollision prims sk pk adrs (index message i) := by
  classical
  by_cases he : prims.F pk (forsNodeAdrs adrs 0 (index message i)) (sig[i.val]).sk =
      forsLeaf prims sk pk adrs (index message i)
  · exact Or.inl he
  · right
    have hi : index message i / 2 ^ p.a = i.val := by
      unfold index
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ p.a),
        Nat.div_eq_of_lt (forsIdx_lt p message i.val), Nat.zero_add]
    have hr : climb (forsNodeHash prims pk adrs) (index message i)
        (prims.F pk (forsNodeAdrs adrs 0 (index message i)) (sig[i.val]).sk)
        (sig[i.val]).auth.toList =
      merkleRoot (forsLeaf prims sk pk adrs) (forsNodeHash prims pk adrs)
        p.a (index message i / 2 ^ p.a) := by
      simpa only [recoveredRoots, honestRoots, Vector.getElem_ofFn, forsRoot_eq_merkleRoot, hi] using sameRoot
    obtain ⟨h, pair, hp, hb, hd, hh⟩ := climb_binding (forsLeaf prims sk pk adrs)
      (forsNodeHash prims pk adrs) p.a (index message i) _ (sig[i.val]).auth.toList
      (by simp) hr (Ne.symm he)
    exact ⟨h, hp, hb, pair, hd, hh⟩

/-- Successful FORS recovery either collides in the final compression, or
for every selected tree supplies a preimage of the honest selected leaf
or a collision against a precommitted internal node. -/
theorem accepted_witness (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (message : List Byte)
    (sig : ForsSigCore p prims.core)
    (accepted : forsPkFromSig prims sig message pk adrs = forsPkGen prims sk pk adrs) :
    CompressionCollision prims sk pk adrs ∨
      ∀ i : Fin p.k,
        prims.F pk (forsNodeAdrs adrs 0 (index message i)) (sig[i.val]).sk =
          forsLeaf prims sk pk adrs (index message i) ∨
        TreeCollision prims sk pk adrs (index message i) := by
  rcases roots_equal_or_collision prims sk pk adrs message sig accepted with same | collision
  · right
    intro i
    exact tree_preimage_or_collision prims sk pk adrs message sig i
      (congrArg (fun roots : Vector prims.Y p.k => roots[i.val]) same)
  · exact Or.inl collision

/-- Root-compression collisions use distinct raw requests with equal node
outputs under the candidate's actual framing. -/
theorem raw_compression_collision (hash : ShrincsGolf.Hash) (sk pk : ShrincsSha2.Node)
    (adrs : Adrs)
    (collision : CompressionCollision (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs) :
    ∃ roots : Vector ShrincsSha2.Node ShrincsSha2.params.k,
      roots ≠ honestRoots (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs ∧
      let address := (ShrincsWotsSecurity.rawPrimitives hash).adrsToKey (forsPkAdrs adrs)
      let q := ShrincsRawOracle.request (.publicHash (.thash pk address roots.toList))
      let q' := ShrincsRawOracle.request (.publicHash (.thash pk address
        (honestRoots (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs).toList))
      q ≠ q' ∧ (hash q).extractLsb' 0 128 = (hash q').extractLsb' 0 128 := by
  obtain ⟨roots, hd, he⟩ := collision
  refine ⟨roots, hd, ?_⟩
  exact ShrincsWotsSecurity.raw_public_collision hash pk _ roots.toList _
    (fun h => hd (Vector.toList_inj.mp h)) he

/-- Instantiation for Candidate 1's concrete parameters, node encoding,
and raw-oracle interpretation. -/
theorem candidate_accepted_witness (hash : ShrincsGolf.Hash) (sk pk : ShrincsSha2.Node)
    (adrs : Adrs) (message : List Byte)
    (sig : ForsSigCore ShrincsSha2.params (ShrincsWotsSecurity.rawPrimitives hash).core)
    (accepted : forsPkFromSig (ShrincsWotsSecurity.rawPrimitives hash) sig message pk adrs =
      forsPkGen (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs) :
    CompressionCollision (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs ∨
      ∀ i : Fin ShrincsSha2.params.k,
        (ShrincsWotsSecurity.rawPrimitives hash).F pk (forsNodeAdrs adrs 0 (index message i))
          (sig[i.val]).sk =
          forsLeaf (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs (index message i) ∨
        TreeCollision (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs (index message i) :=
  accepted_witness (ShrincsWotsSecurity.rawPrimitives hash) sk pk adrs message sig accepted

end ShrincsGolfCandidate.ShrincsForsSecurity

#print axioms ShrincsGolfCandidate.ShrincsForsSecurity.accepted_witness

#print axioms ShrincsGolfCandidate.ShrincsForsSecurity.raw_compression_collision
#print axioms ShrincsGolfCandidate.ShrincsForsSecurity.candidate_accepted_witness
