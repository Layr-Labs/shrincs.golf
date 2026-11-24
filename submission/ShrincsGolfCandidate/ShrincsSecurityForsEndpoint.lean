import ShrincsGolfCandidate.ShrincsForsSecurity
import ShrincsGolfCandidate.ShrincsSecurityClimbQueries

/-! FORS recovery against the honest opening selected by the verifier's digest. Every collision names the verifier's request and its honest counterpart. -/
namespace ShrincsGolfCandidate.ShrincsSecurityForsEndpoint
open SLHDSA ShrincsForsSecurity ShrincsWotsSecurity ShrincsSecurityClimbQueries

variable {p : Params}

def leaf (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (md : List Byte)
    (sig : ForsSigCore p prims.core) (i : Fin p.k) : prims.Y :=
  prims.F pk (forsNodeAdrs adrs 0 (index md i)) sig[i.val].sk

def pathCalls (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (md : List Byte)
    (sig : ForsSigCore p prims.core) (i : Fin p.k) : List (Call prims.Y) :=
  calls (forsNodeHash prims pk adrs) sig[i.val].auth.toList 0 (index md i) (leaf prims pk adrs md sig i)

def Hit (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node) (a : Adrs) (xs ys : List ShrincsSha2.Node) : Prop :=
  let tag := (rawPrimitives hash).adrsToKey a
  let q := ShrincsRawOracle.request (.publicHash (.thash pk tag xs))
  let t := ShrincsRawOracle.request (.publicHash (.thash pk tag ys))
  q ≠ t ∧ (hash q).extractLsb' 0 128 = (hash t).extractLsb' 0 128

private theorem node_hit (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node) (a : Adrs)
    (q t : Call ShrincsSha2.Node) (height : q.height = t.height) (idx : q.index = t.index) (diff : q ≠ t)
    (same : eval (forsNodeHash (rawPrimitives hash) pk a) q = eval (forsNodeHash (rawPrimitives hash) pk a) t) :
    Hit hash pk (forsNodeAdrs a q.height q.index) [q.left,q.right] [t.left,t.right] := by
  cases q with | mk h i l r =>
    cases t with | mk h' i' l' r' =>
      dsimp only at height idx
      subst h' i'
      apply raw_public_collision
      · intro hlist
        simp only [List.cons.injEq, and_true] at hlist
        exact diff (by rw [hlist.1,hlist.2])
      · exact same

abbrev Sig (hash : ShrincsGolf.Hash) := ForsSigCore ShrincsSha2.params (rawPrimitives hash).core

/-- Framed collisions at a selected leaf or on its two Merkle authentication paths. -/
def SelectedHit (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node) (a : Adrs) (md : List Byte)
    (sig honest : Sig hash) (i : Fin ShrincsSha2.params.k) : Prop :=
  Hit hash pk (forsNodeAdrs a 0 (index md i)) [sig[i.val].sk] [honest[i.val].sk] ∨
  ∃ q ∈ pathCalls (rawPrimitives hash) pk a md sig i,
  ∃ t ∈ pathCalls (rawPrimitives hash) pk a md honest i,
    q.height = t.height ∧ q.index = t.index ∧
    Hit hash pk (forsNodeAdrs a q.height q.index) [q.left,q.right] [t.left,t.right]

def Selected (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node) (a : Adrs) (md : List Byte)
    (sig honest : Sig hash) (i : Fin ShrincsSha2.params.k) : Prop :=
  sig[i.val] = honest[i.val] ∨ SelectedHit hash pk a md sig honest i

private theorem selected (hash : ShrincsGolf.Hash) (pk : ShrincsSha2.Node) (a : Adrs) (md : List Byte)
    (sig honest : Sig hash) (i : Fin ShrincsSha2.params.k)
    (same : (recoveredRoots (rawPrimitives hash) pk a md sig)[i.val] =
      (recoveredRoots (rawPrimitives hash) pk a md honest)[i.val]) : Selected hash pk a md sig honest i := by
  let prims := rawPrimitives hash
  by_cases paths : (leaf prims pk a md sig i,sig[i.val].auth.toList) = (leaf prims pk a md honest i,honest[i.val].auth.toList)
  · by_cases known : sig[i.val].sk = honest[i.val].sk
    · have ha : sig[i.val].auth = honest[i.val].auth := Vector.toList_inj.mp (congrArg Prod.snd paths)
      left
      generalize hx : sig[i.val] = x at known ha ⊢
      generalize hy : honest[i.val] = y at known ha ⊢
      cases x; cases y; cases known; cases ha; rfl
    · have leaves : leaf prims pk a md sig i = leaf prims pk a md honest i := congrArg Prod.fst paths
      exact Or.inr (Or.inl (raw_public_collision hash pk _ _ _ (fun hh => known (List.cons.inj hh).1) leaves))
  have roots : PerfectMerkleTree.climb (forsNodeHash prims pk a) (index md i) (leaf prims pk a md sig i) sig[i.val].auth.toList =
      PerfectMerkleTree.climb (forsNodeHash prims pk a) (index md i) (leaf prims pk a md honest i) honest[i.val].auth.toList := by
    simpa only [recoveredRoots, Vector.getElem_ofFn, leaf, prims] using same
  obtain ⟨q,hq,t,ht,hh,hi,hn,he⟩ := opening (forsNodeHash prims pk a) (index md i) _ _ _ _
    (by simp) paths roots
  exact Or.inr (Or.inr ⟨q,hq,t,ht,hh,hi,node_hit hash pk a q t hh hi hn he⟩)

theorem classify (hash : ShrincsGolf.Hash) (sk pk : ShrincsSha2.Node) (a : Adrs) (md : List Byte)
    (sig : Sig hash) (same : forsPkFromSig (rawPrimitives hash) sig md pk a = forsPkGen (rawPrimitives hash) sk pk a) :
    let prims := rawPrimitives hash
    let honest := forsSign prims md sk pk a
    Hit hash pk (forsPkAdrs a) (recoveredRoots prims pk a md sig).toList (recoveredRoots prims pk a md honest).toList ∨
    ∀ i, Selected hash pk a md sig honest i := by
  let prims := rawPrimitives hash
  let honest := forsSign prims md sk pk a
  by_cases eq : recoveredRoots prims pk a md sig = recoveredRoots prims pk a md honest
  · exact Or.inr fun i => selected hash pk a md sig honest i (congrArg (fun x : Vector _ _ => x[i.val]) eq)
  · left
    apply raw_public_collision hash pk _ _ _ (fun h => eq (Vector.toList_inj.mp h))
    exact (forsPkFromSig_eq_tl prims sig md pk a).symm.trans
      (same.trans ((forsPkFromSig_forsSign prims md sk pk a).symm.trans (forsPkFromSig_eq_tl prims honest md pk a)))

/-- A full honest opening, or one concrete collision in the FORS verification. -/
theorem field (hash : ShrincsGolf.Hash) (sk pk : ShrincsSha2.Node) (a : Adrs) (md : List Byte)
    (sig : Sig hash) (same : forsPkFromSig (rawPrimitives hash) sig md pk a = forsPkGen (rawPrimitives hash) sk pk a) :
    let prims := rawPrimitives hash
    let honest := forsSign prims md sk pk a
    sig = honest ∨ Hit hash pk (forsPkAdrs a) (recoveredRoots prims pk a md sig).toList (recoveredRoots prims pk a md honest).toList ∨
      ∃ i, SelectedHit hash pk a md sig honest i := by
  let honest := forsSign (rawPrimitives hash) md sk pk a
  rcases classify hash sk pk a md sig same with comp | each
  · exact Or.inr (Or.inl comp)
  by_cases equal : sig = honest
  · exact Or.inl equal
  have different : ∃ i : Fin ShrincsSha2.params.k, sig[i.val] ≠ honest[i.val] := by
    by_contra! h
    exact equal (Vector.ext (fun i hi => h ⟨i,hi⟩))
  obtain ⟨i,hd⟩ := different
  exact Or.inr (Or.inr ⟨i,(each i).resolve_left hd⟩)

end ShrincsGolfCandidate.ShrincsSecurityForsEndpoint
#print axioms ShrincsGolfCandidate.ShrincsSecurityForsEndpoint.classify
