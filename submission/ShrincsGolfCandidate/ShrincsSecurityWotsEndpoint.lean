import ShrincsGolfCandidate.ShrincsSecurityForsEndpoint
/-! WOTS witnesses fixed to the two actual verification chains and the ordered endpoint vectors. -/
namespace ShrincsGolfCandidate.ShrincsSecurityWotsEndpoint
open SLHDSA ShrincsWotsSecurity ShrincsSecurityForsEndpoint
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

abbrev Node := ShrincsSha2.Node
abbrev Sig (hash : ShrincsGolf.Hash) := WotsSig ShrincsSha2.params (rawPrimitives hash).core

def value (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (m : Node) (s : Sig hash) (i : Fin 35) (j : Nat) : Node :=
  let start := chainStepsCore (rawPrimitives hash).core m i.val
  chain (rawPrimitives hash) pk (wotsChainAdrs a i.val) s[i.val] start (j-start)

def result (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (m m' : Node) (s s' : Sig hash) : Prop :=
  let prims := rawPrimitives hash
  Hit hash pk (wotsPkAdrs a) (wotsPkFromSigTops prims s m pk a).toList (wotsPkFromSigTops prims s' m' pk a).toList ∨
  (∃ i : Fin 35, ∃ j, chainStepsCore prims.core m i.val ≤ j ∧ chainStepsCore prims.core m' i.val ≤ j ∧ j < 15 ∧
    Hit hash pk ((wotsChainAdrs a i.val).setHashAddress j) [value hash pk a m s i j] [value hash pk a m' s' i j]) ∨
  (∃ i : Fin 35, let start := chainStepsCore prims.core m i.val
    let target := chainStepsCore prims.core m' i.val
    start < target ∧ prims.F pk ((wotsChainAdrs a i.val).setHashAddress (target-1))
      (value hash pk a m s i (target-1)) = s'[i.val])

private theorem chosen (hash : ShrincsGolf.Hash) (m m' : Node) (s s' : Sig hash)
    (hd : (m,s) ≠ (m',s')) : ∃ i : Fin 35,
    chainStepsCore (rawPrimitives hash).core m i.val < chainStepsCore (rawPrimitives hash).core m' i.val ∨
    chainStepsCore (rawPrimitives hash).core m i.val = chainStepsCore (rawPrimitives hash).core m' i.val ∧ s[i.val] ≠ s'[i.val] := by
  by_cases hm : m = m'
  · subst m'
    by_contra! h
    apply hd
    apply congrArg (fun v => (m,v))
    apply Vector.ext
    intro i hi
    exact (h ⟨i,hi⟩).2 rfl
  · obtain ⟨i,hi,hl⟩ := chainStepsCore_two_encodings ShrincsSha2.params_valid
      (show (rawPrimitives hash).core.ByteLaws from ⟨fun _ _ h => h⟩) hm
    exact ⟨⟨i,hi⟩,Or.inl hl⟩

private theorem top_entry {p : Params} (prims : Primitives p) (sig : WotsSig p prims.core) (m : prims.Y) (pk : prims.PkSeed) (a : Adrs) (i : Fin p.len) :
    (wotsPkFromSigTops prims sig m pk a)[i.val] = chain prims pk (wotsChainAdrs a i.val) sig[i.val]
      (chainStepsCore prims.core m i.val) (p.w-1-chainStepsCore prims.core m i.val) := by
  rw [wotsPkFromSigTops_eq_ofFn,Vector.getElem_ofFn]

attribute [local irreducible] chain chainStepsCore wotsPkFromSigTops wotsChainAdrs

private theorem chains (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (m m' : Node) (s s' : Sig hash)
    (hd : (m,s) ≠ (m',s')) (equal : wotsPkFromSigTops (rawPrimitives hash) s m pk a = wotsPkFromSigTops (rawPrimitives hash) s' m' pk a) :
    result hash pk a m m' s s' := by
  let p := rawPrimitives hash
  obtain ⟨i,hi⟩ := chosen hash m m' s s' hd
  let first := chainStepsCore p.core m i.val
  let signed := chainStepsCore p.core m' i.val
  let addr := wotsChainAdrs a i.val
  have fits : signed ≤ 15 := chainStepsCore_le p.core m' i.val
  have same : chain p pk addr s[i.val] first (15-first) = chain p pk addr s'[i.val] signed (15-signed) :=
    (top_entry p s m pk a i).symm.trans ((congrArg (fun tops : Vector Node 35 => tops[i.val]) equal).trans (top_entry p s' m' pk a i))
  rcases hi with earlier | ⟨sameStart,ne⟩
  · change first < signed at earlier
    rcases earlier_chain_witness p pk addr s[i.val] s'[i.val] first signed 15 earlier fits same with pre | merge
    · right; right; refine ⟨i,earlier,?_⟩
      have ar : signed-1-first = signed-first-1 := by omega
      change p.F pk (addr.setHashAddress (signed-1)) (chain p pk addr s[i.val] first (signed-1-first)) = s'[i.val]
      rw [ar]; exact pre
    · obtain ⟨j,hj,hn,he⟩ := merge
      have ar : first + (signed-first) = signed := by omega
      have amount : signed-first+j = signed+j-first := by omega
      have forged : chain p pk addr (chain p pk addr s[i.val] first (signed-first)) signed j =
          value hash pk a m s i (signed+j) := by
        have hc := chain_compose p pk addr s[i.val] first (signed-first) j
        rw [ar,amount] at hc
        exact hc
      have honest : chain p pk addr s'[i.val] signed j = value hash pk a m' s' i (signed+j) := by
        change _ = chain p pk addr s'[i.val] signed (signed+j-signed)
        rw [Nat.add_sub_cancel_left]
      rw [forged,honest] at hn he
      exact Or.inr (Or.inl ⟨i,signed+j,by change first ≤ signed+j; omega,by change signed ≤ signed+j; omega,by omega,
        raw_public_collision hash pk _ _ _ (fun h => hn (List.cons.inj h).1) he⟩)
  · change first = signed at sameStart
    rw [← sameStart] at same
    obtain ⟨j,hj,hn,he⟩ := chain_collision p pk addr s[i.val] s'[i.val] first (15-first) ne same
    have forged : chain p pk addr s[i.val] first j = value hash pk a m s i (first+j) := by
      change _ = chain p pk addr s[i.val] first (first+j-first); rw [Nat.add_sub_cancel_left]
    have honest : chain p pk addr s'[i.val] first j = value hash pk a m' s' i (first+j) := by
      change _ = chain p pk addr s'[i.val] signed (first+j-signed); rw [← sameStart,Nat.add_sub_cancel_left]
    rw [forged,honest] at hn he
    exact Or.inr (Or.inl ⟨i,first+j,by change first ≤ first+j; omega,by change signed ≤ first+j; omega,by omega,
      raw_public_collision hash pk _ _ _ (fun h => hn (List.cons.inj h).1) he⟩)

theorem classify (hash : ShrincsGolf.Hash) (pk : Node) (a : Adrs) (m m' : Node) (s s' : Sig hash)
    (hd : (m,s) ≠ (m',s')) (same : wotsPkFromSig (rawPrimitives hash) s m pk a = wotsPkFromSig (rawPrimitives hash) s' m' pk a) :
    result hash pk a m m' s s' := by
  by_cases eq : wotsPkFromSigTops (rawPrimitives hash) s m pk a = wotsPkFromSigTops (rawPrimitives hash) s' m' pk a
  · exact chains hash pk a m m' s s' hd eq
  · left
    apply raw_public_collision hash pk _ _ _ (fun h => eq (Vector.toList_inj.mp h))
    exact (wotsPkFromSig_eq_tl (rawPrimitives hash) s m pk a).symm.trans (same.trans (wotsPkFromSig_eq_tl (rawPrimitives hash) s' m' pk a))
end ShrincsGolfCandidate.ShrincsSecurityWotsEndpoint
#print axioms ShrincsGolfCandidate.ShrincsSecurityWotsEndpoint.classify
