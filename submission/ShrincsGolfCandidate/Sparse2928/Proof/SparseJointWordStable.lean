import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestForest

namespace ShrincsGolfCandidate.Sparse2928.JointWord
open ShrincsGolf V3.Requests JointSecurity UpperSecurity PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

/-- At an arbitrary registered address, the complete planted forest or hypertree
    fixes the canonical child root even if every unplanted oracle cell changes. -/
theorem physical_roots (sk : SecretKey) (lw : LowerWords) (uw : UpperWords)
    (a b : Hash) (l : Fin 4) (p : Fin (_root_.Sparse2928.layerPositions l)) :
    roots (_root_.Sparse2928.residual (hybrid (Frames.seed sk) lw uw a)) sk l p =
    roots (_root_.Sparse2928.residual (hybrid (Frames.seed sk) lw uw b)) sk l p := by
  obtain ⟨n, hn⟩ := l
  cases n with
  | zero =>
    let t := blank ⟨p.val,p.isLt⟩
    have tree (base : Hash) :
        let h := hybrid (Frames.seed sk) lw uw base
        (run (liftHash (_root_.Sparse2928.residual h)) (forestSign sk t)).1 =
          Frames.asWide (loNode (lw (.outer (BitVec.ofNat 64 t.1.val) 0 5))) := by
      intro h
      rw [←stable_forest h _ (same_residual h) sk t t rfl]
      change (run (hybrid (Frames.seed sk) lw uw base) (forestSign sk t)).1 = _
      rw [hybrid_lower]
      exact congrArg Prod.fst (LowerSecurity.Honest.forest_eq lw _ sk t)
    exact congrArg flatten ((tree a).trans (tree b).symm)
  | succ n =>
    let prev : Fin 4 := ⟨n,by omega⟩
    let addr := BitVec.ofNat 64 p.val
    let zeroD := fun (_ : Fin (htL prev)) => 0
    have tree (base : Hash) :
        let h := hybrid (Frames.seed sk) lw uw base
        (run (liftHash (_root_.Sparse2928.residual h)) (htTree sk prev 0 addr zeroD)).1 =
          atNode uw prev addr 0 (htH prev) := by
      intro h
      rw [←stable_ht h _ (same_residual h) sk prev addr 0 0 zeroD zeroD (by positivity) (by positivity)]
      exact tree_planted uw _ sk prev addr 0 zeroD (by positivity)
    exact congrArg flatten ((tree a).trans (tree b).symm)

def AgreeWords (a b : Hash) : Prop :=
  ∀ q, _root_.Sparse2928.tag q = 4 → @Eq (BitVec 256) (a q) (b q)

private theorem found_word_tag (h : Hash) (sk : SecretKey) (l : Fin 4)
    (t : Word) (i : Nat) (q : Query) (found : signedQuery h sk l t i = some q) :
    _root_.Sparse2928.tag q = 4 := by
  unfold signedQuery at found
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (_root_.Sparse2928.word_domain ..).1

theorem signed_query_congr (a b : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat)
    (root : signedRoot a sk l t i = signedRoot b sk l t i) (same : AgreeWords a b) :
    signedQuery a sk l t i = signedQuery b sk l t i := by
  have wire : canonicalWire a sk l t i = canonicalWire b sk l t i := by
    unfold canonicalWire;rw [root]
  have data (c : Nat) : @Eq (BitVec 256) (a (canonicalWire b sk l t i c)) (b (canonicalWire b sk l t i c)) :=
    same _ (_root_.Sparse2928.word_domain ..).1
  have tests : (fun j => (readDigits l (a (canonicalWire a sk l t i j))).isSome) =
      (fun j => (readDigits l (b (canonicalWire b sk l t i j))).isSome) := by
    funext j
    exact congrArg (fun v : BitVec 256 => (readDigits l v).isSome)
      ((congrArg (fun z : Query => a z) (congrFun wire j)).trans (data j))
  let first (p : Nat → Bool) := V3.Spec.findCtrAux p (_root_.Sparse2928.trialCount (some l)) 0
  exact congrArg₂ (fun (w : Nat → Query) (p : Nat → Bool) => (first p).map w) wire tests

theorem threat_congr (a b : Hash) (sk : SecretKey)
    (rootsEq : ∀ l t i,signedRoot a sk l t i = signedRoot b sk l t i)
    (same : AgreeWords a b) (q : Query) :
    WordThreat a sk q ↔ WordThreat b sk q := by
  have search (l t i) := signed_query_congr a b sk l t i (rootsEq l t i) same
  constructor
  · rintro ⟨l,t,i,c,x,hi,hc,rfl,real,found,ne,hit⟩
    refine ⟨l,t,i,c,x,hi,hc,rfl,real,(search l t i).symm.trans found,ne,?_⟩
    exact (congrArg loNode (same _ (_root_.Sparse2928.word_domain ..).1)).symm.trans
      (hit.trans (congrArg loNode (same real (found_word_tag a sk l t i real found))))
  · rintro ⟨l,t,i,c,x,hi,hc,rfl,real,found,ne,hit⟩
    refine ⟨l,t,i,c,x,hi,hc,rfl,real,(search l t i).trans found,ne,?_⟩
    exact (congrArg loNode (same _ (_root_.Sparse2928.word_domain ..).1)).trans
      (hit.trans (congrArg loNode (same real (found_word_tag b sk l t i real found))).symm)

private theorem word_outside (sk : SecretKey) (q : Query) (tag : _root_.Sparse2928.tag q = 4) :
    ¬ V3.SparseSignedCache.DigestRegion sk q := by
  rintro (eq|⟨m,rfl⟩)
  · omega
  · have e := V3.SparseSignedCache.private_tag sk m; omega

/-- Signed counter addresses use precisely the four ordinary-oracle layers and
    first-accepted counters in the invoice, even after a new signing response. -/
theorem installed_query (sk : SecretKey) (lw : LowerWords) (uw : UpperWords)
    (normal digest : Hash) (st : V3.SparseAdvance.State) (l : Fin 4) (t : Word) (i : Nat) :
    signedQuery (hybrid (Frames.seed sk) lw uw
        (V3.SparseSignedCache.signedHash (splitHash sk normal digest) sk st)) sk l t i =
    signedQuery (splitHash sk (hybrid (Frames.seed sk) lw uw normal) digest) sk l t i := by
  rw [←hybrid_split]
  apply signed_query_congr
  · exact physical_roots sk lw uw _ _ l (rowIndex l t i)
  · intro p tag
    apply hybrid_local
    exact V3.SparseSignedCache.signedHash_outside _ _ _ _ (word_outside sk p tag)

/-- The verifier's word collision predicate may be evaluated against the fixed
    ordinary oracle used by the first-visit price, at every signing state. -/
theorem installed_word (sk : SecretKey) (lw : LowerWords) (uw : UpperWords)
    (normal digest : Hash) (st : V3.SparseAdvance.State) (q : Query) :
    WordThreat (hybrid (Frames.seed sk) lw uw
        (V3.SparseSignedCache.signedHash (splitHash sk normal digest) sk st)) sk q ↔
    WordThreat (splitHash sk (hybrid (Frames.seed sk) lw uw normal) digest) sk q := by
  rw [←hybrid_split]
  apply threat_congr
  · intro l t i
    exact physical_roots sk lw uw _ _ l (rowIndex l t i)
  · intro p tag
    apply hybrid_local
    exact V3.SparseSignedCache.signedHash_outside _ _ _ _ (word_outside sk p tag)

open OracleComp OracleSpec OracleComp.EvalDist WordSecurity
open scoped ENNReal

/-- The installed cache may depend on the entire run and on the individual
    call under consideration. Each tag-four query still pays the ordinary fee. -/
theorem installed_word_budget {α : Type} (E : Finset Query) (p : OracleComp World α)
    (sk : SecretKey) (lw : LowerWords) (uw : UpperWords) (digest : Hash)
    (n : Nat) (scope : V3.SecTransfer.footprint p ⊆ E)
    (cache : (Hash × α × List Query) → Query → V3.SparseAdvance.State) :
    Pr[fun z => ∃ q ∈ z.2.2.take n, WordThreat
        (hybrid (Frames.seed sk) lw uw
          (V3.SparseSignedCache.signedHash (splitHash sk z.1 digest) sk (cache z q))) sk q |
        eagerTrace E p] ≤ expectedValue (eagerTrace E p)
          (fun z => (tag4count (z.2.2.take n) : ENNReal) * V3.BlindCore.risk) := by
  refine (probEvent_mono (fun z _ hit => ?_)).trans
    (ordinary_word_budget E p sk lw uw digest n scope)
  obtain ⟨q,mem,flag⟩ := hit
  exact ⟨q,mem,(installed_word sk lw uw z.1 digest (cache z q) q).mp flag⟩

end ShrincsGolfCandidate.Sparse2928.JointWord
#print axioms ShrincsGolfCandidate.Sparse2928.JointWord.installed_word

#print axioms ShrincsGolfCandidate.Sparse2928.JointWord.installed_word_budget
