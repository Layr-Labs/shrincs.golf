-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedFts
import ShrincsGolfCandidate.S2795.WotsProof


namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme


abbrev Ctrs : Type := WotsLeaf → Nat

def signedCall (v : CircuitVals) (sc : Ctrs) (w : WotsLeaf) : Query := wotsQuery w (sc w) (msgPair v w).1 (msgPair v w).2

structure IsWotsStrike (h : Hash) (v : CircuitVals) (sw : Words) (sc : Ctrs) (Q : Query → Prop) (w : WotsLeaf) (ctr : Nat) (m : Node × Node) : Prop where
  call : Q (wotsQuery w ctr m.1 m.2)
  other : wotsQuery w ctr m.1 m.2 ≠ signedCall v sc w
  hit : ∃ ds, sw w = some ds ∧ decodeHWotsTarget w.l.val (auth0CarryOf v w) (h (wotsQuery w ctr m.1 m.2)) = some ds

def Strike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (sc : Ctrs) (Q : Query → Prop) : Prop :=
  (∃ s xs, IsStrike h v sd sw Q s xs) ∨ ∃ w ctr m, IsWotsStrike h v sw sc Q w ctr m

theorem within_repStepsM {h : Hash} {Q : Query → Prop} {rep : Nat → BitVec 256 → Query} {x : BitVec 256} : ∀ {n j : Nat},
    Within h Q (repStepsM rep n j (repVal h rep j x)) → ∀ i < n, Q (rep (j + i) (repVal h rep (j + i) x))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, j, hw, i, hi => by
    rw [repStepsM, within_bind, within_hQuery] at hw
    rcases i with _ | i
    · exact hw.1
    · have := within_repStepsM (x := x) (j := j + 1) hw.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem within_repHashM {h : Hash} {Q : Query → Prop} {e : Nat} {q : Query} {rep : Nat → BitVec 256 → Query} (hw : Within h Q (repHashM e q rep)) :
    Q q ∧ ∀ i < e, Q (rep i (repVal h rep i (h q))) := by
  rw [repHashM, within_bind, within_hQuery] at hw
  refine ⟨hw.1, fun i hi => ?_⟩
  have := within_repStepsM (x := h q) (j := 0) hw.2 i hi
  rwa [Nat.zero_add] at this

theorem within_seqM {h : Hash} {Q : Query → Prop} {α : Type} {f : Nat → OracleComp HashSpec α} : ∀ {n i : Nat},
    Within h Q (seqM f n i) → ∀ j < n, Within h Q (f (i + j))
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, i, hw, j, hj => by
    rw [seqM, within_bind, within_bind] at hw
    rcases j with _ | j
    · exact hw.1
    · have := within_seqM hw.2.1 j (by omega)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}

theorem site_back (hn : ¬ Strike h v sd sw sc Q) (s : Site) {xs : List Node} (hl : xs.length = (parents s).length)
    (hw : Within h Q (repHashM (siteExtra s) (siteQuery s xs) (siteRepQuery s)))
    (hit : matchesSite v s (evalWithAnswerFn h (repHashM (siteExtra s) (siteQuery s xs) (siteRepQuery s)))) :
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u := by
  by_contra hb
  rw [evalWithAnswerFn_repHashM] at hit
  obtain ⟨h1, h2⟩ := within_repHashM hw
  exact hn (.inl ⟨s, xs, hl, h1, h2, hit, hb⟩)

theorem site_back_one (hn : ¬ Strike h v sd sw sc Q) (s : Site) (h0 : siteExtra s = 0) (ht : s ≠ topRootSite) {xs : List Node}
    (hl : xs.length = (parents s).length) (hq : Q (siteQuery s xs)) (hit : siteRed s (h (siteQuery s xs)) = labelNode v (.inr s)) :
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u := by
  by_contra hb
  exact hn (.inl ⟨s, xs, hl, hq, fun i hi => by omega, by rw [h0]; exact matchesSite_of_red ht hit, hb⟩)


theorem chain_back_ht (hn : ¬ Strike h v sd sw sc Q) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) :
    ∀ n st x m (hm : m ≤ htW l.val - 1) (_ : m = st + n), Within h Q (htChainM l.val tree.val lf.val ci.val st n x) →
      Ok v sd sw (evalWithAnswerFn h (htChainM l.val tree.val lf.val ci.val st n x)) (chainLabel l tree lf ci m hm) →
      ∀ hs : st ≤ htW l.val - 1, Ok v sd sw x (chainLabel l tree lf ci st hs)
  | 0, st, x, m, hm, e, _, ho, hs => by obtain rfl : m = st := e; exact ho
  | n + 1, st, x, m, hm, e, hw, ho, hs => by
    have hst : st < htW l.val - 1 := by omega
    rw [htChainM, within_bind, within_hQuery] at hw
    rw [htChainM, evalWithAnswerFn_bind] at ho
    have a := chain_back_ht hn l tree lf ci n (st + 1) _ m hm (by omega) hw.2 ho hst
    obtain ⟨e1, e2⟩ := site_back_one hn (.htF l tree lf ci ⟨st, hst⟩) rfl (fun h => by cases h) (xs := [x]) rfl hw.1 a.1
    exact ⟨(List.cons.inj e1).1, e2 _ (List.mem_singleton_self _)⟩

def leafEndsM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (htL l) 0

theorem leaf_back (hn : ¬ Strike h v sd sw sc Q) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) {ds : List Nat}
    (hds : ∀ c, ds.getD c 0 ≤ htW l.val - 1) {x : Nat → Node} (hw : Within h Q (leafEndsM l.val tree.val lf.val ds x))
    (hq : Q (wireWotsLeaf l.val tree.val lf.val (evalWithAnswerFn h (leafEndsM l.val tree.val lf.val ds x))))
    (hit : merkleNodeOf 0 (h (wireWotsLeaf l.val tree.val lf.val (evalWithAnswerFn h (leafEndsM l.val tree.val lf.val ds x)))) =
      labelNode v (.inr (.htLeaf l tree lf))) (c : Fin (htL l.val)) :
    Ok v sd sw (x c.val) (chainLabel l tree lf c (htW l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _)) := by
  have ee : evalWithAnswerFn h (leafEndsM l.val tree.val lf.val ds x) = (List.finRange (htL l.val)).map fun c =>
      evalWithAnswerFn h (htChainM l.val tree.val lf.val c.val (htW l.val - 1 - ds.getD c.val 0) (ds.getD c.val 0) (x c.val)) := by
    rw [leafEndsM, eval_seqM_range]; exact (map_finRange _ _).symm
  obtain ⟨e1, e2⟩ := site_back_one hn (.htLeaf l tree lf) rfl (fun h => by cases h) (by rw [ee]; simp [parents]) hq hit
  rw [ee] at e1
  have e1 : (List.finRange (htL l.val)).map _ = ((List.finRange (htL l.val)).map _).map _ := e1
  rw [List.map_map, List.map_inj_left] at e1
  have hwc := within_seqM hw c.val c.isLt
  rw [Nat.zero_add] at hwc
  exact chain_back_ht hn l tree lf c _ _ _ _ le_rfl (Nat.sub_add_cancel (hds c.val)).symm hwc
    ⟨e1 c (List.mem_finRange c), e2 _ (List.mem_map_of_mem (List.mem_finRange c))⟩ _

theorem word_back {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} (hv : ∀ w ds, sw w = some ds → WotsOK w.l.val ds) {ds : List Nat}
    (hds : WotsOK l.val ds)
    (hd : ∀ c : Fin (htL l.val), Disclosed sd sw (chainLabel l tree lf c (htW l.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _))) :
    sw ⟨l, tree, lf⟩ = some ds := by
  obtain ⟨d0, e, _⟩ := (disclosed_chain ..).1 (hd ⟨0, htL_pos l.val⟩)
  have h0 : WotsOK l.val d0 := hv _ _ e
  rw [e, wots_antichain hds h0 ?_]
  refine List.forall₂_iff_get.2 ⟨hds.1.trans h0.1.symm, fun i h1 h2 => ?_⟩
  have hi : i < htL l.val := hds.1 ▸ h1
  obtain ⟨d1, e', h3⟩ := (disclosed_chain ..).1 (hd ⟨i, hi⟩)
  obtain rfl : d0 = d1 := Option.some.inj (e.symm.trans e')
  have b1 := hds.2.1 _ (List.get_mem ds ⟨i, h1⟩)
  have b2 := h0.2.1 _ (List.get_mem d0 ⟨i, h2⟩)
  have g1 : ds.getD i 0 = ds.get ⟨i, h1⟩ := by simp [List.getD_eq_getElem?_getD, h1]
  have g2 : d0.getD i 0 = d0.get ⟨i, h2⟩ := by simp [List.getD_eq_getElem?_getD, h2]
  dsimp only at h3
  rw [g1, g2] at h3
  omega


def HtEq (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (x : Node) : Prop := ∃ hk hi, x = labelNode v (.inr (htNode l tree k i hk hi))

def RawOk (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (a : BitVec 256) : Prop :=
  ∃ (hk : k < htHeight l.val) (hi : i < htCalls l.val k), matchesSite v (.htH l tree ⟨k, hk⟩ ⟨i, hi⟩) a

theorem node_back_ht (hn : ¬ Strike h v sd sw sc Q) (l : Fin 4) (tree : TreeN l.val) {k idx : Nat} {a b : Node}
    (hw : Within h Q (htNodeHashM l.val tree.val (idx / 2) k (order idx a b).1 (order idx a b).2))
    (ho : RawOk v l tree k (idx / 2) (evalWithAnswerFn h (htNodeHashM l.val tree.val (idx / 2) k (order idx a b).1 (order idx a b).2))) :
    HtEq v l tree k idx a ∧ HtEq v l tree k (idx ^^^ 1) b := by
  obtain ⟨hk, hi, ho⟩ := ho
  obtain ⟨e, _⟩ := site_back hn (.htH l tree ⟨k, hk⟩ ⟨idx / 2, hi⟩) (xs := [(order idx a b).1, (order idx a b).2]) rfl hw ho
  exact order_back (f := HtEq v l tree k) ⟨_, _, (List.cons.inj e).1⟩ ⟨_, _, (List.cons.inj (List.cons.inj e).2).1⟩

theorem rawOk_of_eq {l : Fin 4} {tree : TreeN l.val} {k i : Nat} {a : BitVec 256} (hi : i < htCalls l.val k) (ht : k + 1 < htHeight l.val)
    (e : HtEq v l tree (k + 1) i (merkleNodeOf (htNodeExtra l.val k) a)) : RawOk v l tree k i a := by
  obtain ⟨hk, hw, e⟩ := e
  refine ⟨by omega, hi, matchesSite_of_red (fun h => ?_) ?_⟩
  · have h1 : l = 3 := congrArg (fun s : Site => match s with | .htH l _ _ _ => l | _ => 0) h
    have h2 : k = 8 := congrArg (fun s : Site => match s with | .htH _ _ k _ => k.val | _ => 0) h
    subst h1 h2
    exact absurd ht (by decide)
  · rw [show htNode l tree (k + 1) i hk hw = _ from dif_pos hi] at e; exact e

theorem climb_back_ht (hn : ¬ Strike h v sd sw sc Q) (l : Fin 4) (tree : TreeN l.val) : ∀ n k idx cur raw path, idx < htWidth l.val k →
    Within h Q (htVerifyClimbM l.val tree.val (n + 1) k idx cur raw path) →
    RawOk v l tree (k + n) (idx / 2 ^ (n + 1)) (evalWithAnswerFn h (htVerifyClimbM l.val tree.val (n + 1) k idx cur raw path)).2 →
    HtEq v l tree k idx cur ∧ ∀ j ≤ n, HtEq v l tree (k + j) (idx / 2 ^ j ^^^ 1) (path.getD j 0) := by
  intro n
  induction n with
  | zero =>
    intro k idx cur raw path _ hw ho
    rw [htVerifyClimbM, within_bind] at hw
    rw [htVerifyClimbM, evalWithAnswerFn_bind] at ho
    rw [Nat.zero_add, pow_one] at ho
    obtain ⟨a, b⟩ := node_back_ht hn l tree hw.1 ho
    refine ⟨a, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [pow_zero, Nat.div_one]; exact b
  | succ n ih =>
    intro k idx cur raw path hi hw ho
    rw [htVerifyClimbM, within_bind] at hw
    rw [htVerifyClimbM, evalWithAnswerFn_bind] at ho
    have hk : k + (n + 1) < htHeight l.val := ho.1
    rw [htWidth_eq (by omega)] at hi
    have hc : idx / 2 < htCalls l.val k := by omega
    obtain ⟨e, hr⟩ := ih (k + 1) (idx / 2) _ _ _ (htCalls_le_width hc) hw.2 (by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + n = k + (n + 1) by omega]; exact ho)
    obtain ⟨a, b⟩ := node_back_ht hn l tree hw.1 (rawOk_of_eq hc (by omega) e)
    refine ⟨a, fun j hj => ?_⟩
    rcases j with _ | j
    · rw [pow_zero, Nat.div_one]; exact b
    · have := hr j (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + j = k + (j + 1) by omega] at this
      rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1 j, ← List.getD_eq_getElem?_getD] at this

theorem climb_fst (l tree : Nat) : ∀ n k idx cur raw path, (evalWithAnswerFn h (htVerifyClimbM l tree (n + 1) k idx cur raw path)).1 =
    merkleNodeOf (htNodeExtra l (k + n)) (evalWithAnswerFn h (htVerifyClimbM l tree (n + 1) k idx cur raw path)).2
  | 0, _, _, _, _, _ => by rw [htVerifyClimbM, evalWithAnswerFn_bind]; rfl
  | n + 1, k, idx, cur, raw, path => by
    rw [htVerifyClimbM, evalWithAnswerFn_bind, show k + (n + 1) = k + 1 + n by omega]
    exact climb_fst l tree n _ _ _ _ _

end

end ShrincsGolfCandidate.S2795.Red
