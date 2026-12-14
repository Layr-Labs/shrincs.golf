import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.UnsentCap
import ShrincsGolfCandidate.Match.SparseCorrect

/-! Cached signing against one family of selected pairs. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)

theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  obtain ⟨h0, h1, h2, h3⟩ := HTPos.lt p
  have e1 : htLeaf 1 p.nat = p.lf1.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 9 % 2 ^ 10 = _; omega
  have e3 : htLeaf 3 p.nat = p.lf3.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 28 % 2 ^ 9 = _; omega
  unfold posULog; rw [e1, e3]; rfl
theorem posU_nat (p : HTPos) : posU (posFin p).val = p.U := by unfold posU; rw [show (posFin p).val = p.nat from rfl, posULog_nat]; rfl

theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h]; exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · rw [if_neg (by omega)]; exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)

/-- The sibling leaf, by its number and by its index in the tree. -/
theorem sibLeaf {l lf : Nat} (hl : l < 4) (h : lf < htN l) : lf ^^^ 1 < htN l ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 := by
  have e : htDeep l % 4 = 0 ∧ htN l % 2 = 0 ∧ htDeep l ≤ htN l := by interval_cases l <;> decide
  unfold leafAtIdx shallow leafIdx
  rw [xor_one lf]
  split_ifs <;> first | omega | (exfalso; assumption) | (rw [xor_one]; split_ifs <;> omega)

/-! ### Subtrees -/

theorem sub_zero (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  exact (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (PkE.below_zero p)))
theorem sub_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).sub = .ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree := by
  exact (dif_neg (Nat.succ_ne_zero l)).trans (congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (PkE.below_succ p hl)))
theorem top_tree (p : HTPos) : STree.ht 3 (wotsLeafAt 3 p).tree = topTree := by
  have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
  exact congrArg (STree.ht 3) (Fin.ext (Nat.lt_one_iff.1 h))

abbrev Pairs := STree → Option (VT × VT)

def here (p : HTPos) (l : Fin 4) := STree.ht l (wotsLeafAt l p).tree

/-- Only selected pairs are used to choose the next carry. The word and
the active chains are needed separately on the success branch. -/
structure Valid (P : Pairs) (c : PrefixCache) : Prop where
  win : ∀ (p : HTPos) (l : Nat) (hl : l < 3) (w : Selected),
    c.wins.lookup (l, htTree l p.nat) = some w → P (here p ⟨l, by omega⟩) = some w.pair
  low : ∀ p : HTPos, htTree 0 p.nat ∈ c.bad1 → P (here p 0) = none
  last : ∀ p : HTPos, p.nat ∈ c.bad0 → P (.fts (posFin p)) = none

variable {P : Pairs} {c : PrefixCache}

theorem init (P : Pairs) : Valid P {} := by
  constructor <;> simp

theorem here_eq {p r : HTPos} {l : Fin 4}
    (h : htTree l.val p.nat = htTree l.val r.nat) : here p l = here r l :=
  congrArg (STree.ht l) (Fin.ext h)

theorem Valid.add (hc : Valid P c) {p : HTPos} {l : Nat} (hl : l < 3) (w : Selected)
    (hw : P (here p ⟨l, by omega⟩) = some w.pair) :
    Valid P { c with wins := ((l,htTree l p.nat), w) :: c.wins } := by
  refine ⟨?_, hc.low, hc.last⟩
  intro r j hj v hv
  dsimp only at hv
  rw [List.lookup_cons] at hv
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false => rw [he] at hv; exact hc.win r j hj v hv
  | true =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    exact (congrArg P (here_eq (p := r) (r := p) (l := ⟨j, by omega⟩) et)).trans hw

theorem Valid.mark1 (hc : Valid P c) {p : HTPos} (e : P (here p 0) = none) :
    Valid P (c.mark p 1) := by
  refine ⟨hc.win, ?_, hc.last⟩
  intro r hr
  rcases List.mem_cons.1 hr with h | h
  · exact (congrArg P (here_eq (p := r) (r := p) (l := 0) h)).trans e
  · exact hc.low r h

theorem Valid.mark0 (hc : Valid P c) {p : HTPos} (e : P (.fts (posFin p)) = none) :
    Valid P (c.mark p 0) := by
  refine ⟨hc.win, hc.low, ?_⟩
  intro r hr
  rcases List.mem_cons.1 hr with h | h
  · rw [show posFin r = posFin p from Fin.ext h]; exact e
  · exact hc.last r h

def layer (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) :=
  let tree := htTree l p.nat
  let ends := (evalWithAnswerFn h (htLeavesM seed l tree (some (p.leafAt l)))).1
  let cr := (auth0Strip (l + 1) up).2
  let ctx := upCtx (htCtx l tree ends) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))
  evalWithAnswerFn h (fullU ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))

/-- The only two single-search facts needed to handle every cache state. -/
structure Searches (P : Pairs) (h : Hash) (seed : BitVec 128) : Prop where
  ht : ∀ (p : HTPos) (l : Nat) (hl : l < 3) (q : VT × VT),
    P (here p ⟨l+1, by omega⟩) = some q →
    layer h seed p l (sibling p (l+1) q) = P (here p ⟨l, by omega⟩)
  fts : ∀ (gd : GoodDigest) (q : VT × VT), P (here gd.pos 0) = some q →
    evalWithAnswerFn h (ftsOfferM seed gd (sibling gd.pos 0 q)) = none →
    P (.fts (posFin gd.pos)) = none

variable {h : Hash} {seed : BitVec 128}

def Result (P : Pairs) (p : HTPos) (l : Fin 4) (c : PrefixCache) :
    Option (Selected × Active × PrefixCache) → Prop
  | none => P (here p l) = none
  | some (w,_,c') => P (here p l) = some w.pair ∧ Valid P c' ∧ c'.bad3 = c.bad3 ∧ c'.bad2 = c.bad2

theorem Searches.step (S : Searches P h seed) (hc : Valid P c) (p : HTPos)
    {l : Nat} (hl : l < 3) {q : VT × VT} (hp : P (here p ⟨l+1, by omega⟩) = some q) :
    Result P p ⟨l, by omega⟩ c
      (evalWithAnswerFn h (signTreeM seed p l (sibling p (l+1) q) c)) := by
  have key := S.ht p l hl q hp
  rw [signTreeM]
  dsimp only
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact ⟨hc.win p l hl v hit, hc, rfl, rfl⟩
  | none =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    unfold layer at key
    dsimp only at key
    rw [key]
    cases he : P (here p ⟨l, by omega⟩) with
    | none => rw [evalWithAnswerFn_pure]; exact he
    | some a =>
      dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact ⟨he, hc.add hl _ he, rfl, rfl⟩


variable {α : Type} [Fintype α] [DecidableEq α] {L : CapU.Places α} {g : α → BitVec 256}

attribute [local irreducible] signTreeM ftsOfferM signTopM openLayer in
set_option maxHeartbeats 600000 in
theorem Searches.tracks (S : Searches P h seed) (t : Top) (ht : P topTree = some t.pair)
    (miss : ∀ w : WotsLeaf, P w.sub = none → L.Fail g w) :
    L.Tracks g h seed t (Valid P) := by
  intro r gd c c' hc _ e
  have lost (l : Nat) (hl : l < 3) (he : P (here gd.pos ⟨l, by omega⟩) = none) :
      L.Fail g (wotsLeafAt ⟨l+1, by omega⟩ gd.pos) := by
    apply miss; rw [sub_succ gd.pos hl]; exact he
  have last (he : P (.fts (posFin gd.pos)) = none) : L.Fail g (wotsLeafAt 0 gd.pos) := by
    apply miss; rw [sub_zero]; exact he
  unfold signAttemptM at e
  dsimp only at e
  split at e
  · rename_i hf
    rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    rcases Bool.or_eq_true_iff.1 hf with hf | hf
    · exact ⟨hc, 1, lost 0 (by decide) (hc.low _ (List.contains_iff_mem.1 hf)), rfl, rfl⟩
    · exact ⟨hc, 0, last (hc.last _ (List.contains_iff_mem.1 hf)), rfl, rfl⟩
  have h3 : P (here gd.pos 3) = some t.pair := (congrArg P (top_tree gd.pos)).trans ht
  have h2 := S.step hc gd.pos (l := 2) (by decide) (q := t.pair) h3
  rw [evalWithAnswerFn_bind] at e
  rcases e2 : evalWithAnswerFn h (signTreeM seed gd.pos 2 (sibling gd.pos 3 t.pair) c) with _ | ⟨w2,a2,c2⟩ <;>
    rw [e2] at h2 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨⟨hc.win, hc.low, hc.last⟩, 3, lost 2 (by decide) h2, rfl, rfl⟩
  obtain ⟨hp2,hc2,u2,d2⟩ := h2
  have h1 := S.step hc2 gd.pos (l := 1) (by decide) (q := w2.pair) hp2
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases e1 : evalWithAnswerFn h (signTreeM seed gd.pos 1 (sibling gd.pos 2 w2.pair) c2) with _ | ⟨w1,a1,c1⟩ <;>
    rw [e1] at h1 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨⟨hc2.win, hc2.low, hc2.last⟩, 2, lost 1 (by decide) h1, u2, congrArg (List.cons _) d2⟩
  obtain ⟨hp1,hc1,u1,d1⟩ := h1
  have h0 := S.step hc1 gd.pos (l := 0) (by decide) (q := w1.pair) hp1
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases e0 : evalWithAnswerFn h (signTreeM seed gd.pos 0 (sibling gd.pos 1 w1.pair) c1) with _ | ⟨w0,a0,c0⟩ <;>
    rw [e0] at h0 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨hc1.mark1 h0, 1, lost 0 (by decide) h0, u1.trans u2, d1.trans d2⟩
  obtain ⟨hp0,hc0,u0,d0⟩ := h0
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases ef : evalWithAnswerFn h (ftsOfferM seed gd (sibling gd.pos 0 w0.pair)) with _ | ⟨f,ds⟩ <;>
    rw [ef] at e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    have hf := S.fts gd _ hp0 ef
    exact ⟨hc0.mark0 hf, 0, last hf, u0.trans (u1.trans u2), d0.trans (d1.trans d2)⟩
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  cases e



def target (P : Pairs) (i : Nat) :=
  (authTopStrip (topSib ⟨(P topTree).getD default, []⟩ i)).2

theorem target_lt (P : Pairs) (i : Nat) : target P i < HMSG_T :=
  Nat.mod_lt _ (by decide)

def Digests (sk : SecretKey) (h : Hash) (b : CapU.Hi → BitVec 256) : Prop :=
  ∀ m i, i < M_FTS →
    h (wireHMsg (widen (rAtM (rOfAnsM (h (wirePrfMsg (skPrfOf sk) m))) i)) m) =
      b (.inr (m, Fin.ofNat _ i))

attribute [local instance] CapU.fintypeLeaf

/-- The selected top pair determines the digest target. Sparse opening
state does not affect it. This uses a single hash for every message. -/
theorem Searches.path [Fintype Site] {sk : SecretKey} (S : Searches P h (skSeedOf sk))
    {v : CircuitVals} {b : CapU.Hi → BitVec 256} (laws : CapU.ListLaws)
    (ht : (evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0)).top = P topTree)
    (good : (P topTree).isSome)
    (miss : ∀ w : WotsLeaf, P w.sub = none → CapU.failH v b w)
    (hd : Digests sk h b) :
    (CapU.placesOf v (target P) (target_lt P) laws).Path b h sk := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 good
  unfold CapU.Places.Path
  rw [Corr.eval_sparse_tree]
  refine ⟨q, ht.trans hq, ?_, ⟨Valid P, init P, S.tracks _ hq miss⟩, hd⟩
  change _ = target P
  unfold target
  rw [hq]
  rfl

end ShrincsGolfCandidate.S2769.Red.SignU
