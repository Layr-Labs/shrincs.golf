import ShrincsGolfCandidate.Match.RedBillDet2

/-!
# Calls of a search (`RedPkGCalls.lean`)

`Like R p p'`: on every stream, `p` and `p'` return the same, and their calls are pairwise related by `R`. Two runs of a search with other values below
the nonce nodes differ only in the calls at nonce nodes (`search_like`). With one context: every call is a `NodeCall` of its tree (`mem_srchCalls`).
-/

namespace ShrincsGolfCandidate.S2769.Red.PkG

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

section
variable {α β : Type} (f : Nat → BitVec 256)

theorem runS_pure (a : α) (i : Nat) : runS f (pure a) i = (a, []) := rfl
theorem runS_hash (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (i : Nat) :
    runS f (hQuery q >>= k) i = ((runS f (k (f i)) (i + 1)).1, q :: (runS f (k (f i)) (i + 1)).2) := rfl
theorem runS_bind (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) : ∀ i, runS f (p >>= k) i =
    ((runS f (k (runS f p i).1) (i + (runS f p i).2.length)).1, (runS f p i).2 ++ (runS f (k (runS f p i).1) (i + (runS f p i).2.length)).2) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i; rw [pure_bind, runS_pure]; rfl
  | query_bind q p ih =>
    intro i
    rw [bind_assoc]
    have e := runS_hash f q (fun x => p x >>= k) i
    have e' := runS_hash f q p i
    unfold hQuery at e e'
    rw [e, e', ih]
    simp only [List.length_cons, List.cons_append, Nat.add_assoc, Nat.add_comm 1]
end

def Like (R : Query → Query → Prop) {α : Type} (p p' : OracleComp HashSpec α) : Prop :=
  ∀ f i, (runS f p i).1 = (runS f p' i).1 ∧ List.Forall₂ R (runS f p i).2 (runS f p' i).2

section
variable {R : Query → Query → Prop} {α β : Type}

theorem Like.pure (a : α) : Like R (Pure.pure a : OracleComp HashSpec α) (Pure.pure a) := fun _ _ => ⟨rfl, .nil⟩
theorem Like.bind {p p' : OracleComp HashSpec α} {k k' : α → OracleComp HashSpec β} (h : Like R p p') (hk : ∀ a, Like R (k a) (k' a)) :
    Like R (p >>= k) (p' >>= k') := fun f i => by
  obtain ⟨h1, h2⟩ := h f i
  rw [runS_bind, runS_bind, ← h1, ← h2.length_eq]
  exact ⟨(hk _ f _).1, List.rel_append h2 (hk _ f _).2⟩
theorem Like.hash {q q' : Query} (h : R q q') : Like R (hQuery q) (hQuery q') := fun _ _ => ⟨rfl, .cons h .nil⟩
end

/-! ### The search -/

section
variable (c c' : Ctx) (T : Nat → Nat → Nat → Prop) (J : Nat → Nat → Prop)

/-- The same internal call, or the two calls at one nonce node. -/
def NodeRel (q q' : Query) : Prop :=
  (∃ k i n, T k i n ∧ q = c.ask k i n (c.lv k i).1 (c.lv k i).2 ∧ q' = c'.ask k i n (c'.lv k i).1 (c'.lv k i).2) ∨
  ∃ k i x y, J k i ∧ q = c.ask k i 0 x y ∧ q' = c'.ask k i 0 x y

/-- Nonce nodes of the shape are in `T`, all others in `J`. -/
def Cover : Tr → Nat → Nat → Prop
  | .tip r, k, i => ∀ n < r, T k i n
  | .join _ _ l r, k, i => J k i ∧ Cover l (k - 1) (2 * i) ∧ Cover r (k - 1) (2 * i + 1)

variable {c c' T J}

theorem fill_like {R : Query → Query → Prop} (b : Nat) {nl nl' nr nr' : St → OracleComp HashSpec (Option VT × St)} (hl : ∀ s, Like R (nl s) (nl' s))
    (hr : ∀ s, Like R (nr s) (nr' s)) : ∀ fuel h, Like R (fillM b nl nr fuel h) (fillM b nl' nr' fuel h)
  | 0, h => .pure _
  | fuel + 1, h => by
    unfold fillM
    split_ifs
    · exact .pure _
    · refine (hl _).bind fun ⟨x, l'⟩ => ?_
      rcases x with _ | x
      exacts [.pure _, fill_like b hl hr fuel _]
    · refine (hr _).bind fun ⟨x, l'⟩ => ?_
      rcases x with _ | x
      exacts [.pure _, fill_like b hl hr fuel _]

theorem next_like : ∀ (t : Tr) (k i : Nat), Cover T J t k i → ∀ s, Like (NodeRel c c' T J) (nextM c t k i s) (nextM c' t k i s)
  | .tip r, k, i, hc, .tip seen => by
    unfold nextM
    split_ifs with h
    · exact (Like.hash (.inl ⟨k, i, _, hc _ h, rfl, rfl⟩)).bind fun a => .pure _
    · exact .pure _
  | .join b n tl tr, k, i, hc, .join seen l r xs ys q => by
    unfold nextM
    split_ifs with h
    · refine (fill_like b (next_like tl _ _ hc.2.1) (next_like tr _ _ hc.2.2) _ _).bind fun ⟨ok, h⟩ => ?_
      dsimp only
      split
      · exact (Like.hash (.inr ⟨k, i, _, _, hc.1, rfl, rfl⟩)).bind fun a => .pure _
      · exact .pure _
    · exact .pure _
  | .tip _, _, _, _, .join .. => by unfold nextM; exact .pure _
  | .join .., _, _, _, .tip _ => by unfold nextM; exact .pure _

theorem forL_like {R : Query → Query → Prop} {α β : Type} {f f' : α → OracleComp HashSpec β} : ∀ l : List α, (∀ a ∈ l, Like R (f a) (f' a)) →
    Like R (forL f l) (forL f' l)
  | [], _ => .pure _
  | a :: l, h => by
    unfold forL
    exact (h a List.mem_cons_self).bind fun _ => (forL_like l fun a ha => h a (List.mem_cons_of_mem _ ha)).bind fun _ => .pure _

theorem add_like {k i : Nat} (hJ : J k i) : ∀ ps m, Like (NodeRel c c' T J) (addM c k i ps m) (addM c' k i ps m)
  | [], _ => .pure _
  | p :: ps, m => by
    unfold addM
    split_ifs
    · exact add_like hJ ps m
    · exact (Like.hash (.inr ⟨k, i, _, _, hJ, rfl, rfl⟩)).bind fun a => add_like hJ ps _

theorem batch_like : ∀ (t : Tr) (k i : Nat), Cover T J t k i → ∀ s, Like (NodeRel c c' T J) (batchM c t k i s) (batchM c' t k i s)
  | .tip r, k, i, hc, .tip seen => by
    unfold batchM
    refine (forL_like _ fun n hn => ?_).bind fun _ => .pure _
    have := List.mem_range.1 (List.mem_of_mem_drop hn)
    exact (Like.hash (.inl ⟨k, i, _, hc _ this, rfl, rfl⟩)).bind fun a => .pure _
  | .join b n tl tr, k, i, hc, .join seen l r xs ys q => by
    unfold batchM
    exact (batch_like tl _ _ hc.2.1 _).bind fun L => (batch_like tr _ _ hc.2.2 _).bind fun R => (add_like hc.1 _ _).bind fun _ => .pure _
  | .tip _, _, _, _, .join .. => by unfold batchM; exact .pure _
  | .join .., _, _, _, .tip _ => by unfold batchM; exact .pure _

/-- The two subtrees of a shape. -/
def CoverTop (T : Nat → Nat → Nat → Prop) (J : Nat → Nat → Prop) : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => Cover T J l (k - 1) 0 ∧ Cover T J r (k - 1) 1

theorem search_like (t : Tr) (k : Nat) (hc : CoverTop T J t k) : Like (NodeRel c c' T J) (searchM c t k) (searchM c' t k) := by
  cases t with
  | tip r => exact .pure _
  | join b n tl tr =>
    unfold searchM
    refine (fill_like b (next_like tl _ _ hc.1) (next_like tr _ _ hc.2) _ _).bind fun ⟨_, h⟩ => ?_
    dsimp only
    split
    · exact .pure _
    · exact (batch_like tl _ _ hc.1 _).bind fun L => (batch_like tr _ _ hc.2 _).bind fun R => .pure _
end

/-! ### Shapes -/

/-- Every node of the shape lies in the tree. `s = 0` for both hypertrees (H0-LN) and few-time trees. -/
theorem shape_cover {T : Nat → Nat → Nat → Prop} {J : Nat → Nat → Prop} (t nd s H : Nat) (h2 : nd % 2 = 0)
    (hJ : ∀ k i, s < k → k < H → i < 2 ^ (H - k) → (k = s + 1 → 2 * i < nd) → J k i)
    (h0 : ∀ i n, s < H → i < 2 ^ (H - s) → i < nd → n < mNonce t → T s i n)
    (h1 : ∀ i n, s + 1 < H → i < 2 ^ (H - (s + 1)) → nd ≤ 2 * i → n < mNonceSh t → T (s + 1) i n) :
    ∀ m d i, m + s + d = H → 0 < d → i < 2 ^ d → (m = 0 → i < nd) → Cover T J (shape t nd m d i) (m + s) i
  | 0, d, i, e, hd, hi, hn => by
    intro n hr
    have e1 : H - s = d := by omega
    rw [Nat.zero_add]
    exact h0 i n (by omega) (by rw [e1]; exact hi) (hn rfl) hr
  | m + 1, d, i, e, hd, hi, _ => by
    unfold shape
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
    by_cases h : m = 0 ∧ nd ≤ 2 * i
    · rw [if_pos h]
      obtain ⟨rfl, h⟩ := h
      intro n hr
      have e1 : H - (s + 1) = d := by omega
      rw [show 0 + 1 + s = s + 1 by omega]
      exact h1 i n (by omega) (by rw [e1]; exact hi) h hr
    · rw [if_neg h]
      have e1 : H - (m + 1 + s) = d := by omega
      refine ⟨hJ _ _ (by omega) (by omega) (by rw [e1]; exact hi) (fun hk => by by_contra hle; exact h ⟨by omega, by omega⟩), ?_, ?_⟩
      · rw [show m + 1 + s - 1 = m + s by omega]
        exact shape_cover t nd s H h2 hJ h0 h1 m (d + 1) _ (by omega) (by omega) (by omega) (by intro hm; by_contra; exact h ⟨hm, by omega⟩)
      · rw [show m + 1 + s - 1 = m + s by omega]
        exact shape_cover t nd s H h2 hJ h0 h1 m (d + 1) _ (by omega) (by omega) (by omega) (by intro hm; by_contra; exact h ⟨hm, by omega⟩)

theorem shape_top {T : Nat → Nat → Nat → Prop} {J : Nat → Nat → Prop} (t nd s H : Nat) (h2 : nd % 2 = 0) (hnd : 2 ≤ nd) (hH : s + 1 < H)
    (hJ : ∀ k i, s < k → k < H → i < 2 ^ (H - k) → (k = s + 1 → 2 * i < nd) → J k i)
    (h0 : ∀ i n, s < H → i < 2 ^ (H - s) → i < nd → n < mNonce t → T s i n)
    (h1 : ∀ i n, s + 1 < H → i < 2 ^ (H - (s + 1)) → nd ≤ 2 * i → n < mNonceSh t → T (s + 1) i n) : CoverTop T J (shape t nd (H - s) 0 0) H := by
  obtain ⟨m, hm⟩ : ∃ m, H - s = m + 1 := ⟨H - s - 1, by omega⟩
  rw [hm]
  unfold shape
  rw [if_neg (by omega)]
  have e : H - 1 = m + s := by omega
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact shape_cover t nd s H h2 hJ h0 h1 m 1 _ (by omega) (by omega) (by omega) (by omega)
  · exact shape_cover t nd s H h2 hJ h0 h1 m 1 _ (by omega) (by omega) (by omega) (by omega)

/-- An internal (non-nonce) node of `t`. -/
def Inner (t : STree) (k i : Nat) : Prop := t.HasNode k i ∧ t.inputs k i = none

/-- A nonce call of `t` at `(k, i)`. -/
def Tip (t : STree) (k i n : Nat) : Prop := t.HasNode k i ∧ n < 128 ∧
  ∃ u, t.inputs k i = some u ∧
    ∀ v, (ctxOf v t).ask k i n ((ctxOf v t).lv k i).1 ((ctxOf v t).lv k i).2 =
      NodeCall.q ⟨t, k, i, n, labelNode v u.1, labelNode v u.2, (t.input3 k i).elim 0 (labelNode v)⟩

theorem tipsVals_getD (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) {i : Nat} (h : i < htN l.val) :
    (tipsVals v l tree).getD i [] =
      [labelNode v (endLabel l tree ⟨i, h⟩ ⟨Fold.foldA l.val, by have := (foldShape l).1; omega⟩),
       labelNode v (endLabel l tree ⟨i, h⟩ ⟨Fold.foldA l.val + 1, by have := (foldShape l).1; omega⟩),
       labelNode v (endLabel l tree ⟨i, h⟩ ⟨Fold.foldA l.val + 2, by have := (foldShape l).1; omega⟩)] := by
  unfold tipsVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
  simp [List.finRange]
theorem ownerTops_getD (v : CircuitVals) (pos : PosN) {i : Nat} (h : i < nOwners (posU pos.val) 0) :
    (ownerTops v pos).getD i 0 = (labelNode v (topEdge pos 0 ⟨i, h⟩ 0), labelNode v (topEdge pos 0 ⟨i, h⟩ 1)) := by
  unfold ownerTops
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem htSizes : ∀ l : Fin 4, htDeep l.val % 8 = 0 ∧ 2 ≤ htDeep l.val ∧ htDeep l.val ≤ htN l.val ∧
    1 < htHeight l.val ∧ htDeep l.val / 2 + (htN l.val - htDeep l.val) = 2 ^ (htHeight l.val - 1) ∧
    htDeep l.val / 2 ≤ 2 ^ (htHeight l.val - 1) := by decide

theorem inner_ask (v : CircuitVals) {t : STree} {k i : Nat} (h : Inner t k i) (x y : Node) :
    (ctxOf v t).ask k i 0 x y = NodeCall.q ⟨t, k, i, 0, x, y, 0⟩ ∧ t.isHtTip k i = false := by
  cases t with
  | ht l tree =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := htSizes l
    have hnt : isLeafTip l.val k i = false := by
      cases ht : isLeafTip l.val k i with
      | false => rfl
      | true =>
        exfalso
        have hlf : leafAtIdx l.val k i < htN l.val := by
          have hk : k = 0 ∨ (k = 1 ∧ htDeep l.val / 2 ≤ i) := by simpa [isLeafTip] using ht
          unfold leafAtIdx
          rcases hk with rfl | ⟨rfl, hk⟩
          · simp only [if_true]; omega
          · rw [if_neg (by omega)]; omega
        unfold STree.inputs at h4
        dsimp only at h4
        rw [dif_pos ⟨ht, hlf⟩] at h4
        cases h4
    exact ⟨by simp [ctxOf, htCtx, NodeCall.q, hnt], hnt⟩
  | fts pos => exact ⟨rfl, rfl⟩

theorem mNonceSh_lt (t : Nat) (ht : t < 4) : mNonceSh t < 128 := by
  interval_cases t <;> decide

theorem tree_cover (t : STree) : CoverTop (Tip t) (Inner t) t.shape t.height := by
  cases t with
  | ht l tree =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := htSizes l
    have hn := mNonce_lt l.val (by omega)
    have hns := mNonceSh_lt l.val l.isLt
    refine shape_top l.val (htDeep l.val) 0 (htHeight l.val) (by omega) a2 a4
      (fun k i h1 h2 h3 h4 => ?_) (fun i n h1 h2 h3 h4 => ?_) (fun i n h1 h2 h3 h4 => ?_)
    · refine ⟨⟨h2, h3, .inl (by omega)⟩, ?_⟩
      unfold STree.inputs; dsimp only
      refine dif_neg fun hc => ?_
      have htip : k = 0 ∨ (k = 1 ∧ htDeep l.val / 2 ≤ i) := by simpa [isLeafTip] using hc.1
      omega
    · have ht : isLeafTip l.val 0 i = true := by simp [isLeafTip]
      have hlf : leafAtIdx l.val 0 i < htN l.val := by unfold leafAtIdx; simp only [if_true]; omega
      refine ⟨⟨h1, h2, .inr h3⟩, by omega, _, dif_pos ⟨ht, hlf⟩, fun v => ?_⟩
      simp only [ctxOf, htCtx, NodeCall.q, STree.input3, ht, hlf, and_self, dite_true, ↓reduceIte, Option.elim_some]
      rw [tipsVals_getD v l tree hlf]
    · rw [Nat.zero_add] at h2
      have ht : isLeafTip l.val 1 i = true := by simp [isLeafTip]; omega
      have hlf : leafAtIdx l.val 1 i < htN l.val := by unfold leafAtIdx; rw [if_neg (by omega)]; omega
      refine ⟨⟨h1, h2, .inl le_rfl⟩, by omega, _, dif_pos ⟨ht, hlf⟩, fun v => ?_⟩
      simp only [ctxOf, htCtx, NodeCall.q, STree.input3, ht, hlf, and_self, dite_true, ↓reduceIte, Option.elim_some]
      rw [tipsVals_getD v l tree hlf]
  | fts pos =>
    have hp : 4 ≤ posULog pos.val := by unfold posULog; omega
    have e : 2 ^ posULog pos.val = 2 * 2 ^ (posULog pos.val - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hpos := Nat.two_pow_pos (posULog pos.val - 1)
    refine shape_top 4 (2 ^ posULog pos.val) 0 (posULog pos.val) (by omega) (by omega) (by omega)
      (fun k i h1 h2 h3 _ => ⟨⟨h2, h3⟩, dif_neg fun hc => by omega⟩)
      (fun i n h1 h2 h3 h4 => ?_) (fun i n h1 h2 h3 _ => ?_)
    · refine ⟨⟨h1, h2⟩, lt_trans h4 (by decide), _, dif_pos ⟨rfl, h3⟩, fun v => ?_⟩
      simp only [ctxOf, ftsCtx, NodeCall.q, STree.ask, STree.input3, Option.elim_none, if_true]
      rw [ownerTops_getD v pos h3]
    · have h2 : i < 2 ^ (posULog pos.val - 1) := h2
      omega

/-! ### Calls of a tree -/

theorem srch_like (v v' : CircuitVals) (t : STree) : Like (NodeRel (ctxOf v t) (ctxOf v' t) (Tip t) (Inner t)) (srchM (ctxOf v t) t) (srchM (ctxOf v' t) t) :=
  search_like _ _ (tree_cover t)

/-- **Every call of a search is a call at a node of its tree.** -/
theorem mem_srchCalls {v : CircuitVals} {f : TimeN → BitVec 256} {t : STree} {q : Query} (h : q ∈ srchCalls v f t) : ∃ c : NodeCall, c.Ok ∧ c.t = t ∧ c.q = q := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
  have hr := List.Forall₂.get (srch_like v v t (stream f) 0).2 hj hj
  change NodeRel _ _ _ _ (srchCalls v f t)[j] _ at hr
  rw [e] at hr
  rcases hr with ⟨k, i, n, ⟨h1, h2, u, h3, h4⟩, eq, -⟩ | ⟨k, i, x, y, h1, eq, -⟩
  · have h5 : t.isHtTip k i = false → (t.input3 k i).elim 0 (labelNode v) = 0 := fun hf => by
      cases t with
      | ht l tree => simp only [STree.input3, STree.isHtTip] at hf ⊢; rw [dif_neg (by simp [hf])]; rfl
      | fts _ => rfl
    exact ⟨⟨t, k, i, n, labelNode v u.1, labelNode v u.2, (t.input3 k i).elim 0 (labelNode v)⟩,
      ⟨h1, h2, (fun a => by rw [h3] at a; cases a), h5⟩, rfl, (h4 v).symm.trans eq.symm⟩
  · obtain ⟨ha, hnt⟩ := inner_ask v h1 x y
    exact ⟨⟨t, k, i, 0, x, y, 0⟩, ⟨h1.1, Nat.zero_lt_of_lt (by decide : 0 < 128), fun _ => rfl, fun _ => rfl⟩, rfl, ha.symm.trans eq.symm⟩

/-- **A call whose low values agree is made at the same time.** -/
theorem srchCalls_same {v v' : CircuitVals} {f : TimeN → BitVec 256} {c : NodeCall} (hc : c.Ok)
    (hl : ∀ u, c.t.inputs c.k c.i = some u → labelNode v u.1 = labelNode v' u.1 ∧ labelNode v u.2 = labelNode v' u.2)
    (hl3 : ∀ w, c.t.input3 c.k c.i = some w → labelNode v w = labelNode v' w) {j : Nat}
    (h : (srchCalls v f c.t)[j]? = some c.q) : (srchCalls v' f c.t)[j]? = some c.q := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  unfold srchCalls at hj e ⊢
  have hall := (srch_like v v' c.t (stream f) 0).2
  have hj' : j < (runS (stream f) (srchM (ctxOf v' c.t) c.t) 0).2.length := lt_of_lt_of_eq hj hall.length_eq
  have hr := List.Forall₂.get hall hj hj'
  simp only [List.get_eq_getElem] at hr
  rw [List.getElem?_eq_getElem hj']
  rw [e] at hr
  rcases hr with ⟨k, i, n, ⟨h1, h2, u, h3, h4⟩, eq, eq'⟩ | ⟨k, i, x, y, h1, eq, eq'⟩
  · have h5 : c.t.isHtTip k i = false → (c.t.input3 k i).elim 0 (labelNode v) = 0 := fun hf => by
      cases ht : c.t with
      | ht l tree => rw [ht] at hf; simp only [STree.input3, STree.isHtTip] at hf ⊢; rw [dif_neg (by simp [hf])]; rfl
      | fts _ => rfl
    have heq : c.q = NodeCall.q ⟨c.t, k, i, n, labelNode v u.1, labelNode v u.2, (c.t.input3 k i).elim 0 (labelNode v)⟩ := eq.trans (h4 v)
    have hinj := nodeCall_inj hc ⟨h1, h2, (fun a => by rw [h3] at a; cases a), h5⟩ heq
    have ek : c.k = k := congrArg NodeCall.k hinj
    have ei : c.i = i := congrArg NodeCall.i hinj
    obtain ⟨l1, l2⟩ := hl u (by rw [ek, ei]; exact h3)
    have l3 : (c.t.input3 k i).elim 0 (labelNode v) = (c.t.input3 k i).elim 0 (labelNode v') := by
      cases hw : c.t.input3 k i with
      | none => rfl
      | some w => exact hl3 w (by rw [ek, ei]; exact hw)
    rw [eq', eq, h4 v, h4 v', l1, l2, l3]
  · rw [eq', eq, (inner_ask v h1 x y).1, (inner_ask v' h1 x y).1]

end ShrincsGolfCandidate.S2769.Red.PkG
