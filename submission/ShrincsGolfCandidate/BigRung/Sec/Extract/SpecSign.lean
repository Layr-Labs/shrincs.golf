/-
EXT stream (extraction / classification). The signer of the functional programs returns honest
signatures (obligation S1, with the forest half of H1).

* `search_some`: what a successful retry search returned.
* `getD_flatten_offset`, `sibling_global`, `tree_path_global`: three general facts (entry of a
  concatenation at an offset; the sibling index of a subtree against the global one; the recorded path of
  `Spec.tree` in global terms).
* `fpk_eq`, `forestTree_root`, `forest_fkey`, `forestTree_path`: child public keys, forest roots, the
  few-time public key and the recorded forest paths of SPEC-B are the honest `fpkH`, `fnodeH`, `fkeyH` of
  the instance `schemeOf`.
* `childKey_honest`: the child signature that SPEC-B's `childKey` records for a codeword, read in slot
  order (`childView`), is the honest one (`ChildHash.HonestSig`).
* `otsTree_record`, `otsTree_path`: the same for a hypertree layer.
* `layersSign_honest`: every layer entry of `Spec.layersSign` is the honest one (`LayerEntry`): honest
  accepted counter, honest values at the positions of the digits of its layer digest, honest path.
* `sign_isHonest`: **a signature that `Spec.sign` returns parses, and its view is honest**
  (`Scheme.IsHonest` of the instance with the honest accepted counters), for a parameter set whose codec
  round-trips; `sign_isHonest_frozen`: at the frozen set.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecHonest
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecCanonical
import ShrincsGolfCandidate.BigRung.Sec.Extract.Frozen

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### General facts -/

/-- **A successful retry search**: the returned counter is in range, its answer is accepted with the
returned value, and no earlier counter was accepted. -/
theorem search_some {α : Type} (hash : Hash) (inp : ℕ → Query) (acc : BitVec 256 → Option α) :
    ∀ (fuel ctr c : ℕ) (x : α), Spec.eval hash (Spec.search inp acc ctr fuel) = some (c, x) →
      acc (hash (inp c)) = some x ∧ ctr ≤ c ∧ c < ctr + fuel ∧
        ∀ c', ctr ≤ c' → c' < c → acc (hash (inp c')) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr c x h
    simp [Spec.search] at h
  | succ fuel ih =>
    intro ctr c x h
    simp only [Spec.search] at h
    rw [Spec.eval_ask_bind] at h
    cases hacc : acc (hash (inp ctr)) with
    | none =>
      rw [hacc] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (ctr + 1) c x h
      refine ⟨h1, by omega, by omega, fun c' hc1 hc2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
      · exact hacc
      · exact h4 c' hlt hc2
    | some y =>
      rw [hacc] at h
      have h' : some (ctr, y) = some (c, x) := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact ⟨hacc, le_rfl, by omega, fun c' hc1 hc2 => absurd hc2 (by omega)⟩

/-- Entry `i` of block `g` of a concatenation. -/
theorem getD_flatten_offset {α : Type*} (d : α) : ∀ (Ls : List (List α)) (g i : ℕ), g < Ls.length →
    i < (Ls.getD g []).length →
    Ls.flatten.getD (((Ls.take g).map List.length).sum + i) d = (Ls.getD g []).getD i d := by
  intro Ls
  induction Ls with
  | nil => intro g i hg; simp at hg
  | cons L rest ih =>
    intro g i hg hi
    cases g with
    | zero =>
      simp only [List.getD_cons_zero] at hi
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
        List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ hi]
    | succ g =>
      simp only [List.getD_cons_succ] at hi
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.getD_cons_succ]
      rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih g i (by simpa using hg) hi

/-- The sibling of a node of the subtree of height `h` rooted at `tau`, in global indices. -/
theorem sibling_global (tau h sel e : ℕ) (he : e < h) :
    tau * 2 ^ (h - e) + sibling (sel / 2 ^ e) = sibling ((tau * 2 ^ h + sel) / 2 ^ e) := by
  have h1 : (tau * 2 ^ h + sel) / 2 ^ e = tau * 2 ^ (h - e) + sel / 2 ^ e := by
    have hp : 2 ^ h = 2 ^ (h - e) * 2 ^ e := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt he)]
    rw [hp, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos e), Nat.add_comm]
  obtain ⟨n, hn⟩ : ∃ n, h - e = n + 1 := ⟨h - e - 1, by omega⟩
  have h2 : tau * 2 ^ (h - e) = 2 * (tau * 2 ^ n) := by rw [hn, pow_succ]; ring
  rw [h1, h2]
  generalize sel / 2 ^ e = x
  generalize tau * 2 ^ n = z
  unfold sibling
  split <;> split <;> omega

section Trees

variable (hash : Hash)

/-- **The path that `Spec.tree` records, in global terms**: when the node words and the leaves of the
tree are those of the subtree of height `h` rooted at `tau` of a global tree, entry `e` of the path of
leaf `sel` is the global node at height `e` that is the sibling of the ancestor of leaf
`tau 2^h + sel`. -/
theorem tree_path_global (leaf : ℕ → Spec.Prog (BitVec 128 × List (BitVec 129))) (h : ℕ)
    (word : ℕ → ℕ → ℕ) (sel : ℕ) (hsel : sel < 2 ^ h)
    (nhG : ℕ → ℕ → BitVec 128 → BitVec 128 → BitVec 128) (leafG : ℕ → BitVec 128) (tau : ℕ)
    (hn : ∀ e y l r, e ≤ h → nodeFn hash word e y l r = nhG e (tau * 2 ^ (h - e) + y) l r)
    (hl : ∀ y, y < 2 ^ h → (Spec.eval hash (leaf y)).1 = leafG (tau * 2 ^ h + y)) (e : ℕ) (he : e < h) :
    ((Spec.eval hash (Spec.tree leaf h word sel)).2.2).getD e 0 =
      merkleNode nhG leafG e (sibling ((tau * 2 ^ h + sel) / 2 ^ e)) := by
  have hdiv : sel / 2 ^ e < 2 ^ (h - e) := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt he)]
    exact hsel
  obtain ⟨n, hn'⟩ : ∃ n, h - e = n + 1 := ⟨h - e - 1, by omega⟩
  have hsib : sibling (sel / 2 ^ e) < 2 ^ (h - e) := by
    rw [hn', pow_succ] at hdiv ⊢
    generalize sel / 2 ^ e = x at hdiv
    generalize 2 ^ n = z at hdiv
    unfold sibling
    split <;> omega
  rw [tree_path hash leaf h word sel hsel e he,
    merkleNode_global _ nhG _ leafG h tau hn hl e (Nat.le_of_lt he) _ hsib, sibling_global tau h sel e he]

end Trees

section Honest

variable (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child)
  (octr : ℕ → ℕ → ℕ)

/-! ### The forest: honest values (the forest half of H1) -/

/-- The value that a chain records. -/
theorem chainRec_eq (ws wc c w y : ℕ) :
    Spec.chainRec hash ws wc c sk w y =
      chainVal (stepFn hash wc c) (Spec.T129 (hash (Spec.seedQuery ws c sk))) (w - 1 - y) := by
  simp only [Spec.chainRec, Spec.chainStart, Spec.eval_bind, Spec.eval_ask, Spec.eval_pure, eval_walk]
  rfl

/-- The honest group-chain value at position `p` of group `g`, in SPEC-B's terms. -/
theorem gval_eq (idx gc : ℕ) (g : Fin G.child.k) (p : ℕ) :
    Spec.eval hash (Spec.walk (Spec.wordAF 9 gc g.val idx) 0 0
      (Spec.T129 (hash (Spec.packQuery (Spec.wordAF 8 gc g.val idx) ((List.range G.child.s).map fun c =>
        (Spec.eval hash (Spec.chain (Spec.wordAF 6 gc g.val idx) (Spec.wordAF 7 gc g.val idx) c sk
          G.child.w none)).1)))) p) =
      ((schemeOf G hash sk conv octr).child idx gc).gval ((schemeOf G hash sk conv octr).fseed idx gc)
        g p := by
  rw [eval_walk]
  have hmap : ((List.range G.child.s).map fun c =>
      (Spec.eval hash (Spec.chain (Spec.wordAF 6 gc g.val idx) (Spec.wordAF 7 gc g.val idx) c sk
        G.child.w none)).1) =
      (List.range G.child.s).map fun c => chainVal (stepFn hash (Spec.wordAF 7 gc g.val idx) c)
        (Spec.T129 (hash (Spec.seedQuery (Spec.wordAF 6 gc g.val idx) c sk))) (G.child.w - 1) :=
    List.map_congr_left fun c _ => chain_none_fst hash sk _ _ c _
  rw [hmap, ← ofFn_val]
  rfl

/-- **`fpk(idx, gc)`**: the child public key that SPEC-B's `childKey` computes is the honest `fpkH`. -/
theorem fpk_eq (idx gc : ℕ) :
    (Spec.eval hash (Spec.childKey G.child sk idx gc none)).1 =
      (schemeOf G hash sk conv octr).fpkH idx gc := by
  have hmap : ((List.range G.child.k).map fun g =>
      (Spec.eval hash (Spec.group G.child sk idx gc g none)).1) =
      List.ofFn (((schemeOf G hash sk conv octr).child idx gc).groupEnds
        ((schemeOf G hash sk conv octr).fseed idx gc)) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro g _
    show (Spec.eval hash (Spec.group G.child sk idx gc g.val none)).1 = _
    rw [Spec.group_none_eval, gval_eq G hash sk conv octr idx gc g]
    rfl
  simp only [Spec.childKey, Spec.eval_bind, Spec.eval_mapM, Spec.eval_ask, Spec.eval_pure, Option.map_none,
    List.map_map]
  show Spec.T128 (hash (Spec.packQuery (Spec.wordAF 10 gc 0 idx) ((List.range G.child.k).map fun g =>
    (Spec.eval hash (Spec.group G.child sk idx gc g none)).1))) = _
  rw [hmap]
  rfl

/-- The leaves of forest tree `t` are the honest child public keys, whatever is recorded. -/
theorem forestLeaf_eq (idx t sel : ℕ) (word : Option (List Spec.GroupW))
    (hw : ∀ w, word = some w → Spec.WordOk G.child w) (y : ℕ) :
    (Spec.eval hash (Spec.childKey G.child sk idx (t * G.n + y) (if y = sel then word else none))).1 =
      (schemeOf G hash sk conv octr).fpkH idx (t * 2 ^ G.a + y) := by
  split
  · cases hword : word with
    | none => exact fpk_eq G hash sk conv octr idx _
    | some w =>
      rw [Spec.childKey_fst hash _ _ _ _ _ (hw w hword)]
      exact fpk_eq G hash sk conv octr idx _
  · exact fpk_eq G hash sk conv octr idx _

/-- **Forest roots**: the root of tree `t` of the forest of instance `idx` that SPEC-B's `forestTree`
computes (whatever it records) is the honest node `fnodeH idx a t`. -/
theorem forestTree_root (idx t sel : ℕ) (word : Option (List Spec.GroupW))
    (hw : ∀ w, word = some w → Spec.WordOk G.child w) :
    (Spec.eval hash (Spec.forestTree G sk idx t sel word)).1 =
      (schemeOf G hash sk conv octr).fnodeH idx G.a t := by
  unfold Spec.forestTree
  rw [tree_root]
  have key := merkleNode_global
    (nodeFn hash fun e y => Spec.fnodeWord idx e (t * G.n / 2 ^ e + y))
    (nodeFn hash (Spec.fnodeWord idx))
    (fun y => (Spec.eval hash (Spec.childKey G.child sk idx (t * G.n + y)
      (if y = sel then word else none))).1)
    ((schemeOf G hash sk conv octr).fpkH idx) G.a t
    (by
      intro e y l r he
      simp only [nodeFn]
      rw [show G.n = 2 ^ G.a from rfl, mul_pow_div t _ e he])
    (fun y _ => forestLeaf_eq G hash sk conv octr idx t sel word hw y)
    G.a le_rfl 0 (by simp)
  rw [key, Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero]
  rfl

/-- **The recorded forest path**: entry `e` of the path that `forestTree` records for child `sel` of tree
`t` is the honest node at height `e` that is the sibling of the ancestor of the child. -/
theorem forestTree_path (idx t sel : ℕ) (word : Option (List Spec.GroupW))
    (hw : ∀ w, word = some w → Spec.WordOk G.child w) (hsel : sel < 2 ^ G.a) (e : ℕ) (he : e < G.a) :
    ((Spec.eval hash (Spec.forestTree G sk idx t sel word)).2.2).getD e 0 =
      (schemeOf G hash sk conv octr).fnodeH idx e (sibling ((t * 2 ^ G.a + sel) / 2 ^ e)) := by
  unfold Spec.forestTree
  exact tree_path_global hash _ G.a _ sel hsel (nodeFn hash (Spec.fnodeWord idx))
    ((schemeOf G hash sk conv octr).fpkH idx) t
    (by
      intro e y l r he
      simp only [nodeFn]
      rw [show G.n = 2 ^ G.a from rfl, mul_pow_div t _ e he])
    (fun y _ => forestLeaf_eq G hash sk conv octr idx t sel word hw y) e he

/-- **The few-time public key** `P(idx)` that SPEC-B's `forest` computes is the honest `fkeyH`. -/
theorem forest_fkey (idx : ℕ) (sels : List ℕ) (words : Option (List (List Spec.GroupW)))
    (hw : ∀ ws, words = some ws → ∀ t, Spec.WordOk G.child (ws.getD t [])) :
    (Spec.eval hash (Spec.forest G sk idx sels words)).1 = (schemeOf G hash sk conv octr).fkeyH idx := by
  have hmap : ((List.range G.kt).map fun t => (Spec.eval hash (Spec.forestTree G sk idx t (sels.getD t 0)
      (words.map fun ws => ws.getD t []))).1) =
      List.ofFn ((schemeOf G hash sk conv octr).frootsH idx) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro t _
    show (Spec.eval hash (Spec.forestTree G sk idx t.val (sels.getD t.val 0)
      (words.map fun ws => ws.getD t.val []))).1 = _
    rw [forestTree_root G hash sk conv octr idx t.val _ _ (by
      intro w hw'
      cases hwords : words with
      | none => rw [hwords] at hw'; exact absurd hw' (by simp)
      | some ws =>
        rw [hwords] at hw'
        obtain rfl : ws.getD t.val [] = w := Option.some.inj hw'
        exact hw ws hwords t.val)]
    rfl
  simp only [Spec.forest, Spec.eval_bind, Spec.eval_mapM, Spec.eval_ask, Spec.eval_pure, List.map_map]
  show Spec.T128 (hash (Spec.rootsQuery (Spec.wordAF 12 0 0 idx) ((List.range G.kt).map fun t =>
    (Spec.eval hash (Spec.forestTree G sk idx t (sels.getD t 0) (words.map fun ws => ws.getD t []))).1))) = _
  rw [hmap]
  rfl

/-! ### The child signature that the signer records -/

/-- The list form of a codeword can be recorded: its distances are positions of their chains. -/
theorem listForm_wordOk (c : Cover.Codeword G.child) : Spec.WordOk G.child (listForm c) := by
  intro g
  by_cases hg : g < G.child.k
  · have hget : (listForm c).getD g default = gwOf (c.1 ⟨g, hg⟩) := listForm_getD c ⟨g, hg⟩
    rw [hget]
    cases c.1 ⟨g, hg⟩ with
    | inl a =>
      intro i hi
      have h : (List.ofFn fun i => (a.1 i : ℕ)).getD i 0 = (a.1 ⟨i, hi⟩ : ℕ) :=
        getD_ofFn_val (fun i => (a.1 i : ℕ)) ⟨i, hi⟩ 0
      show (List.ofFn fun i => (a.1 i : ℕ)).getD i 0 ≤ G.child.w - 1
      rw [h]
      have := (a.1 ⟨i, hi⟩).isLt
      omega
    | inr b =>
      show (b : ℕ) ≤ G.child.w2 - 1
      have := b.isLt
      omega
  · have hget : (listForm c).getD g default = default := by
      rw [List.getD_eq_default]
      rw [listForm_length]
      omega
    rw [hget]
    intro i _
    show ([] : List ℕ).getD i 0 ≤ _
    simp

/-- Entry `voff c g + i` of the child signature that `childKey` records for the codeword `c` is entry
`i` of what group `g` records. -/
theorem childKey_getD (idx gc : ℕ) (c : Cover.Codeword G.child) (g : Fin G.child.k) (i : ℕ)
    (hi : i < Spec.rlen G.child (gwOf (c.1 g))) :
    (Spec.eval hash (Spec.childKey G.child sk idx gc (some (listForm c)))).2.getD (voff c g.val + i) 0 =
      (Spec.eval hash (Spec.group G.child sk idx gc g.val (some (gwOf (c.1 g))))).2.getD i 0 := by
  have hrec : (Spec.eval hash (Spec.childKey G.child sk idx gc (some (listForm c)))).2 =
      ((List.range G.child.k).map fun u =>
        (Spec.eval hash (Spec.group G.child sk idx gc u
          (some ((listForm c).getD u default)))).2).flatten := by
    simp [Spec.childKey, List.map_map, Function.comp_def]
  have hlenLs : ((List.range G.child.k).map fun u =>
      (Spec.eval hash (Spec.group G.child sk idx gc u
        (some ((listForm c).getD u default)))).2).length = G.child.k := by simp
  have hget : ((List.range G.child.k).map fun u =>
      (Spec.eval hash (Spec.group G.child sk idx gc u
        (some ((listForm c).getD u default)))).2).getD g.val [] =
      (Spec.eval hash (Spec.group G.child sk idx gc g.val (some (gwOf (c.1 g))))).2 := by
    rw [Spec.getD_map_range _ _ _ _ g.isLt, listForm_getD]
  have hoff : ((((List.range G.child.k).map fun u =>
      (Spec.eval hash (Spec.group G.child sk idx gc u
        (some ((listForm c).getD u default)))).2).take g.val).map List.length).sum = voff c g.val := by
    have h1 : ((List.range G.child.k).map fun u =>
        (Spec.eval hash (Spec.group G.child sk idx gc u
          (some ((listForm c).getD u default)))).2).map List.length =
        (listForm c).map (Spec.rlen G.child) := by
      rw [List.map_map]
      have h2 : (List.range G.child.k).map (List.length ∘ fun u =>
          (Spec.eval hash (Spec.group G.child sk idx gc u (some ((listForm c).getD u default)))).2) =
          (List.range G.child.k).map fun u => Spec.rlen G.child ((listForm c).getD u default) :=
        List.map_congr_left fun u _ => Spec.group_record_length hash _ _ _ _ _ _
      rw [h2, ← ofFn_val]
      conv_rhs => rw [listForm, List.map_ofFn]
      congr 1
      funext u
      exact congrArg (Spec.rlen G.child) (listForm_getD c u)
    rw [List.map_take, h1, ← List.map_take]
    rfl
  rw [hrec, ← hoff, getD_flatten_offset 0 _ g.val i (by rw [hlenLs]; exact g.isLt)
    (by rw [hget, Spec.group_record_length]; exact hi), hget]

/-- **The child signature that the signer records is the honest one**: read in slot order according to
the codeword `c`, the values that `childKey` records for `c` are the honest values of the slots that `c`
names. -/
theorem childKey_honest (idx gc : ℕ) (c : Cover.Codeword G.child) :
    ((schemeOf G hash sk conv octr).child idx gc).HonestSig ((schemeOf G hash sk conv octr).fseed idx gc)
      c (childView c (Spec.eval hash (Spec.childKey G.child sk idx gc (some (listForm c)))).2) := by
  constructor
  · intro g a hga i
    have hok : Spec.GwOk G.child (some (.revealed (List.ofFn fun i => (a.1 i : ℕ)))) := by
      have h := listForm_wordOk G c g.val
      rw [listForm_getD, hga] at h
      exact h
    have hlen : i.val < Spec.rlen G.child (gwOf (c.1 g)) := by rw [hga]; exact i.isLt
    have h1 := childKey_getD G hash sk idx gc c g i.val hlen
    rw [hga] at h1
    have h2 : (Spec.eval hash (Spec.group G.child sk idx gc g.val
        (some (.revealed (List.ofFn fun i => (a.1 i : ℕ)))))).2.getD i.val 0 =
        chainVal (stepFn hash (Spec.wordAF 7 gc g.val idx) i.val)
          (Spec.T129 (hash (Spec.seedQuery (Spec.wordAF 6 gc g.val idx) i.val sk)))
          (G.child.w - 1 - (a.1 i : ℕ)) := by
      rw [Spec.group_revealed_record hash _ _ _ _ _ _ hok, Spec.getD_map_range _ _ _ _ i.isLt,
        chainRec_eq, getD_ofFn_val]
    exact h1.trans h2
  · intro g b hgb
    have hlen : 0 < Spec.rlen G.child (gwOf (c.1 g)) := by rw [hgb]; exact Nat.one_pos
    have h1 := childKey_getD G hash sk idx gc c g 0 hlen
    rw [Nat.add_zero, hgb] at h1
    have h2 : (Spec.eval hash (Spec.group G.child sk idx gc g.val (some (.hidden b)))).2.getD 0 0 =
        ((schemeOf G hash sk conv octr).child idx gc).gval ((schemeOf G hash sk conv octr).fseed idx gc)
          g (G.child.w2 - 1 - (b : ℕ)) := by
      rw [Spec.group_hidden_record]
      exact gval_eq G hash sk conv octr idx gc g _
    exact h1.trans h2

/-! ### One layer of the hypertree -/

/-- What the selected one-time key of `otsTree` records: the honest chain values at the positions that
the digits name. -/
theorem otsTree_record (i q : ℕ) (x : List ℕ) (hx : Spec.DigitsOk (G.layer i) x) :
    (Spec.eval hash (Spec.otsTree (G.layer i) sk i (q / 2 ^ (G.layer i).h) (q % 2 ^ (G.layer i).h)
      (some x))).2.1 =
      (List.range (G.layer i).l).map fun c =>
        chainVal (stepFn hash (Spec.wordAH 2 i 0 q) c)
          (Spec.T129 (hash (Spec.seedQuery (Spec.wordAH 1 i 0 q) c sk)))
          ((G.layer i).radix c - 1 - x.getD c 0) := by
  have hsel : q % 2 ^ (G.layer i).h < 2 ^ (G.layer i).h := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hq : q / 2 ^ (G.layer i).h * 2 ^ (G.layer i).h + q % 2 ^ (G.layer i).h = q := Nat.div_add_mod' q _
  unfold Spec.otsTree
  rw [Spec.tree_record _ _ _ _ _ hsel, if_pos rfl, hq, Spec.otsKey_record hash _ sk i q x hx]
  exact List.map_congr_left fun c _ => chainRec_eq hash sk _ _ c _ _

/-- **The recorded hypertree path**: entry `e` of the path that `otsTree` records for key `q` is the
honest node at height `e` that is the sibling of the ancestor of the key. -/
theorem otsTree_path (i q : ℕ) (digits : Option (List ℕ))
    (hd : ∀ x, digits = some x → Spec.DigitsOk (G.layer i) x) (e : ℕ) (he : e < (G.layer i).h) :
    ((Spec.eval hash (Spec.otsTree (G.layer i) sk i (q / 2 ^ (G.layer i).h) (q % 2 ^ (G.layer i).h)
      digits)).2.2).getD e 0 =
      (schemeOf G hash sk conv octr).onodeH i e (sibling (q / 2 ^ e)) := by
  have hsel : q % 2 ^ (G.layer i).h < 2 ^ (G.layer i).h := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hq : q / 2 ^ (G.layer i).h * 2 ^ (G.layer i).h + q % 2 ^ (G.layer i).h = q := Nat.div_add_mod' q _
  have key := tree_path_global hash
    (fun y => Spec.otsKey (G.layer i) sk i (q / 2 ^ (G.layer i).h * 2 ^ (G.layer i).h + y)
      (if y = q % 2 ^ (G.layer i).h then digits else none))
    (G.layer i).h (fun e y => Spec.onodeWord i e (q / 2 ^ (G.layer i).h * 2 ^ (G.layer i).h / 2 ^ e + y))
    (q % 2 ^ (G.layer i).h) hsel
    (nodeFn hash (Spec.onodeWord i)) ((schemeOf G hash sk conv octr).opkH i) (q / 2 ^ (G.layer i).h)
    (by
      intro e y l r he
      simp only [nodeFn]
      rw [mul_pow_div _ _ e he])
    (by
      intro y _
      show (Spec.eval hash (Spec.otsKey (G.layer i) sk i (q / 2 ^ (G.layer i).h * 2 ^ (G.layer i).h + y)
        (if y = q % 2 ^ (G.layer i).h then digits else none))).1 = _
      split
      · cases hdig : digits with
        | none => exact opk_eq G hash sk conv octr i _
        | some x =>
          rw [Spec.otsKey_fst hash _ _ _ _ _ (hd x hdig)]
          exact opk_eq G hash sk conv octr i _
      · exact opk_eq G hash sk conv octr i _)
    e he
  rw [hq] at key
  exact key

/-! ### The layers of a signature -/

/-- **The entry of layer `i` of a signature for instance `idx` is the honest one**: its counter is the
honest accepted counter of the key `q_i = idx div 2^(o_i)` and is below the cutoff, its values are the
honest chain values at the positions named by the digits of the layer digest at that counter, and its
path is the honest path of the key. -/
def LayerEntry (idx i : ℕ) (e : ℕ × List (BitVec 129) × List (BitVec 128)) : Prop :=
  e.1 = octrOf G hash sk conv i (idx / 2 ^ G.off i) ∧ e.1 < 2 ^ (G.layer i).ctrBits ∧
    ∃ x, Spec.decodeDigits (G.layer i) (hash (Spec.layerInput i (idx / 2 ^ G.off i)
        (msgOf G hash sk conv i (idx / 2 ^ G.off i)) e.1)) = some x ∧
      e.2.1 = ((List.range (G.layer i).l).map fun c =>
        chainVal (stepFn hash (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)
          (Spec.T129 (hash (Spec.seedQuery (Spec.wordAH 1 i 0 (idx / 2 ^ G.off i)) c sk)))
          ((G.layer i).radix c - 1 - x.getD c 0)) ∧
      e.2.2.length = (G.layer i).h ∧
      ∀ k, k < (G.layer i).h → e.2.2.getD k 0 =
        (fullScheme G hash sk conv).onodeH i k (sibling (idx / 2 ^ G.off i / 2 ^ k))

/-- **The layers that the signer returns are the honest ones.** -/
theorem layersSign_honest (idx : ℕ)
    (hdig : ∀ j a x, j < G.d → Spec.decodeDigits (G.layer j) a = some x → Spec.DigitsOk (G.layer j) x) :
    ∀ (fuel i : ℕ) (M : BitVec 128) (ls : List (ℕ × List (BitVec 129) × List (BitVec 128))),
      i + fuel ≤ G.d → M = msgOf G hash sk conv i (idx / 2 ^ G.off i) →
      Spec.eval hash (Spec.layersSign G sk idx i M fuel) = some ls →
      ls.length = fuel ∧ ∀ k, k < fuel → LayerEntry G hash sk conv idx (i + k) (ls.getD k default) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i M ls _ _ h
    have h' : some [] = some ls := h
    obtain rfl := Option.some.inj h'
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ fuel ih =>
    intro i M ls hi hM h
    simp only [Spec.layersSign, Spec.eval_bind] at h
    cases hsr : Spec.eval hash (Spec.search (Spec.layerInput i (idx / 2 ^ G.off i) M)
        (Spec.decodeDigits (G.layer i)) 0 (2 ^ (G.layer i).ctrBits)) with
    | none =>
      rw [hsr] at h
      exact absurd h (by simp)
    | some cx =>
      obtain ⟨ctr, x⟩ := cx
      rw [hsr] at h
      simp only [Spec.eval_bind] at h
      obtain ⟨hdec, -, hctr, -⟩ := search_some hash _ _ _ 0 ctr x hsr
      have hx : Spec.DigitsOk (G.layer i) x := hdig i _ x (by omega) hdec
      have hxs : ∀ x', some x = some x' → Spec.DigitsOk (G.layer i) x' := by
        intro x' hx'
        obtain rfl := Option.some.inj hx'
        exact hx
      have hroot : (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
          (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).1 =
          msgOf G hash sk conv (i + 1) (idx / 2 ^ G.off (i + 1)) := by
        rw [otsTree_root G hash sk conv (fun _ _ => 0) i _ _ (some x) hxs, G.off_succ i (by omega), pow_add,
          ← Nat.div_div_eq_div_mul]
        rfl
      cases hrest : Spec.eval hash (Spec.layersSign G sk idx (i + 1)
          (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
            (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).1 fuel) with
      | none =>
        rw [hrest] at h
        exact absurd h (by simp)
      | some rest =>
        rw [hrest] at h
        have h' : some ((ctr,
            (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
              (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).2.1,
            (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
              (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).2.2) :: rest) = some ls := h
        obtain rfl := Option.some.inj h'
        obtain ⟨hlen, hent⟩ := ih (i + 1) _ rest (by omega) hroot hrest
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero =>
          show LayerEntry G hash sk conv idx i (ctr,
            (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
              (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).2.1,
            (Spec.eval hash (Spec.otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
              (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).2.2)
          unfold LayerEntry
          refine ⟨?_, ?_, x, ?_, ?_, ?_, ?_⟩
          · show ctr = ((Spec.eval hash (Spec.search (Spec.layerInput i (idx / 2 ^ G.off i)
              (msgOf G hash sk conv i (idx / 2 ^ G.off i))) (Spec.decodeDigits (G.layer i)) 0
                (2 ^ (G.layer i).ctrBits))).map Prod.fst).getD 0
            rw [← hM, hsr]
            rfl
          · have h0 : ctr < 0 + 2 ^ (G.layer i).ctrBits := hctr
            rwa [Nat.zero_add] at h0
          · rw [← hM]
            exact hdec
          · exact otsTree_record G hash sk i _ x hx
          · exact (Spec.otsTree_record_length hash _ sk i _ x hx).2
          · intro k hk
            exact otsTree_path G hash sk conv (octrOf G hash sk conv) i _ (some x) hxs k hk
        | succ k =>
          have hk' := hent k (by omega)
          rw [show i + 1 + k = i + (k + 1) by omega] at hk'
          exact hk'

/-! ### The signer returns honest signatures -/

theorem getD_map' {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- **S1, for a parameter set whose signature codec round-trips**: a byte string that `Spec.sign`
returns parses; its randomizer is the answer to the RAND input, its digest counter and digest fields are
what the signer's digest search returned; and the view of the parsed signature is honest for the scheme
with the honest accepted counters. -/
theorem sign_isHonest (hrt : Spec.SigRoundTrip G) (hcl : Spec.ChildSigLength G)
    (hW : ∀ d f, G.parseDigest d = some f → ∀ t, t < G.kt →
      G.unrankCodeword (f.ranks.getD t 0) = listForm (conv (G.unrankCodeword (f.ranks.getD t 0))))
    (hdig : ∀ j a x, j < G.d → Spec.decodeDigits (G.layer j) a = some x → Spec.DigitsOk (G.layer j) x)
    (m : Message) (b : Bytes G.S) (h : Spec.eval hash (Spec.sign G sk m) = some b) :
    ∃ p f, Spec.decodeSig G b = some p ∧ p.R = Spec.T128 (hash (Spec.randQuery sk m)) ∧
      Spec.eval hash (Spec.search (Spec.digestInput p.R m) G.parseDigest 0 (2 ^ G.dctrBits)) =
        some (p.dctr, f) ∧
      (fullScheme G hash sk conv).IsHonest m (sigView G hash conv m p) := by
  simp only [Spec.sign, Spec.eval_bind, Spec.eval_ask] at h
  cases hsr : Spec.eval hash (Spec.search (Spec.digestInput (Spec.T128 (hash (Spec.randQuery sk m))) m)
      G.parseDigest 0 (2 ^ G.dctrBits)) with
  | none =>
    rw [hsr] at h
    exact absurd h (by simp)
  | some cf =>
    obtain ⟨dctr, f⟩ := cf
    rw [hsr] at h
    simp only [Spec.eval_bind] at h
    obtain ⟨hf, -, hdctr, -⟩ := search_some hash _ _ _ 0 dctr f hsr
    obtain ⟨-, -, hrl, hcs⟩ := Spec.parseDigest_facts G _ f hf
    have hwgetD : ∀ t, t < G.kt →
        (f.ranks.map G.unrankCodeword).getD t [] = G.unrankCodeword (f.ranks.getD t 0) := by
      intro t ht
      rw [← hrl] at ht
      simp [List.getD_eq_getElem?_getD, ht]
    have hwok : ∀ t, Spec.WordOk G.child ((f.ranks.map G.unrankCodeword).getD t []) := by
      intro t
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases f.ranks[t]? with _ | r
      · exact Spec.wordOk_nil _
      · exact Spec.unrankCodeword_ok _ _
    obtain ⟨fo, hfo⟩ : ∃ fo, fo =
        Spec.eval hash (Spec.forest G sk f.idx f.cs (some (f.ranks.map G.unrankCodeword))) := ⟨_, rfl⟩
    rw [← hfo] at h
    have hM0 : fo.1 = msgOf G hash sk conv 0 (f.idx / 2 ^ G.off 0) := by
      rw [hfo, forest_fkey G hash sk conv (fun _ _ => 0) f.idx f.cs _ (by
        intro ws hws t
        obtain rfl := Option.some.inj hws
        exact hwok t), G.off_zero, pow_zero, Nat.div_one]
      rfl
    have hfo2 : ∀ t, t < G.kt → fo.2.getD t ([], []) =
        (Spec.eval hash (Spec.forestTree G sk f.idx t (f.cs.getD t 0)
          (some ((f.ranks.map G.unrankCodeword).getD t [])))).2 := by
      intro t ht
      rw [hfo]
      simp only [Spec.forest, Spec.eval_bind, Spec.eval_pure, Spec.eval_mapM, List.map_map,
        Function.comp_def, Option.map_some]
      rw [Spec.getD_map_range _ _ _ _ ht]
    cases hls : Spec.eval hash (Spec.layersSign G sk f.idx 0 fo.1 G.d) with
    | none =>
      rw [hls] at h
      exact absurd h (by simp)
    | some ls =>
      rw [hls] at h
      obtain ⟨parts, hparts⟩ : ∃ parts : Spec.SigParts, parts =
          ⟨Spec.T128 (hash (Spec.randQuery sk m)), dctr, ls.map Prod.fst, fo.2, ls.map Prod.snd⟩ :=
        ⟨_, rfl⟩
      have h' : some (Spec.encodeSig G parts) = some b := by rw [hparts]; exact h
      have hb : Spec.encodeSig G parts = b := Option.some.inj h'
      obtain ⟨hlen, hent⟩ := layersSign_honest G hash sk conv f.idx hdig G.d 0 fo.1 ls (by omega) hM0 hls
      have hent' : ∀ k, k < G.d → LayerEntry G hash sk conv f.idx k (ls.getD k default) := by
        intro k hk
        have hk' := hent k hk
        rwa [Nat.zero_add] at hk'
      have hctrs : ∀ i, parts.ctrs.getD i 0 = (ls.getD i default).1 := by
        intro i
        rw [hparts]
        exact getD_map' Prod.fst ls i default
      have hlp : ∀ i, parts.lparts.getD i ([], []) = (ls.getD i default).2 := by
        intro i
        rw [hparts]
        exact getD_map' Prod.snd ls i default
      have hfp : parts.fparts = fo.2 := by rw [hparts]
      have hRp : parts.R = Spec.T128 (hash (Spec.randQuery sk m)) := by rw [hparts]
      have hDp : parts.dctr = dctr := by rw [hparts]
      have hwf : Spec.SigWellFormed G parts := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hDp]
          have h0 : dctr < 0 + 2 ^ G.dctrBits := hdctr
          rwa [Nat.zero_add] at h0
        · rw [hparts]
          show (ls.map Prod.fst).length = G.d
          rw [List.length_map]
          exact hlen
        · intro i hi
          rw [hctrs]
          exact (hent' i hi).2.1
        · rw [hfp, hfo]
          simp [Spec.forest]
        · intro t ht
          rw [hfp, hfo2 t ht]
          constructor
          · unfold Spec.forestTree
            rw [Spec.tree_record _ _ _ _ _ (hcs t ht), if_pos rfl, hwgetD t ht]
            exact hcl hash sk f.idx _ _
          · simp [Spec.forestTree, Spec.tree]
        · rw [hparts]
          show (ls.map Prod.snd).length = G.d
          rw [List.length_map]
          exact hlen
        · intro i hi
          rw [hlp]
          obtain ⟨-, -, x, -, h4, h5, -⟩ := hent' i hi
          exact ⟨by rw [h4]; simp, h5⟩
      have hfp' : G.parseDigest (hash (Spec.digestInput parts.R m parts.dctr)) = some f := by
        rw [hRp, hDp]
        exact hf
      refine ⟨parts, f, by rw [← hb]; exact hrt parts hwf, hRp, by rw [hRp, hDp]; exact hsr, ?_⟩
      unfold Scheme.IsHonest
      refine ⟨selOfFields G conv f, ?_, ?_⟩
      · show (G.parseDigest (hash (Spec.digestInput parts.R m parts.dctr))).map _ = _
        rw [hfp']
        rfl
      · unfold Scheme.HonestView
        refine ⟨fun t => ?_, fun i hi => ?_⟩
        · have ht : t.val < G.kt := t.isLt
          have hword : (f.ranks.map G.unrankCodeword).getD t.val [] =
              listForm ((selOfFields G conv f).word t) := by
            rw [hwgetD t.val ht]
            exact hW _ f hf t.val ht
          have hpart : parts.fparts.getD t.val ([], []) =
              (Spec.eval hash (Spec.forestTree G sk f.idx t.val (f.cs.getD t.val 0)
                (some (listForm ((selOfFields G conv f).word t))))).2 := by
            rw [hfp, hfo2 t.val ht, hword]
          unfold Scheme.TreeHonest
          constructor
          · rw [show (sigView G hash conv m parts).fsig t = _ from
              can_fsig_eq G hash conv m parts f hfp' t, hpart]
            unfold Spec.forestTree
            rw [Spec.tree_record _ _ _ _ _ (hcs t.val ht), if_pos rfl]
            exact childKey_honest G hash sk conv (octrOf G hash sk conv) f.idx _ _
          · intro e he
            show (parts.fparts.getD t.val ([], [])).2.getD e 0 = _
            rw [hpart]
            exact forestTree_path G hash sk conv (octrOf G hash sk conv) f.idx t.val _ _ (by
              intro w hw
              obtain rfl := Option.some.inj hw
              exact listForm_wordOk G _) (hcs t.val ht) e he
        · obtain ⟨h1, -, x, h3, h4, -, h6⟩ := hent' i hi
          unfold Scheme.LayerHonest
          rw [key_shapeOf]
          refine ⟨?_, fun c => x.getD c.val 0, ?_, ?_, ?_⟩
          · show parts.ctrs.getD i 0 = octrOf G hash sk conv i (f.idx / 2 ^ G.off i)
            rw [hctrs]
            exact h1
          · show (Spec.decodeDigits (G.layer i) (hash (Spec.layerInput i (f.idx / 2 ^ G.off i)
              (msgOf G hash sk conv i (f.idx / 2 ^ G.off i))
              (octrOf G hash sk conv i (f.idx / 2 ^ G.off i))))).map
                (fun x (c : Fin (G.layer i).l) => x.getD c.val 0) = _
            rw [← h1, h3]
            rfl
          · intro c
            have hc : c.val < (G.layer i).l := c.isLt
            show (parts.lparts.getD i ([], [])).1.getD c.val 0 = _
            rw [hlp, h4, Spec.getD_map_range _ _ _ _ hc]
            rfl
          · intro e he
            show (parts.lparts.getD i ([], [])).2.getD e 0 = _
            rw [hlp]
            exact h6 e he

end Honest

/-- **S1 at the frozen set**: a byte string that `Spec.sign` returns under `hash` and `sk` parses, and the
view of the parsed signature is honest for `FS hash sk` (exactly the hypothesis `Hs` of
`classification_frozen_of`). -/
theorem sign_isHonest_frozen (hash : Hash) (sk : SecretKey) (m : Message) (b : Bytes Spec.frozen.S)
    (h : Spec.eval hash (Spec.sign Spec.frozen sk m) = some b) :
    ∃ p, Spec.decodeSig Spec.frozen b = some p ∧ (FS hash sk).IsHonest m (frozenView hash m p) := by
  obtain ⟨p, f, hp, -, -, hon⟩ := sign_isHonest Spec.frozen hash sk frozenConv
    (Spec.roundTrip Spec.frozen (by decide)) Spec.frozen_childSigLength frozen_words
    (fun j a x hj hx => Spec.frozen_digitsOk j a x hj hx) m b h
  exact ⟨p, hp, hon⟩

/-- **The digest input of a returned signature is the accepted input of the signer's digest search**: the
randomizer is the answer to the RAND input of `(sk, m)`, and the digest counter (with the digest fields)
is the result of the search over `digestInput R m`. -/
theorem sign_digest_frozen (hash : Hash) (sk : SecretKey) (m : Message) (b : Bytes Spec.frozen.S)
    (h : Spec.eval hash (Spec.sign Spec.frozen sk m) = some b) :
    ∃ p f, Spec.decodeSig Spec.frozen b = some p ∧ p.R = Spec.T128 (hash (Spec.randQuery sk m)) ∧
      Spec.eval hash (Spec.search (Spec.digestInput p.R m) Spec.frozen.parseDigest 0
        (2 ^ Spec.frozen.dctrBits)) = some (p.dctr, f) := by
  obtain ⟨p, f, hp, hR, hs, -⟩ := sign_isHonest Spec.frozen hash sk frozenConv
    (Spec.roundTrip Spec.frozen (by decide)) Spec.frozen_childSigLength frozen_words
    (fun j a x hj hx => Spec.frozen_digitsOk j a x hj hx) m b h
  exact ⟨p, f, hp, hR, hs⟩

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.sign_isHonest
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.sign_isHonest_frozen
