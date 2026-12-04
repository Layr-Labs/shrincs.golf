/-
SPEC-B: the honest structure of a secret key under one hash function (`big/SPEC.md` 4), what each one-time
key signs (`layerMessage`, 4.3), and locality: the classes each honest value reads.

Every honest value is the value of the program that the reference runs to compute it, under the hash
function (`eval hash`): so the honest values and the programs cannot disagree by construction.
Locality: every program here asks only classes 1-4 and 6-12 (`TagsIn`), so two hash functions that
agree outside class ODIG (tag 5) give the same honest values (`layerMessage_local`).
-/
import ShrincsGolfCandidate.BigRung.Spec.Forest

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-! ### Honest values -/

section Honest

variable (G : Gen) (hash : Hash) (sk : SecretKey)

/-- Value at position `p` of the chain with seed word `ws`, step word `wc`, chain index `c` (one-time
chains: `ws = AH(1,i,0,q)`, `wc = AH(2,i,0,q)`; child chains: `AF(6,gc,g,idx)`, `AF(7,gc,g,idx)`). -/
def chainValue (ws wc c p : ℕ) : BitVec 129 :=
  eval hash (do let v ← chainStart ws c sk; walk wc c 0 v p)

/-- `opk(i, q)`. -/
def opk (i q : ℕ) : BitVec 128 := (eval hash (otsKey (G.layer i) sk i q none)).1

/-- `node_i(e, g)`: the root of the subtree of height `e` with global index `g` of layer `i`. -/
def onode (i e g : ℕ) : BitVec 128 :=
  (eval hash (tree (fun y => otsKey (G.layer i) sk i (g * 2 ^ e + y) none) e
    (fun e' y => onodeWord i e' (g * 2 ^ e / 2 ^ e' + y)) 0)).1

/-- `fpk(idx, gc)`. -/
def fpk (idx gc : ℕ) : BitVec 128 := (eval hash (childKey G.child sk idx gc none)).1

/-- `P(idx)`: the few-time public key of instance `idx`. -/
def fewTimePk (idx : ℕ) : BitVec 128 := (eval hash (forest G sk idx [] none)).1

end Honest

/-! ### What each one-time key signs -/

/-- The program computing the message of key `q` of layer `i`: `P(q)` for layer 0, the root of tree `q`
of layer `i - 1` otherwise. -/
def layerMessageProg (G : Gen) (sk : SecretKey) : (i q : ℕ) → Prog (BitVec 128)
  | 0, q => do
      let r ← forest G sk q [] none
      pure r.1
  | i + 1, q => do
      let r ← otsTree (G.layer i) sk i q 0 none
      pure r.1

/-- `M` of key `q` of layer `i` (`big/SPEC.md` 4.3). -/
def layerMessage (G : Gen) (hash : Hash) (sk : SecretKey) (i q : ℕ) : BitVec 128 :=
  eval hash (layerMessageProg G sk i q)

/-! ### Locality -/

section Locality

/-- Tags of the honest structure: every class except ODIG (5), RAND, MDIG. -/
def StructTag (t : ℕ) : Prop := t ≠ 5 ∧ t ≠ 13 ∧ t ≠ 14

theorem tags_walk (w0 c p : ℕ) (v : BitVec 129) (n : ℕ) (h : StructTag (w0 % 256)) :
    TagsIn StructTag (walk w0 c p v n) := by
  induction n generalizing p v with
  | zero => exact TagsIn.pure _ _
  | succ n ih =>
    exact TagsIn.bind (TagsIn.ask (by rw [tagOf_stepQuery]; exact h)) fun _ => ih _ _

theorem tags_chainStart (w0 c : ℕ) (sk : SecretKey) (h : StructTag (w0 % 256)) :
    TagsIn StructTag (chainStart w0 c sk) :=
  TagsIn.bind (TagsIn.ask (by rw [tagOf_seedQuery]; exact h)) fun _ => TagsIn.pure _ _

theorem tags_chain (ws wc c : ℕ) (sk : SecretKey) (w : ℕ) (x : Option ℕ)
    (hs : StructTag (ws % 256)) (hc : StructTag (wc % 256)) :
    TagsIn StructTag (chain ws wc c sk w x) := by
  unfold chain
  refine TagsIn.bind (tags_chainStart _ _ _ hs) fun v => ?_
  cases x with
  | none => exact TagsIn.bind (tags_walk _ _ _ _ _ hc) fun _ => TagsIn.pure _ _
  | some x =>
    exact TagsIn.bind (tags_walk _ _ _ _ _ hc) fun _ =>
      TagsIn.bind (tags_walk _ _ _ _ _ hc) fun _ => TagsIn.pure _ _

theorem tags_groupChain (wg : ℕ) (v : BitVec 129) (w2 : ℕ) (b : Option ℕ) (h : StructTag (wg % 256)) :
    TagsIn StructTag (groupChain wg v w2 b) := by
  unfold groupChain
  cases b with
  | none => exact TagsIn.bind (tags_walk _ _ _ _ _ h) fun _ => TagsIn.pure _ _
  | some b =>
    exact TagsIn.bind (tags_walk _ _ _ _ _ h) fun _ =>
      TagsIn.bind (tags_walk _ _ _ _ _ h) fun _ => TagsIn.pure _ _

theorem structTag_AH (tag i e g : ℕ) (ht : tag < 5 ∨ (5 < tag ∧ tag < 13)) :
    StructTag (wordAH tag i e g % 256) := by
  rw [wordAH_mod _ _ _ _ (by omega)]; unfold StructTag; omega

theorem structTag_AF (tag gc u idx : ℕ) (ht : tag < 5 ∨ (5 < tag ∧ tag < 13)) :
    StructTag (wordAF tag gc u idx % 256) := by
  rw [wordAF_mod _ _ _ _ (by omega)]; unfold StructTag; omega

theorem tags_otsKey (L : LayerP) (sk : SecretKey) (i q : ℕ) (digits : Option (List ℕ)) :
    TagsIn StructTag (otsKey L sk i q digits) := by
  unfold otsKey
  refine TagsIn.bind (TagsIn.mapM _ fun c _ => tags_chain _ _ _ _ _ _
    (structTag_AH _ _ _ _ (by omega)) (structTag_AH _ _ _ _ (by omega))) fun cs => ?_
  exact TagsIn.bind (TagsIn.ask (by rw [tagOf_packQuery]; exact structTag_AH _ _ _ _ (by omega)))
    fun _ => TagsIn.pure _ _

theorem tags_levelUp (word : ℕ → ℕ) (level : List (BitVec 128)) (hw : ∀ y, StructTag (word y % 256)) :
    TagsIn StructTag (levelUp word level) := by
  unfold levelUp
  exact TagsIn.mapM _ fun y _ =>
    TagsIn.bind (TagsIn.ask (by rw [tagOf_nodeQuery]; exact hw y)) fun _ => TagsIn.pure _ _

theorem tags_climbAll (word : ℕ → ℕ → ℕ) (hw : ∀ e y, StructTag (word e y % 256)) (e n : ℕ)
    (level : List (BitVec 128)) : TagsIn StructTag (climbAll word e n level) := by
  induction n generalizing e level with
  | zero => exact TagsIn.pure _ _
  | succ n ih =>
    exact TagsIn.bind (tags_levelUp _ _ (hw _)) fun _ =>
      TagsIn.bind (ih _ _) fun _ => TagsIn.pure _ _

theorem tags_tree (leaf : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel : ℕ) (hl : ∀ y, TagsIn StructTag (leaf y)) (hw : ∀ e y, StructTag (word e y % 256)) :
    TagsIn StructTag (tree leaf h word sel) := by
  unfold tree
  exact TagsIn.bind (TagsIn.mapM _ fun y _ => hl y) fun _ =>
    TagsIn.bind (tags_climbAll _ hw _ _ _) fun _ => TagsIn.pure _ _

theorem tags_otsTree (L : LayerP) (sk : SecretKey) (i tau sel : ℕ) (digits : Option (List ℕ)) :
    TagsIn StructTag (otsTree L sk i tau sel digits) :=
  tags_tree _ _ _ _ (fun _ => tags_otsKey _ _ _ _ _) fun _ _ => structTag_AH _ _ _ _ (by omega)

theorem tags_group (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (gw : Option GroupW) :
    TagsIn StructTag (group ch sk idx gc g gw) := by
  unfold group
  refine TagsIn.bind (TagsIn.mapM _ fun c _ => tags_chain _ _ _ _ _ _
    (structTag_AF _ _ _ _ (by omega)) (structTag_AF _ _ _ _ (by omega))) fun cs => ?_
  refine TagsIn.bind (TagsIn.ask (by rw [tagOf_packQuery]; exact structTag_AF _ _ _ _ (by omega)))
    fun _ => ?_
  exact TagsIn.bind (tags_groupChain _ _ _ _ (structTag_AF _ _ _ _ (by omega))) fun _ => TagsIn.pure _ _

theorem tags_childKey (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) (word : Option (List GroupW)) :
    TagsIn StructTag (childKey ch sk idx gc word) := by
  unfold childKey
  refine TagsIn.bind (TagsIn.mapM _ fun g _ => tags_group _ _ _ _ _ _) fun _ => ?_
  exact TagsIn.bind (TagsIn.ask (by rw [tagOf_packQuery]; exact structTag_AF _ _ _ _ (by omega)))
    fun _ => TagsIn.pure _ _

theorem tags_forestTree (G : Gen) (sk : SecretKey) (idx t sel : ℕ) (word : Option (List GroupW)) :
    TagsIn StructTag (forestTree G sk idx t sel word) :=
  tags_tree _ _ _ _ (fun _ => tags_childKey _ _ _ _ _) fun _ _ => structTag_AF _ _ _ _ (by omega)

theorem tags_forest (G : Gen) (sk : SecretKey) (idx : ℕ) (sels : List ℕ)
    (words : Option (List (List GroupW))) : TagsIn StructTag (forest G sk idx sels words) := by
  unfold forest
  refine TagsIn.bind (TagsIn.mapM _ fun t _ => tags_forestTree _ _ _ _ _ _) fun _ => ?_
  exact TagsIn.bind (TagsIn.ask (by rw [tagOf_rootsQuery]; exact structTag_AF _ _ _ _ (by omega)))
    fun _ => TagsIn.pure _ _

theorem tags_layerMessageProg (G : Gen) (sk : SecretKey) (i q : ℕ) :
    TagsIn StructTag (layerMessageProg G sk i q) := by
  cases i with
  | zero => exact TagsIn.bind (tags_forest _ _ _ _ _) fun _ => TagsIn.pure _ _
  | succ i => exact TagsIn.bind (tags_otsTree _ _ _ _ _ _) fun _ => TagsIn.pure _ _

/-- **Locality.** The message a one-time key signs reads no answer of class ODIG, RAND or MDIG: two hash
functions that agree on every other input give the same message. -/
theorem layerMessage_local (G : Gen) (hash hash' : Hash) (sk : SecretKey) (i q : ℕ)
    (h : ∀ x, StructTag (tagOf x) → hash x = hash' x) :
    layerMessage G hash sk i q = layerMessage G hash' sk i q :=
  (eval_congr hash hash' _ fun x hx => h x (tags_layerMessageProg G sk i q hash x hx)).1

end Locality

/-! ### Recording does not change the honest values -/

section Recording

variable (hash : Hash)

theorem eval_walk_succ (w0 c p : ℕ) (v : BitVec 129) (n : ℕ) :
    eval hash (walk w0 c p v (n + 1)) =
      eval hash (walk w0 c (p + 1) (T129 (hash (stepQuery w0 c p v))) n) := by
  simp only [walk]; rw [eval_ask_bind]

theorem eval_walk_add (w0 c : ℕ) (n k : ℕ) : ∀ (p : ℕ) (v : BitVec 129),
    eval hash (walk w0 c p v (n + k)) = eval hash (walk w0 c (p + n) (eval hash (walk w0 c p v n)) k) := by
  induction n with
  | zero => intro p v; simp [walk]
  | succ n ih =>
    intro p v
    rw [show n + 1 + k = (n + k) + 1 by omega, eval_walk_succ, ih, eval_walk_succ,
      show p + 1 + n = p + (n + 1) by omega]

theorem chain_fst (ws wc c : ℕ) (sk : SecretKey) (w x : ℕ) (hx : x ≤ w - 1) :
    (eval hash (chain ws wc c sk w (some x))).1 = (eval hash (chain ws wc c sk w none)).1 := by
  simp only [chain, eval_bind, eval_pure]
  have := eval_walk_add hash wc c (w - 1 - x) x 0 (eval hash (chainStart ws c sk))
  rw [Nat.zero_add, show w - 1 - x + x = w - 1 by omega] at this
  rw [← this]

theorem groupChain_fst (wg : ℕ) (v : BitVec 129) (w2 b : ℕ) (hb : b ≤ w2 - 1) :
    (eval hash (groupChain wg v w2 (some b))).1 = (eval hash (groupChain wg v w2 none)).1 := by
  simp only [groupChain, eval_bind, eval_pure]
  have := eval_walk_add hash wg 0 (w2 - 1 - b) b 0 v
  rw [Nat.zero_add, show w2 - 1 - b + b = w2 - 1 by omega] at this
  rw [← this]

/-- Digits that a key can record: digit `c` at most `w_c - 1`. -/
def DigitsOk (L : LayerP) (x : List ℕ) : Prop := ∀ c < L.l, x.getD c 0 ≤ L.radix c - 1

theorem otsKey_fst (L : LayerP) (sk : SecretKey) (i q : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    (eval hash (otsKey L sk i q (some x))).1 = (eval hash (otsKey L sk i q none)).1 := by
  simp only [otsKey, eval_bind, eval_pure, eval_mapM, List.map_map]
  congr 4
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp, Option.map_some, Option.map_none]
  exact chain_fst hash _ _ _ _ _ _ (hx c (List.mem_range.mp hc))

/-- A codeword entry that a group can record: chain distances at most `w - 1`, group distance at most
`w2 - 1`. -/
def GwOk (ch : Cover.Params) : Option GroupW → Prop
  | some (.revealed a) => ∀ c < ch.s, a.getD c 0 ≤ ch.w - 1
  | some (.hidden b) => b ≤ ch.w2 - 1
  | none => True

theorem group_fst (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (gw : Option GroupW)
    (h : GwOk ch gw) :
    (eval hash (group ch sk idx gc g gw)).1 = (eval hash (group ch sk idx gc g none)).1 := by
  have hcs : ((List.range ch.s).map fun c => (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk
      ch.w ((GroupW.revealedDist gw).map fun a => a.getD c 0))).1) =
      ((List.range ch.s).map fun c => (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk
      ch.w none)).1) := by
    apply List.map_congr_left
    intro c hc
    rcases gw with _ | (a | b)
    · rfl
    · exact chain_fst hash _ _ _ _ _ _ (h c (List.mem_range.mp hc))
    · rfl
  simp only [group, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def]
  rw [hcs]
  rcases gw with _ | (a | b)
  · rfl
  · rfl
  · exact groupChain_fst hash _ _ _ _ h

/-- A codeword whose entries a child can record. -/
def WordOk (ch : Cover.Params) (word : List GroupW) : Prop := ∀ g, GwOk ch (some (word.getD g default))

theorem childKey_fst (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) (word : List GroupW)
    (h : WordOk ch word) :
    (eval hash (childKey ch sk idx gc (some word))).1 = (eval hash (childKey ch sk idx gc none)).1 := by
  simp only [childKey, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def]
  congr 4
  apply List.map_congr_left
  intro g _
  exact group_fst hash _ _ _ _ _ _ (h g)

theorem tree_fst (leaf leaf' : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel sel' : ℕ) (hl : ∀ y < 2 ^ h, (eval hash (leaf y)).1 = (eval hash (leaf' y)).1) :
    (eval hash (tree leaf h word sel)).1 = (eval hash (tree leaf' h word sel')).1 := by
  simp only [tree, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def]
  have : ((List.range (2 ^ h)).map fun y => (eval hash (leaf y)).1) =
      ((List.range (2 ^ h)).map fun y => (eval hash (leaf' y)).1) :=
    List.map_congr_left fun y hy => hl y (List.mem_range.mp hy)
  rw [this]

theorem otsTree_fst (L : LayerP) (sk : SecretKey) (i tau sel : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    (eval hash (otsTree L sk i tau sel (some x))).1 = (eval hash (otsTree L sk i tau 0 none)).1 := by
  unfold otsTree
  apply tree_fst
  intro y _
  simp only [ite_self]
  split
  · exact otsKey_fst hash _ _ _ _ _ hx
  · rfl

theorem forestTree_fst (G : Gen) (sk : SecretKey) (idx t sel : ℕ) (word : Option (List GroupW))
    (hw : ∀ w ∈ word, WordOk G.child w) :
    (eval hash (forestTree G sk idx t sel word)).1 = (eval hash (forestTree G sk idx t 0 none)).1 := by
  unfold forestTree
  apply tree_fst
  intro y _
  simp only [ite_self]
  split
  · rcases word with _ | w
    · rfl
    · exact childKey_fst hash _ _ _ _ _ (hw w rfl)
  · rfl

theorem forest_fst (G : Gen) (sk : SecretKey) (idx : ℕ) (sels : List ℕ) (words : List (List GroupW))
    (hw : ∀ t, WordOk G.child (words.getD t [])) :
    (eval hash (forest G sk idx sels (some words))).1 = (eval hash (forest G sk idx [] none)).1 := by
  simp only [forest, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def]
  congr 4
  apply List.map_congr_left
  intro t _
  rw [forestTree_fst hash _ _ _ _ _ _ (by
    intro w hw'; simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hw'
    subst hw'; exact hw t)]
  rfl

end Recording

end ShrincsGolfCandidate.BigRung.Spec
