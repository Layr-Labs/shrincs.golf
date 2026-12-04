/-
SPEC-B: compressions of the three programs (`big/SPEC.md` 11), under every hash function.

Generic part: the exact block count of every building block (`blocks_walk`, `blocks_chain`, `blocks_otsKey`,
`blocks_tree`, `blocks_group`, `blocks_childKey`, `blocks_forest`), as closed expressions of the parameters
(`keyB`, `treeB`, `grpB`, `childB`, `forestB`); the signer's layers cost their trees plus their search tries;
the verifier's cost per forest tree and per layer is bounded on every input (`blocks_verify_le`).
Frozen part: `SpecCounts` of the skeleton (`spec_counts`), the numerals being the skeleton's.
-/
import ShrincsGolfCandidate.BigRung.Spec.Searches
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-! ### Closed expressions -/

/-- Blocks of a packed input of `n` values. -/
def packB (n : ℕ) : ℕ := blocksFor (8 + 16 * n + (n + 7) / 8)
/-- Blocks of the FROOT input of `n` roots. -/
def rootsB (n : ℕ) : ℕ := blocksFor (8 + 16 * n)
/-- Node calls of `n` levels above `len` nodes. -/
def nodesCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, len => len / 2 + nodesCount n (len / 2)
/-- Blocks of one one-time key. -/
def keyB (L : LayerP) : ℕ := ((List.range L.l).map fun c => 1 + (L.radix c - 1)).sum + packB L.l
/-- Blocks of one hypertree tree. -/
def treeB (L : LayerP) : ℕ := 2 ^ L.h * keyB L + nodesCount L.h (2 ^ L.h)
/-- Blocks of one group of a child. -/
def grpB (ch : Cover.Params) : ℕ := ch.s * (1 + (ch.w - 1)) + packB ch.s + (ch.w2 - 1)
/-- Blocks of one child. -/
def childB (ch : Cover.Params) : ℕ := ch.k * grpB ch + packB ch.k
/-- Blocks of one forest tree. -/
def ftreeB (G : Gen) : ℕ := 2 ^ G.a * childB G.child + nodesCount G.a (2 ^ G.a)
/-- Blocks of the forest of an instance. -/
def forestB (G : Gen) : ℕ := G.kt * ftreeB G + rootsB G.kt

/-! ### Building blocks -/

section Building

variable (hash : Hash)

theorem blocks_ask_bind {α : Type} (q : Query) (k : BitVec 256 → Prog α) :
    blocks hash (ask q >>= k) = q.blocks + blocks hash (k (hash q)) := by
  simp [blocks]

theorem blocks_ask_pure {α : Type} (q : Query) (f : BitVec 256 → α) :
    blocks hash (ask q >>= fun a => pure (f a)) = q.blocks := by
  rw [blocks_ask_bind]; simp

theorem blocks_bind_le {α β : Type} {p : Prog α} {k : α → Prog β} {b : ℕ}
    (hk : ∀ x, blocks hash (k x) ≤ b) : blocks hash (p >>= k) ≤ blocks hash p + b := by
  rw [blocks_bind]; exact Nat.add_le_add_left (hk _) _

theorem blocksFor_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ blocksFor n := by unfold blocksFor; omega

theorem packQuery_blocks (w0 : ℕ) (vs : List (BitVec 129)) :
    (packQuery w0 vs).blocks = packB vs.length := by
  unfold packQuery packB leQuery Query.blocks
  have := blocksFor_pos (8 + 16 * vs.length + (vs.length + 7) / 8) (by omega)
  simp only; omega

theorem rootsQuery_blocks (w0 : ℕ) (rs : List (BitVec 128)) :
    (rootsQuery w0 rs).blocks = rootsB rs.length := by
  unfold rootsQuery rootsB leQuery Query.blocks
  have := blocksFor_pos (8 + 16 * rs.length) (by omega)
  simp only; omega

theorem blocks_walk (w0 c : ℕ) : ∀ (p : ℕ) (v : BitVec 129) (n : ℕ), blocks hash (walk w0 c p v n) = n := by
  intro p v n
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    simp only [walk]; rw [blocks_ask_bind, ih]
    show 0 + 1 + n = n + 1; omega

theorem blocks_chainStart (w0 c : ℕ) (sk : SecretKey) : blocks hash (chainStart w0 c sk) = 1 := by
  unfold chainStart; rw [blocks_ask_pure]; rfl

theorem blocks_chain (ws wc c : ℕ) (sk : SecretKey) (w : ℕ) (x : Option ℕ) (hx : ∀ y ∈ x, y ≤ w - 1) :
    blocks hash (chain ws wc c sk w x) = 1 + (w - 1) := by
  unfold chain
  rw [blocks_bind, blocks_chainStart]
  rcases x with _ | y
  · simp only; rw [blocks_bind, blocks_walk]; simp
  · simp only; rw [blocks_bind, blocks_walk, blocks_bind, blocks_walk]
    have := hx y rfl
    simp; omega

theorem blocks_groupChain (wg : ℕ) (v : BitVec 129) (w2 : ℕ) (b : Option ℕ) (hb : ∀ y ∈ b, y ≤ w2 - 1) :
    blocks hash (groupChain wg v w2 b) = w2 - 1 := by
  unfold groupChain
  rcases b with _ | y
  · simp only; rw [blocks_bind, blocks_walk]; simp
  · simp only; rw [blocks_bind, blocks_walk, blocks_bind, blocks_walk]
    have := hb y rfl
    simp; omega

theorem sum_map_congr_range {f g : ℕ → ℕ} (n : ℕ) (h : ∀ c < n, f c = g c) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  rw [List.map_congr_left fun c hc => h c (List.mem_range.mp hc)]

theorem blocks_otsKey (L : LayerP) (sk : SecretKey) (i q : ℕ) (digits : Option (List ℕ))
    (hd : ∀ x ∈ digits, DigitsOk L x) : blocks hash (otsKey L sk i q digits) = keyB L := by
  unfold otsKey keyB
  rw [blocks_bind, blocks_mapM, blocks_ask_pure, packQuery_blocks]
  simp only [eval_mapM, List.length_map, List.length_range]
  congr 1
  apply sum_map_congr_range
  intro c hc
  apply blocks_chain
  intro y hy
  rcases digits with _ | x
  · simp at hy
  · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hd x rfl c hc

theorem eval_levelUp_length (word : ℕ → ℕ) (level : List (BitVec 128)) :
    (eval hash (levelUp word level)).length = level.length / 2 := by
  simp [levelUp]

theorem blocks_levelUp (word : ℕ → ℕ) (level : List (BitVec 128)) :
    blocks hash (levelUp word level) = level.length / 2 := by
  unfold levelUp
  rw [blocks_mapM]
  rw [sum_map_congr_range (g := fun _ => 1) _ fun y _ => by rw [blocks_ask_pure]; rfl]
  simp

theorem blocks_climbAll (word : ℕ → ℕ → ℕ) : ∀ (e n : ℕ) (level : List (BitVec 128)),
    blocks hash (climbAll word e n level) = nodesCount n level.length := by
  intro e n
  induction n generalizing e with
  | zero => intro level; rfl
  | succ n ih =>
    intro level
    simp only [climbAll]
    rw [blocks_bind, blocks_levelUp, blocks_bind, ih, eval_levelUp_length]
    simp [nodesCount]

theorem blocks_tree (leaf : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel K : ℕ) (hl : ∀ y < 2 ^ h, blocks hash (leaf y) = K) :
    blocks hash (tree leaf h word sel) = 2 ^ h * K + nodesCount h (2 ^ h) := by
  unfold tree
  rw [blocks_bind, blocks_mapM, blocks_bind, blocks_climbAll]
  simp only [eval_mapM, List.length_map, List.length_range, blocks_pure, Nat.add_zero]
  rw [sum_map_congr_range (g := fun _ => K) _ hl]
  simp

theorem blocks_otsTree (L : LayerP) (sk : SecretKey) (i tau sel : ℕ) (digits : Option (List ℕ))
    (hd : ∀ x ∈ digits, DigitsOk L x) : blocks hash (otsTree L sk i tau sel digits) = treeB L := by
  unfold otsTree treeB
  apply blocks_tree
  intro y _
  apply blocks_otsKey
  intro x hx
  split at hx
  · exact hd x hx
  · simp at hx

theorem blocks_group (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (gw : Option GroupW)
    (h : GwOk ch gw) : blocks hash (group ch sk idx gc g gw) = grpB ch := by
  unfold group grpB
  rw [blocks_bind, blocks_mapM, blocks_ask_bind, packQuery_blocks, blocks_bind]
  simp only [eval_mapM, List.length_map, List.length_range, blocks_pure, Nat.add_zero]
  rw [sum_map_congr_range (g := fun _ => 1 + (ch.w - 1)) _ fun c hc => by
    apply blocks_chain
    intro y hy
    rcases gw with _ | (a | b)
    · simp [GroupW.revealedDist] at hy
    · simp only [GroupW.revealedDist, Option.map_some, Option.mem_def, Option.some.injEq] at hy
      subst hy; exact h c hc
    · simp [GroupW.revealedDist] at hy]
  rw [blocks_groupChain]
  · simp; ring
  · intro y hy
    rcases gw with _ | (a | b)
    · simp [GroupW.hiddenDist] at hy
    · simp [GroupW.hiddenDist] at hy
    · simp only [GroupW.hiddenDist, Option.mem_def, Option.some.injEq] at hy
      subst hy; exact h

theorem blocks_childKey (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) (word : Option (List GroupW))
    (h : ∀ w ∈ word, WordOk ch w) : blocks hash (childKey ch sk idx gc word) = childB ch := by
  unfold childKey childB
  rw [blocks_bind, blocks_mapM, blocks_ask_pure, packQuery_blocks]
  simp only [eval_mapM, List.length_map, List.length_range]
  rw [sum_map_congr_range (g := fun _ => grpB ch) _ fun g _ => by
    apply blocks_group
    rcases word with _ | w
    · trivial
    · exact h w rfl g]
  simp

theorem blocks_forestTree (G : Gen) (sk : SecretKey) (idx t sel : ℕ) (word : Option (List GroupW))
    (h : ∀ w ∈ word, WordOk G.child w) : blocks hash (forestTree G sk idx t sel word) = ftreeB G := by
  unfold forestTree ftreeB
  apply blocks_tree
  intro y _
  apply blocks_childKey
  intro w hw
  split at hw
  · exact h w hw
  · simp at hw

theorem blocks_forest (G : Gen) (sk : SecretKey) (idx : ℕ) (sels : List ℕ)
    (words : Option (List (List GroupW))) (h : ∀ ws ∈ words, ∀ t, WordOk G.child (ws.getD t [])) :
    blocks hash (forest G sk idx sels words) = forestB G := by
  unfold forest forestB
  rw [blocks_bind, blocks_mapM, blocks_ask_pure, rootsQuery_blocks]
  simp only [eval_mapM, List.length_map, List.length_range]
  rw [sum_map_congr_range (g := fun _ => ftreeB G) _ fun t _ => by
    apply blocks_forestTree
    intro w hw
    rcases words with _ | ws
    · simp at hw
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hw
      subst hw; exact h ws rfl t]
  simp

theorem blocks_keygen (G : Gen) (sk : SecretKey) : blocks hash (keygen G sk) = treeB (G.layer (G.d - 1)) := by
  unfold keygen
  rw [blocks_bind, blocks_otsTree _ _ _ _ _ _ _ (by simp)]
  simp

end Building

/-! ### Codec bounds (what the counts and the honest-value lemmas need of the codecs) -/

section Codec

theorem tupleList_bounds (w : ℕ) (r e rho : ℕ) :
    (∀ x ∈ tupleList w r e rho, x ≤ w - 1) ∧ (tupleList w r e rho).sum ≤ e := by
  unfold tupleList
  split
  · rename_i h
    obtain ⟨⟨h1, h2⟩, -⟩ := unrankTuple_spec r w e rho h
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have := h1 i; omega
    · rw [List.sum_ofFn, h2]
  · refine ⟨fun x hx => ?_, by simp⟩
    rw [(List.eq_of_mem_replicate hx)]; exact Nat.zero_le _

theorem tupleList_length (w r e rho : ℕ) : (tupleList w r e rho).length = r := by
  unfold tupleList; split <;> simp

theorem getD_mem_or {α : Type} (l : List α) (c : ℕ) (d : α) : l.getD c d ∈ l ∨ l.getD c d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[c]? with _ | x
  · simp
  · left; simp only [Option.getD_some]; exact List.mem_of_getElem? h

theorem sum_getD_le (l : List ℕ) : ∀ n, ((List.range n).map fun c => l.getD c 0).sum ≤ l.sum := by
  induction l with
  | nil => intro n; simp
  | cons x xs ih =>
    intro n
    rcases n with _ | n
    · simp
    · rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons, List.getD_cons_zero,
        List.getD_cons_succ]
      have := ih n; omega

theorem unrankSubset_length (k : ℕ) : ∀ (m rho : ℕ), (unrankSubset k m rho).length = m := by
  intro m
  induction m with
  | zero => intro rho; rfl
  | succ m ih =>
    intro rho
    simp only [unrankSubset, List.length_reverse] at ih ⊢
    simp [unrankSubsetAux, ih]

/-- Verifier cost of one codeword entry: the steps it walks, plus FGRP and the whole group chain for a
revealed group. -/
def gcost (ch : Cover.Params) : GroupW → ℕ
  | .revealed a => ((List.range ch.s).map fun c => a.getD c 0).sum + packB ch.s + (ch.w2 - 1)
  | .hidden b => b

theorem headD_add_tail_sum (bs : List ℕ) : bs.headD 0 + bs.tail.sum = bs.sum := by
  cases bs <;> simp

theorem go_cost (G : Gen) (hA : ℕ) : ∀ (fuel : ℕ) (rv : List ℕ) (as : List (List ℕ)) (bs : List ℕ),
    (∀ a ∈ as, ((List.range G.child.s).map fun c => a.getD c 0).sum ≤ hA) →
    ((Gen.unrankCodeword.go G fuel rv as bs).map (gcost G.child)).sum ≤
      as.length * (hA + packB G.child.s + (G.child.w2 - 1)) + bs.sum := by
  intro fuel
  induction fuel with
  | zero => intro rv as bs _; simp [Gen.unrankCodeword.go]
  | succ fuel ih =>
    intro rv as bs ha
    simp only [Gen.unrankCodeword.go]
    split
    · rename_i r rv' a0 as'
      split
      · have h1 := ih rv' as' bs fun a ha' => ha a (List.mem_cons_of_mem _ ha')
        have h2 := ha a0 (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, gcost, List.length_cons]
        nlinarith
      · have h1 := ih (r :: rv') (a0 :: as') bs.tail ha
        simp only [List.map_cons, List.sum_cons, gcost]
        have := headD_add_tail_sum bs
        omega
    · have h1 := ih rv as bs.tail ha
      simp only [List.map_cons, List.sum_cons, gcost]
      have := headD_add_tail_sum bs
      omega

/-- On every rank, the verifier's walking cost of a codeword is at most `m (d_g + FGRP + w2 - 1) + d_h`. -/
theorem unrankCodeword_cost (G : Gen) (rho : ℕ) :
    ((G.unrankCodeword rho).map (gcost G.child)).sum ≤
      G.m * (G.child.dg + packB G.child.s + (G.child.w2 - 1)) + G.child.dh := by
  unfold Gen.unrankCodeword
  have := go_cost G G.child.dg G.child.k (unrankSubset G.child.k G.m (rho % G.nsets))
    ((List.range (unrankSubset G.child.k G.m (rho % G.nsets)).length).map
      fun u => tupleList G.child.w G.child.s G.child.dg (rho / G.nsets / G.nh / G.ng ^ u % G.ng))
    (tupleList G.child.w2 G.child.j G.child.dh (rho / G.nsets % G.nh)) (by
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨u, _, rfl⟩ := ha
    exact (sum_getD_le _ _).trans (tupleList_bounds _ _ _ _).2)
  refine this.trans ?_
  simp only [List.length_map, List.length_range, unrankSubset_length]
  have := (tupleList_bounds G.child.w2 G.child.j G.child.dh (rho / G.nsets % G.nh)).2
  omega

theorem go_mem (G : Gen) : ∀ (fuel : ℕ) (rv : List ℕ) (as : List (List ℕ)) (bs : List ℕ),
    ∀ e ∈ Gen.unrankCodeword.go G fuel rv as bs,
      (∃ a ∈ as, e = .revealed a) ∨ (∃ b, e = .hidden b ∧ (b ∈ bs ∨ b = 0)) := by
  intro fuel
  induction fuel with
  | zero => intro rv as bs e he; simp [Gen.unrankCodeword.go] at he
  | succ fuel ih =>
    intro rv as bs e he
    have hhd : bs.headD 0 ∈ bs ∨ bs.headD 0 = 0 := by cases bs <;> simp
    have htl : ∀ b, b ∈ bs.tail ∨ b = 0 → b ∈ bs ∨ b = 0 := by
      intro b hb; rcases hb with hb | hb
      · exact Or.inl (List.mem_of_mem_tail hb)
      · exact Or.inr hb
    simp only [Gen.unrankCodeword.go] at he
    split at he
    · rename_i r rv' a0 as'
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl ⟨a0, List.mem_cons_self .., rfl⟩
        · rcases ih rv' as' bs e he with ⟨a, ha, rfl⟩ | h
          · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, rfl⟩
          · exact Or.inr h
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr ⟨_, rfl, hhd⟩
        · rcases ih _ _ bs.tail e he with h | ⟨b, rfl, hb⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, rfl, htl b hb⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨_, rfl, hhd⟩
      · rcases ih _ _ bs.tail e he with h | ⟨b, rfl, hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, rfl, htl b hb⟩

/-- Every codeword the signer unranks can be recorded by a child (distances in range). -/
theorem unrankCodeword_ok (G : Gen) (rho : ℕ) : WordOk G.child (G.unrankCodeword rho) := by
  intro g
  generalize he : (G.unrankCodeword rho).getD g default = e
  rcases getD_mem_or (G.unrankCodeword rho) g default with h | h
  · rw [he] at h
    have h' : e ∈ Gen.unrankCodeword.go G G.child.k (unrankSubset G.child.k G.m (rho % G.nsets))
        ((List.range (unrankSubset G.child.k G.m (rho % G.nsets)).length).map
          fun u => tupleList G.child.w G.child.s G.child.dg (rho / G.nsets / G.nh / G.ng ^ u % G.ng))
        (tupleList G.child.w2 G.child.j G.child.dh (rho / G.nsets % G.nh)) := h
    rcases go_mem G _ _ _ _ e h' with ⟨a, ha, rfl⟩ | ⟨b, rfl, hb⟩
    · simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨u, _, rfl⟩ := ha
      intro c _
      rcases getD_mem_or (tupleList G.child.w G.child.s G.child.dg
        (rho / G.nsets / G.nh / G.ng ^ u % G.ng)) c 0 with h' | h'
      · exact (tupleList_bounds _ _ _ _).1 _ h'
      · rw [h']; exact Nat.zero_le _
    · rcases hb with hb | hb
      · exact (tupleList_bounds _ _ _ _).1 _ hb
      · show b ≤ _; rw [hb]; exact Nat.zero_le _
  · rw [he] at h; subst h
    intro c _
    show ([] : List ℕ).getD c 0 ≤ _
    simp

theorem wordOk_nil (ch : Cover.Params) : WordOk ch [] := by
  intro g c _
  show ([] : List ℕ).getD c 0 ≤ _
  simp

theorem decodeDigits_sum (L : LayerP) (a : BitVec 256) (x : List ℕ) (h : decodeDigits L a = some x) :
    x.sum = L.V := by
  unfold decodeDigits at h
  simp only at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; subst h; exact hc.2.2
  · simp at h

theorem decodeDigits_mem (L : LayerP) (a : BitVec 256) (x : List ℕ) (h : decodeDigits L a = some x) :
    ∀ y ∈ x, ∃ r ∈ L.radices, 0 < r → y < r := by
  have hd : ∀ (rs : List ℕ) (n : ℕ), ∀ y ∈ (digitsOfRadices rs n).1, ∃ r ∈ rs, 0 < r → y < r := by
    intro rs
    induction rs with
    | nil => intro n y hy; simp [digitsOfRadices] at hy
    | cons r rs ih =>
      intro n y hy
      simp only [digitsOfRadices, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨r, List.mem_cons_self .., fun hr => Nat.mod_lt _ hr⟩
      · obtain ⟨r', hr', h'⟩ := ih _ y hy
        exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩
  unfold decodeDigits at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨r, hr, h'⟩ := hd _ _ y hy
      exact ⟨r, List.mem_of_mem_take hr, h'⟩
    · obtain ⟨r, hr, h'⟩ := hd _ _ y hy
      exact ⟨r, List.mem_of_mem_drop hr, h'⟩
  · simp at h

/-- A layer with one radix `r > 0` on every chain records any decoded digit vector. -/
theorem decodeDigits_ok (L : LayerP) (r : ℕ) (hr : 0 < r) (hL : ∀ x ∈ L.radices, x = r)
    (a : BitVec 256) (x : List ℕ) (h : decodeDigits L a = some x) : DigitsOk L x := by
  intro c hc
  have hrc : L.radix c = r := by
    unfold LayerP.radix; rw [List.getD_eq_getElem (hn := hc)]; exact hL _ (List.getElem_mem _)
  rw [hrc]
  rcases getD_mem_or x c 0 with h' | h'
  · obtain ⟨r', hr', hlt⟩ := decodeDigits_mem L a x h _ h'
    rw [hL r' hr'] at hlt
    have := hlt hr; omega
  · rw [h']; exact Nat.zero_le _

end Codec

/-! ### Signing: layers -/

section SignLayers

theorem Gen.off_zero (G : Gen) : G.off 0 = 0 := by simp [Gen.off]

theorem Gen.off_succ (G : Gen) (i : ℕ) (hi : i < G.d) : G.off (i + 1) = G.off i + (G.layer i).h := by
  unfold Gen.off Gen.layer
  rw [List.take_add_one, List.map_append, List.sum_append]
  simp [List.getElem?_eq_getElem (show i < G.layers.length from hi), List.getD_eq_getElem?_getD]

theorem layerMessage_zero (G : Gen) (hash : Hash) (sk : SecretKey) (q : ℕ) :
    layerMessage G hash sk 0 q = (eval hash (forest G sk q [] none)).1 := by
  simp [layerMessage, layerMessageProg]

theorem layerMessage_succ (G : Gen) (hash : Hash) (sk : SecretKey) (i q : ℕ) :
    layerMessage G hash sk (i + 1) q = (eval hash (otsTree (G.layer i) sk i q 0 none)).1 := by
  simp [layerMessage, layerMessageProg]

/-- Compressions of the layer-digest search of layer `j` on the path of `idx`, with the honest message. -/
def layerSearchBlocks (G : Gen) (hash : Hash) (sk : SecretKey) (idx j : ℕ) : ℕ :=
  blocks hash (search (layerInput j (idx / 2 ^ G.off j) (layerMessage G hash sk j (idx / 2 ^ G.off j)))
    (decodeDigits (G.layer j)) 0 (2 ^ (G.layer j).ctrBits))

theorem blocks_match_pure {α β : Type} (o : Option α) (f : α → β) :
    ∀ hash : Hash, blocks hash (match o with | none => (pure none : Prog (Option β)) | some r => pure (some (f r))) = 0 := by
  intro hash; cases o <;> rfl

theorem blocks_layersSign (G : Gen) (hash : Hash) (sk : SecretKey) (idx : ℕ)
    (hdig : ∀ j a x, j < G.d → decodeDigits (G.layer j) a = some x → DigitsOk (G.layer j) x) :
    ∀ (fuel i : ℕ), i + fuel ≤ G.d →
      blocks hash (layersSign G sk idx i (layerMessage G hash sk i (idx / 2 ^ G.off i)) fuel) ≤
        ((List.range fuel).map fun k => treeB (G.layer (i + k)) + layerSearchBlocks G hash sk idx (i + k)).sum := by
  intro fuel
  induction fuel with
  | zero => intro i _; simp [layersSign]
  | succ fuel ih =>
    intro i hi
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Nat.add_zero, Nat.succ_eq_add_one]
    simp only [layersSign]
    rw [blocks_bind]
    rcases search_cases hash (layerInput i (idx / 2 ^ G.off i) (layerMessage G hash sk i (idx / 2 ^ G.off i)))
      (decodeDigits (G.layer i)) (fun _ => rfl) (2 ^ (G.layer i).ctrBits) 0 with
      ⟨h1, _, _⟩ | ⟨k, _, x, h1, h2, _, _⟩
    · rw [h1]
      simp only [blocks_pure]
      unfold layerSearchBlocks
      omega
    · rw [h1]
      simp only
      rw [blocks_bind, blocks_otsTree _ _ _ _ _ _ _ (fun y hy => by
        simp only [Option.mem_def, Option.some.injEq] at hy; subst hy
        exact hdig i _ _ (by omega) h2)]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
        (blocks_bind_le hash (b := 0) fun o => by cases o <;> exact le_refl _) _) _) ?_
      have hroot : (eval hash (otsTree (G.layer i) sk i (idx / 2 ^ G.off i / 2 ^ (G.layer i).h)
          (idx / 2 ^ G.off i % 2 ^ (G.layer i).h) (some x))).1 =
          layerMessage G hash sk (i + 1) (idx / 2 ^ G.off (i + 1)) := by
        rw [otsTree_fst _ _ _ _ _ _ _ (hdig i _ _ (by omega) h2), layerMessage_succ,
          G.off_succ i (by omega), pow_add, Nat.div_div_eq_div_mul]
      rw [hroot]
      have := ih (i + 1) (by omega)
      simp only [show ∀ k, i + 1 + k = i + (k + 1) from fun k => by omega] at this
      unfold layerSearchBlocks at this ⊢
      omega

end SignLayers

/-! ### Verification -/

section Verify

variable (hash : Hash)

theorem blocks_climb (nw : ℕ → ℕ → ℕ) (pos : ℕ) (path : List (BitVec 128)) :
    ∀ (e : ℕ) (node : BitVec 128) (n : ℕ), blocks hash (climb nw pos path e node n) = n := by
  intro e node n
  induction n generalizing e node with
  | zero => rfl
  | succ n ih =>
    simp only [climb]; rw [blocks_ask_bind, ih]
    split <;> (show 0 + 1 + n = n + 1; omega)

theorem groupsFromSig_spec (ch : Cover.Params) (idx gc : ℕ) : ∀ (word : List GroupW) (g : ℕ)
    (vals : List (BitVec 129)),
    blocks hash (groupsFromSig ch idx gc g word vals) = (word.map (gcost ch)).sum ∧
      (eval hash (groupsFromSig ch idx gc g word vals)).length = word.length := by
  intro word
  induction word with
  | nil => intro g vals; simp [groupsFromSig]
  | cons e rest ih =>
    intro g vals
    cases e with
    | revealed a =>
      simp only [groupsFromSig]
      rw [blocks_bind, blocks_mapM, blocks_ask_bind, packQuery_blocks, blocks_bind, blocks_walk,
        blocks_bind, (ih _ _).1]
      simp only [eval_bind, eval_pure, eval_mapM, List.length_map, List.length_range, blocks_pure,
        List.length_cons, List.map_cons, List.sum_cons, gcost, (ih _ _).2, blocks_walk]
      refine ⟨?_, trivial⟩
      omega
    | hidden b =>
      simp only [groupsFromSig]
      rw [blocks_bind, blocks_walk, blocks_bind, (ih _ _).1]
      simp only [eval_bind, eval_pure, blocks_pure, List.length_cons, List.map_cons, List.sum_cons,
        gcost, (ih _ _).2]
      refine ⟨?_, trivial⟩
      omega

theorem go_length (G : Gen) : ∀ (fuel : ℕ) (rv : List ℕ) (as : List (List ℕ)) (bs : List ℕ),
    (Gen.unrankCodeword.go G fuel rv as bs).length = fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro rv as bs
    simp only [Gen.unrankCodeword.go]
    split
    · split <;> simp [ih]
    · simp [ih]

theorem unrankCodeword_length (G : Gen) (rho : ℕ) : (G.unrankCodeword rho).length = G.child.k :=
  go_length G _ _ _ _

/-- Verifier cost of one forest tree (every input). -/
def vtreeB (G : Gen) : ℕ :=
  G.m * (G.child.dg + packB G.child.s + (G.child.w2 - 1)) + G.child.dh + packB G.child.k + G.a

theorem blocks_verifyTree (G : Gen) (idx t c rho : ℕ) (part : List (BitVec 129) × List (BitVec 128)) :
    blocks hash (verifyTree G idx t c (G.unrankCodeword rho) part) ≤ vtreeB G := by
  unfold verifyTree childFromSig vtreeB
  simp only [bind_assoc, pure_bind]
  rw [blocks_bind, (groupsFromSig_spec hash _ _ _ _ _ _).1, blocks_ask_bind, packQuery_blocks,
    (groupsFromSig_spec hash _ _ _ _ _ _).2, unrankCodeword_length, blocks_climb]
  have := unrankCodeword_cost G rho
  omega

/-- Verifier cost of one layer. -/
def vlayerB (L : LayerP) : ℕ := 1 + L.V + packB L.l + L.h

theorem blocks_verifyLayers (G : Gen) (idx : ℕ) (p : SigParts) :
    ∀ (fuel i : ℕ) (M : BitVec 128), blocks hash (verifyLayers G idx p i M fuel) ≤
      ((List.range fuel).map fun k => vlayerB (G.layer (i + k))).sum := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [verifyLayers]
  | succ fuel ih =>
    intro i M
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Nat.add_zero, Nat.succ_eq_add_one]
    simp only [verifyLayers]
    rw [blocks_ask_bind]
    have h1 : (layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0)).blocks = 1 := rfl
    rw [h1]
    rcases hd : decodeDigits (G.layer i) (hash (layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0))) with
      _ | x
    · simp only [blocks_pure]; unfold vlayerB; omega
    · simp only
      rw [blocks_bind, blocks_mapM, blocks_ask_bind, packQuery_blocks]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (blocks_bind_le hash fun M => by
          simpa only [show ∀ k, i + 1 + k = i + (k + 1) from fun k => by omega] using ih (i + 1) M) _) _) _) ?_
      simp only [eval_mapM, List.length_map, List.length_range, blocks_walk, blocks_climb]
      have hs := (sum_getD_le x (G.layer i).l)
      rw [decodeDigits_sum _ _ _ hd] at hs
      unfold vlayerB
      omega

/-- Verifier bound of a parameter set. -/
def verifyB (G : Gen) : ℕ :=
  1 + G.kt * vtreeB G + rootsB G.kt + ((List.range G.d).map fun i => vlayerB (G.layer i)).sum

theorem blocks_verify (G : Gen) (msg : Message) (pk : BitVec 128) (sig : Bytes G.S) :
    blocks hash (verify G msg pk sig) ≤ verifyB G := by
  unfold verify
  split
  · simp
  · rename_i p _
    rw [blocks_ask_bind]
    have h1 : (digestInput p.R msg p.dctr).blocks = 1 := rfl
    rw [h1]
    split
    · simp only [blocks_pure]; unfold verifyB; omega
    · rename_i f _
      rw [blocks_bind, blocks_mapM, blocks_ask_bind, rootsQuery_blocks]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (blocks_bind_le hash (b := 0) fun o => by cases o <;> exact le_refl _) _) _) _) ?_
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (blocks_verifyLayers hash G f.idx p G.d 0 _) _) _) _) _) ?_
      have hT : ((List.range G.kt).map fun t => blocks hash (verifyTree G f.idx t (f.cs.getD t 0)
          (G.unrankCodeword (f.ranks.getD t 0)) (p.fparts.getD t ([], [])))).sum ≤
          ((List.range G.kt).map fun _ => vtreeB G).sum :=
        List.sum_le_sum fun t _ => blocks_verifyTree hash G _ _ _ _ _
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range] at hT
      simp only [eval_mapM, List.length_map, List.length_range, Nat.zero_add]
      unfold verifyB
      omega

end Verify

/-! ### The frozen set: `SpecCounts` -/

section Frozen

open Skeleton (SpecCounts traceBlocks queryTrace KEYGEN_BLOCKS SIGN_FIXED_BLOCKS VERIFY_BLOCKS signTries
  tries acceptedCounter pathKey digestIndex cutoff searchInput randomizer)

/-- The skeleton's numerals from the closed expressions. -/
theorem frozen_numbers :
    treeB (frozen.layer 3) = KEYGEN_BLOCKS ∧
      2 + forestB frozen + ((List.range 4).map fun i => treeB (frozen.layer i)).sum = SIGN_FIXED_BLOCKS ∧
      verifyB frozen = VERIFY_BLOCKS := by
  decide

theorem traceBlocks_queryTrace {α : Type} (hash : Hash) (P : Prog α) :
    traceBlocks (queryTrace hash P) = blocks hash P := rfl

theorem frozen_digitsOk (j : ℕ) (a : BitVec 256) (x : List ℕ) (hj : j < frozen.d)
    (h : decodeDigits (frozen.layer j) a = some x) : DigitsOk (frozen.layer j) x := by
  have hl := frozen_layer ⟨j, hj⟩
  simp only at hl
  rw [hl] at h ⊢
  exact decodeDigits_ok _ _ (frozen_layer_ok ⟨j, hj⟩).1 (fun y hy => List.eq_of_mem_replicate hy) a x h

theorem layerSearchBlocks_frozen (hash : Hash) (sk : SecretKey) (d : BitVec 256) (j : ℕ)
    (hj : j < Skeleton.LAYERS) :
    layerSearchBlocks frozen hash sk (digestIndex d).toNat j =
      tries hash sk (.inr (pathKey (digestIndex d) ⟨j, hj⟩)) := by
  set i : Fin Skeleton.LAYERS := ⟨j, hj⟩
  show layerSearchBlocks frozen hash sk (digestIndex d).toNat i = _
  rw [← (search_skeleton hash sk (.inr (pathKey (digestIndex d) i)) (decodeDigits (frozen.layer i))
    (frozen_decode_isSome i)).1]
  unfold layerSearchBlocks
  have hc : 2 ^ (frozen.layer i).ctrBits = cutoff (.inr (pathKey (digestIndex d) i)) := by
    rw [frozen_layer]
    exact (Skeleton.layer_cutoff_eq i).symm
  rw [hc, frozen_off]
  rfl

theorem sign_blocks (hash : Hash) (sk : SecretKey) (msg : Message) :
    blocks hash (sign frozen sk msg) ≤ SIGN_FIXED_BLOCKS + signTries hash sk msg := by
  classical
  unfold sign
  rw [blocks_ask_bind]
  have hinp : digestInput (T128 (hash (randQuery sk msg))) msg = searchInput hash sk (.inl msg) := rfl
  have hcut : 2 ^ frozen.dctrBits = cutoff (.inl msg) := rfl
  simp only [hinp, hcut]
  rw [blocks_bind]
  obtain ⟨hT, hN, hS⟩ := search_skeleton hash sk (.inl msg) frozen.parseDigest frozen_parseDigest_isSome
  have hq : (randQuery sk msg).blocks = 2 := rfl
  rw [hq, hT]
  rcases hE : eval hash (search (searchInput hash sk (.inl msg)) frozen.parseDigest 0 (cutoff (.inl msg)))
    with _ | ⟨c, f⟩
  · have hns := hN.mp hE
    have hac : acceptedCounter hash sk (.inl msg) = none := by
      unfold acceptedCounter; rw [dif_neg hns]
    simp only [blocks_pure, Nat.add_zero]
    have ht : tries hash sk (.inl msg) = cutoff (.inl msg) := by unfold tries; rw [hac]
    have hst : signTries hash sk msg = Skeleton.DIGEST_CUTOFF := by unfold signTries; rw [hac]
    rw [ht, hst]
    have : 2 ≤ SIGN_FIXED_BLOCKS := by decide
    simp only [cutoff]
    omega
  · obtain ⟨hac, hf⟩ := hS c f hE
    simp only
    have hw : ∀ ws ∈ some (f.ranks.map frozen.unrankCodeword), ∀ t, WordOk frozen.child (ws.getD t []) := by
      intro ws hws t
      simp only [Option.mem_def, Option.some.injEq] at hws
      subst hws
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases f.ranks[t]? with _ | r
      · exact wordOk_nil _
      · exact unrankCodeword_ok _ _
    rw [blocks_bind, blocks_forest _ _ _ _ _ _ hw]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (blocks_bind_le hash (b := 0) fun o => by cases o <;> exact le_refl _) _) _) _) ?_
    have hM0 : (eval hash (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).1 =
        layerMessage frozen hash sk 0 (f.idx / 2 ^ frozen.off 0) := by
      rw [forest_fst _ _ _ _ _ _ (fun t => hw _ rfl t), layerMessage_zero, Gen.off_zero, pow_zero,
        Nat.div_one]
    rw [hM0]
    have hL := blocks_layersSign frozen hash sk f.idx (fun j a x hj h => frozen_digitsOk j a x hj h)
      frozen.d 0 (by simp)
    simp only [Nat.zero_add] at hL
    have hidx := frozen_parseDigest_idx _ f hf
    have hsum : ((List.range frozen.d).map fun k => treeB (frozen.layer k) +
        layerSearchBlocks frozen hash sk f.idx k).sum =
        ((List.range 4).map fun i => treeB (frozen.layer i)).sum +
          ∑ i : Fin Skeleton.LAYERS,
            tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) i)) := by
      rw [hidx]
      simp only [show frozen.d = 4 from rfl, List.range_succ, List.range_zero, List.nil_append,
        List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
        Fin.sum_univ_four]
      rw [layerSearchBlocks_frozen _ _ _ 0 (by decide), layerSearchBlocks_frozen _ _ _ 1 (by decide),
        layerSearchBlocks_frozen _ _ _ 2 (by decide), layerSearchBlocks_frozen _ _ _ 3 (by decide)]
      have e0 : tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) ⟨0, by decide⟩)) =
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) 0)) := rfl
      have e1 : tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) ⟨1, by decide⟩)) =
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) 1)) := rfl
      have e2 : tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) ⟨2, by decide⟩)) =
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) 2)) := rfl
      have e3 : tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) ⟨3, by decide⟩)) =
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) 3)) := rfl
      omega
    have hnum := frozen_numbers.2.1
    have ht : tries hash sk (.inl msg) = c + 1 := by unfold tries; rw [hac]
    have hst : signTries hash sk msg = (c + 1) + ∑ i : Fin Skeleton.LAYERS,
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) c))) i)) := by
      unfold signTries; rw [hac]
    rw [ht, hst]
    omega

/-- **`SpecCounts`** for the real programs: key generation 385,023 blocks, signing 3,423,740 plus one
per search try, verification at most 2,185 on every input, under every hash function. -/
theorem spec_counts : SpecCounts where
  keygen hash sk := by
    rw [traceBlocks_queryTrace]
    show blocks hash (Skeleton.Spec.keygen sk >>= fun pk => pure (some pk)) ≤ _
    rw [blocks_bind, blocks_pure, Nat.add_zero]
    show blocks hash (keygen frozen sk) ≤ _
    rw [blocks_keygen, ← frozen_numbers.1]
    rfl
  sign hash sk msg := by
    rw [traceBlocks_queryTrace]
    exact sign_blocks hash sk msg
  verify hash input := by
    obtain ⟨msg, pk, sig⟩ := input
    rw [traceBlocks_queryTrace]
    show blocks hash (Skeleton.Spec.verify msg pk sig >>= fun a => pure (if a then some () else none)) ≤ _
    rw [blocks_bind, blocks_pure, Nat.add_zero, ← frozen_numbers.2.2]
    exact blocks_verify hash frozen msg pk sig

end Frozen

end ShrincsGolfCandidate.BigRung.Spec

#print axioms ShrincsGolfCandidate.BigRung.Spec.spec_counts
