import ShrincsGolfCandidate.S2795.RedCircuitSign
import ShrincsGolfCandidate.S2795.RedDiscFts

/-!
# Disclosed sites (`RedDisc.lean`)

`sd` are the signed digests and `sw w` is the word that hypertree leaf `w` opened, if it signed. `Sent` lists the values that the signatures
send, `Disclosed` closes them under hashing. Both speak about sites only, never about values. `disclosed_iff` is the exact description.
The two children of the top root are disclosed from the start: the message digest carries a part of them.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Choices signed at position number `pos`. -/
def hist (sd : List GoodDigest) (pos : Nat) : Set Choice := {c | ∃ p : HTPos, p.nat = pos ∧ ⟨p, c⟩ ∈ sd}

theorem hist_nat (sd : List GoodDigest) (p : HTPos) : hist sd p.nat = {c | ⟨p, c⟩ ∈ sd} :=
  Set.ext fun _ => ⟨fun ⟨_, e, h⟩ => HTPos.nat_inj e ▸ h, fun h => ⟨p, rfl, h⟩⟩
theorem hist_mono {a b : List GoodDigest} (h : ∀ y ∈ a, y ∈ b) (pos : Nat) : hist a pos ⊆ hist b pos := fun _ ⟨p, e, hp⟩ => ⟨p, e, h _ hp⟩

/-- The word that each signed hypertree leaf opened. -/
abbrev Words : Type := WotsLeaf → Option (List Nat)

/-! ### Definition -/

/-- Values that the signatures send. -/
inductive Sent (sd : List GoodDigest) (sw : Words) : Label → Prop
  /-- Children of the public root. -/
  | top (b : Fin 2) : Sent sd sw (.inr (topChild b))
  /-- Level `d` of round `r`: the chain on the sibling node, `digit` steps before its end. -/
  | edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) (st : Nat)
      (hst : st ≤ cap r.val d.val) (h : EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st) :
      Sent sd sw (edgeLabel pos r ow d i st hst)
  /-- Guard chain of the opened leaf. -/
  | guard (pos : PosN) (ow : Fin 512) (x : Fin 4) (st : Nat) (hst : st ≤ 19)
      (h : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 14 = ow.val ∧ c.leaf 14 = x.val ∧ 19 - c.digit 14 2 = st) :
      Sent sd sw (guardLabel pos ow x st hst)
  /-- Path in the tree over the round-0 owners. -/
  | tree (pos : PosN) (k i : Nat) (hk : k ≤ posULog pos.val - 1) (hi : i < 2 ^ (posULog pos.val - k))
      (h : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 0 / 2 ^ k ^^^ 1 = i) : Sent sd sw (.inr (ownerNode pos k i hk hi))
  /-- Chain of a signed hypertree leaf, `digit` steps before its end. -/
  | chain (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) (st : Nat) (hst : st ≤ htW l.val - 1)
      (h : ∃ ds, sw ⟨l, tree, lf⟩ = some ds ∧ htW l.val - 1 - ds.getD ci.val 0 = st) : Sent sd sw (chainLabel l tree lf ci st hst)
  /-- Path of a signed hypertree leaf; its lowest node is partly carried by the counter hash. -/
  | path (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (hk : k < htHeight l.val) (hi : i < htWidth l.val k)
      (h : ∃ lf : Fin (htN l.val), (sw ⟨l, tree, lf⟩).isSome ∧ shallow l.val lf.val ≤ k ∧
        leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) ^^^ 1 = i) : Sent sd sw (.inr (htNode l tree k i hk.le hi))

/-- **Disclosed sites and starts**: sent, or all inputs disclosed. -/
inductive Disclosed (sd : List GoodDigest) (sw : Words) : Label → Prop
  | sent {u : Label} (h : Sent sd sw u) : Disclosed sd sw u
  | step (s : Site) (h : ∀ u ∈ parents s, Disclosed sd sw u) : Disclosed sd sw (.inr s)

/-! ### Description -/

/-- Value after `st` steps of chain `ci` of leaf `w`. -/
def ChainK (sw : Words) (w : WotsLeaf) (ci st : Nat) : Prop := ∃ ds, sw w = some ds ∧ htW w.l.val - 1 - ds.getD ci 0 ≤ st

/-- Node `i` at height `k` of a hypertree tree: on the path of a signed leaf or next to it. -/
def NodeK (sw : Words) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : Prop :=
  (l.val = 3 ∧ 8 ≤ k) ∨ ∃ lf : Fin (htN l.val), (sw ⟨l, tree, lf⟩).isSome ∧ shallow l.val lf.val ≤ k ∧
    (leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) = i ∨
      k < htHeight l.val ∧ leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) ^^^ 1 = i)

/-- Closed form of `Disclosed`. -/
def DiscK (sd : List GoodDigest) (sw : Words) : Label → Prop
  | .inl (.inl g) => GuardK (posU g.pos.val) (hist sd g.pos.val) g.owner.val g.leaf.val 0
  | .inl (.inr c) => ChainK sw ⟨c.l, c.tree, c.leaf⟩ c.ci.val 0
  | .inr (.bgsGuard pos ow x st) => GuardK (posU pos.val) (hist sd pos.val) ow.val x.val (st.val + 1)
  | .inr (.bgsMerge pos r ow x) => EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (roundL r.val - 1) x.val 0
  | .inr (.bgsEdge pos r ow d i st) => EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (st.val + 1)
  | .inr (.bgsNode pos r ow d i _) =>
    if d.val = 0 then TreeK (posU pos.val) (hist sd pos.val) 0 ow.val
    else EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (d.val - 1) i.val 0
  | .inr (.bgsMerkle pos h i) => TreeK (posU pos.val) (hist sd pos.val) (h.val + 1) i.val
  | .inr (.htF l tree lf ci st) => ChainK sw ⟨l, tree, lf⟩ ci.val (st.val + 1)
  | .inr (.htLeaf l tree lf) => NodeK sw l tree (shallow l.val lf.val) (leafIdx l.val lf.val)
  | .inr (.htH l tree h i) => NodeK sw l tree (h.val + 1) i.val

variable {sd : List GoodDigest} {sw : Words}

theorem discK_guard (pos : PosN) (ow : Fin 512) (x : Fin 4) : ∀ st hst, DiscK sd sw (guardLabel pos ow x st hst) ↔
    GuardK (posU pos.val) (hist sd pos.val) ow.val x.val st
  | 0, _ => Iff.rfl
  | _ + 1, _ => Iff.rfl

theorem discK_edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    ∀ st hst, DiscK sd sw (edgeLabel pos r ow d i st hst) ↔ EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st
  | _ + 1, _ => Iff.rfl
  | 0, _ => by
    unfold edgeLabel
    split_ifs with hb h14
    · have h1 : d.val = 1 := by have : roundL r.val = 2 := by rw [h14]; rfl
                                omega
      have key : ∀ r' d', r' = 14 → d' = 1 → (GuardK (posU pos.val) (hist sd pos.val) ow.val i.val 19 ↔
          EdgeK (posU pos.val) (hist sd pos.val) r' ow.val d' i.val 0) := by rintro _ _ rfl rfl; exact guardK_end
      exact key _ _ h14 h1
    · have h1 : d.val = roundL r.val - 1 := by omega
      change EdgeK _ _ _ _ (roundL r.val - 1) _ _ ↔ _
      rw [← h1]
    · exact Iff.rfl

theorem discK_edgeEnd (pos r ow d i) : DiscK sd sw (edgeEnd pos r ow d i) ↔
    EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (cap r.val d.val) := by
  have h := discK_edge (sd := sd) (sw := sw) pos r ow d i (cap r.val d.val) le_rfl
  rwa [edgeLabel_pos _ _ _ _ _ _ _ (cap_pos r.isLt d.isLt)] at h

theorem discK_owner (pos : PosN) : ∀ k i hk hi, DiscK sd sw (.inr (ownerNode pos k i hk hi)) ↔ TreeK (posU pos.val) (hist sd pos.val) k i
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, _, _ => Iff.rfl

theorem discK_chain (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) :
    ∀ st hst, DiscK sd sw (chainLabel l tree lf ci st hst) ↔ ChainK sw ⟨l, tree, lf⟩ ci.val st
  | 0, _ => Iff.rfl
  | _ + 1, _ => Iff.rfl

theorem discK_node (l : Fin 4) (tree : TreeN l.val) : ∀ k i hk hi, DiscK sd sw (.inr (htNode l tree k i hk hi)) ↔ NodeK sw l tree k i
  | 0, i, _, hi => by
    have hi' : i < htDeep l.val := hi
    change NodeK sw l tree (shallow l.val i) (leafIdx l.val i) ↔ _
    unfold shallow leafIdx; rw [if_neg (by omega), if_neg (by omega)]
  | k + 1, i, _, hi => by
    by_cases hc : i < htCalls l.val k
    · rw [show htNode l tree (k + 1) i _ hi = _ from dif_pos hc]; exact Iff.rfl
    · rw [show htNode l tree (k + 1) i _ hi = _ from dif_neg hc]
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · have hc' : ¬ i < htDeep l.val / 2 := hc
        change NodeK sw l tree (shallow l.val (htDeep l.val + (i - htDeep l.val / 2))) (leafIdx l.val (htDeep l.val + (i - htDeep l.val / 2))) ↔ _
        unfold shallow leafIdx
        rw [if_pos (by omega), if_pos (by omega), show htDeep l.val / 2 + (htDeep l.val + (i - htDeep l.val / 2) - htDeep l.val) = i by omega]
      · rw [htWidth_succ (by omega)] at hi; exact absurd hi hc

/-! ### The description holds -/

theorem nodeK_up {l : Fin 4} {tree : TreeN l.val} {k i b : Nat} (hb : b / 2 = i) (h : NodeK sw l tree k b) : NodeK sw l tree (k + 1) i := by
  rcases h with h | ⟨lf, hs, hk, h⟩
  · exact .inl ⟨h.1, by omega⟩
  · refine .inr ⟨lf, hs, by omega, .inl ?_⟩
    rw [show k + 1 - shallow l.val lf.val = k - shallow l.val lf.val + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    rcases h with h | ⟨_, h⟩
    · omega
    · have := (sib_iff _ _).1 h; omega

theorem nodeK_leaf {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} (h : (sw ⟨l, tree, lf⟩).isSome) :
    NodeK sw l tree (shallow l.val lf.val) (leafIdx l.val lf.val) :=
  .inr ⟨lf, h, le_rfl, .inl (by rw [Nat.sub_self, pow_zero, Nat.div_one])⟩

/-- Every sent value is in the description. -/
theorem discK_of_sent {u : Label} (h : Sent sd sw u) : DiscK sd sw u := by
  cases h with
  | top b => exact (discK_node _ _ _ _ _ _).2 (.inl ⟨rfl, le_rfl⟩)
  | edge pos r ow d i st hst h =>
    obtain ⟨c, hc, ho, e, hs⟩ := h
    exact (discK_edge ..).2 (.inl ⟨c, hc, ho, .inr ⟨e, hs.le⟩⟩)
  | guard pos ow x st hst h =>
    obtain ⟨c, hc, ho, e, hs⟩ := h
    exact (discK_guard ..).2 ⟨c, hc, ho, .inl ⟨e, hs.le⟩⟩
  | tree pos k i hk hi h =>
    obtain ⟨c, hc, e⟩ := h
    exact (discK_owner ..).2 (.inl ⟨c, hc, .inr e⟩)
  | chain l tree lf ci st hst h =>
    obtain ⟨ds, e, hs⟩ := h
    exact (discK_chain ..).2 ⟨ds, e, hs.le⟩
  | path l tree k i hk hi h =>
    obtain ⟨lf, hs, hl, e⟩ := h
    exact (discK_node ..).2 (.inr ⟨lf, hs, hl, .inr ⟨hk, e⟩⟩)

/-- The description is closed under hashing. -/
theorem discK_step (s : Site) (h : ∀ u ∈ parents s, DiscK sd sw u) : DiscK sd sw (.inr s) := by
  cases s with
  | bgsGuard pos ow x st => exact ((discK_guard ..).1 (h _ (List.mem_singleton_self _))).next st.isLt
  | bgsMerge pos r ow x =>
    have h0 := (discK_edgeEnd ..).1 (h _ List.mem_cons_self)
    have h1 := (discK_edgeEnd ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact edgeK_leaf r.isLt (edgeK_top (Nat.succ_lt_succ r.isLt) h0 h1)
  | bgsEdge pos r ow d i st => exact ((discK_edge ..).1 (h _ (List.mem_singleton_self _))).later (Nat.le_succ _)
  | bgsNode pos r ow d i hr =>
    have h0 := (discK_edgeEnd ..).1 (h _ List.mem_cons_self)
    have h1 := (discK_edgeEnd ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases d with ⟨_ | d, hd⟩
    · have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
      subst hi0
      obtain rfl : r = 0 := Fin.ext (by rcases hr with hr | hr; exacts [hr, absurd rfl hr])
      exact treeK_of_known (edgeK_top (by decide) h0 h1)
    · exact edgeK_up hd h0 h1
  | bgsMerkle pos k i =>
    exact treeK_up ((discK_owner ..).1 (h _ List.mem_cons_self)) ((discK_owner ..).1 (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | htF l tree lf ci st =>
    obtain ⟨ds, e, hs⟩ := (discK_chain ..).1 (h _ (List.mem_singleton_self _))
    exact ⟨ds, e, hs.trans (Nat.le_succ _)⟩
  | htLeaf l tree lf =>
    obtain ⟨ds, e, _⟩ := (discK_chain ..).1 (h _ (List.mem_map_of_mem (List.mem_finRange ⟨0, htL_pos l.val⟩)))
    exact nodeK_leaf (by rw [e]; rfl)
  | htH l tree k i => exact nodeK_up (by omega) ((discK_node ..).1 (h _ List.mem_cons_self))

theorem forall_pair {p : Label → Prop} {a b : Label} (ha : p a) (hb : p b) : ∀ u ∈ [a, b], p u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ha
  · exact hb

theorem edgeK_tops {pos : PosN} {r : Fin 15} {ow : OwnerN pos.val r.val} (k : known (posU pos.val) (hist sd pos.val) r.val ow.val) :
    ∀ u ∈ topEdges pos r ow, DiscK sd sw u :=
  forall_pair ((discK_edgeEnd ..).2 (edgeK_of_known r.isLt Nat.two_pos k)) ((discK_edgeEnd ..).2 (edgeK_of_known r.isLt Nat.one_lt_two k))

/-- A leaf as a node of its tree. -/
theorem htNode_leaf (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (hk : shallow l.val lf.val ≤ htHeight l.val) :
    htNode l tree (shallow l.val lf.val) (leafIdx l.val lf.val) hk (leafIdx_lt lf.isLt) = .htLeaf l tree lf := by
  have key : ∀ k i hk hi, k = shallow l.val lf.val → i = leafIdx l.val lf.val → htNode l tree k i hk hi = .htLeaf l tree lf := by
    intro k i hk hi ek ei
    unfold shallow at ek; unfold leafIdx at ei
    split_ifs at ek ei with hd
    · subst ek
      have hc : ¬ i < htCalls l.val 0 := by change ¬ i < htDeep l.val / 2; omega
      rw [show htNode l tree (0 + 1) i hk hi = _ from dif_neg hc]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · subst ek; exact congrArg _ (Fin.ext ei)
  exact key _ _ _ _ rfl rfl

theorem chainK_ends {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)} (h : (sw ⟨l, tree, lf⟩).isSome) :
    ∀ u ∈ parents (.htLeaf l tree lf), DiscK sd sw u := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 h
  intro u hu
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hu
  exact (discK_chain ..).2 ⟨ds, e, Nat.sub_le _ _⟩

/-- A node on or next to a path, with its neighbour. -/
theorem nodeK_down {l : Fin 4} {tree : TreeN l.val} {k i b : Nat} (hk : k < htHeight l.val) (hb : b / 2 = i) {lf : Fin (htN l.val)}
    (hs : (sw ⟨l, tree, lf⟩).isSome) (hl : shallow l.val lf.val ≤ k) (e : leafIdx l.val lf.val / 2 ^ (k + 1 - shallow l.val lf.val) = i) :
    NodeK sw l tree k b := by
  rw [show k + 1 - shallow l.val lf.val = k - shallow l.val lf.val + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul] at e
  refine .inr ⟨lf, hs, hl, ?_⟩
  by_cases e' : leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) = b
  · exact .inl e'
  · exact .inr ⟨hk, (sib_iff _ _).2 ⟨by omega, e'⟩⟩

theorem sent_or_step_leaf (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val))
    (h : NodeK sw l tree (shallow l.val lf.val) (leafIdx l.val lf.val)) :
    Sent sd sw (.inr (.htLeaf l tree lf)) ∨ ∀ p ∈ parents (.htLeaf l tree lf), DiscK sd sw p := by
  have h1 := shallow_le l.val lf.val
  rcases h with ⟨_, h⟩ | ⟨lf', hs, hl, e | ⟨hk, e⟩⟩
  · omega
  · refine .inr ?_
    have : lf' = lf := by
      apply Fin.ext
      have hd := htDeep_even l.val
      unfold shallow leafIdx at e
      unfold shallow at hl
      split_ifs at e hl <;> simp only [Nat.sub_self, Nat.sub_zero, Nat.zero_sub, pow_zero, pow_one, Nat.div_one] at e <;> omega
    rw [← this]; exact chainK_ends hs
  · refine .inl ?_
    rw [← htNode_leaf l tree lf hk.le]
    exact .path l tree _ _ hk (leafIdx_lt lf.isLt) ⟨lf', hs, hl, e⟩

theorem htCalls_zero {l k i : Nat} (hk : k = 0) (hi : i < htCalls l k) : i < htDeep l / 2 := by subst hk; exact hi
theorem htCalls_le_width {l k i : Nat} (hi : i < htCalls l k) : i < htWidth l (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have := htCalls_zero rfl hi; rw [htWidth_one]; omega
  · rw [htWidth_succ (by omega)]; exact hi

theorem sent_or_step_call (l : Fin 4) (tree : TreeN l.val) (k : Fin (htHeight l.val)) (i : Fin (htCalls l.val k.val))
    (h : NodeK sw l tree (k.val + 1) i.val) :
    Sent sd sw (.inr (.htH l tree k i)) ∨ ∀ p ∈ parents (.htH l tree k i), DiscK sd sw p := by
  have hk := k.isLt
  have hi := i.isLt
  have both : (∀ b, b / 2 = i.val → NodeK sw l tree k.val b) → ∀ p ∈ parents (.htH l tree k i), DiscK sd sw p := fun h =>
    forall_pair ((discK_node ..).2 (h _ (by omega))) ((discK_node ..).2 (h _ (by omega)))
  rcases h with ⟨hl, h⟩ | ⟨lf, hs, hl, e | ⟨hk', e⟩⟩
  · rcases Nat.eq_or_lt_of_le h with h | h
    · refine .inl ?_
      obtain rfl : l = 3 := Fin.ext hl
      obtain rfl : k = ⟨7, by decide⟩ := Fin.ext (by dsimp only; omega)
      obtain rfl : tree = ⟨0, by decide⟩ := Fin.ext (by have := tree.isLt; change tree.val < 1 at this; dsimp only; omega)
      have hi2 : i.val < 2 := hi
      have := Sent.top (sd := sd) (sw := sw) ⟨i.val, hi2⟩
      rwa [show topChild ⟨i.val, hi2⟩ = _ from dif_pos hi] at this
    · exact .inr (both fun b _ => .inl ⟨hl, by omega⟩)
  · rcases Nat.eq_or_lt_of_le hl with h1 | h1
    · exfalso
      have hs1 := shallow_le l.val lf.val
      have hk0 : k.val = 0 := by omega
      rw [← h1, Nat.sub_self, pow_zero, Nat.div_one] at e
      have hc := htCalls_zero hk0 hi
      unfold shallow at h1; unfold leafIdx at e
      split_ifs at h1 e <;> omega
    · exact .inr (both fun b hb => nodeK_down hk hb hs (by omega) e)
  · refine .inl ?_
    have hw := htCalls_le_width hi
    have := Sent.path (sd := sd) l tree (k.val + 1) i.val hk' hw ⟨lf, hs, hl, e⟩
    rwa [show htNode l tree (k.val + 1) i.val _ hw = _ from dif_pos hi] at this

/-- Everything in the description is sent or comes from it by one hash. -/
theorem sent_or_step : ∀ u, DiscK sd sw u → Sent sd sw u ∨ ∃ s, u = .inr s ∧ ∀ p ∈ parents s, DiscK sd sw p
  | .inl (.inl g), h => by
    obtain ⟨c, hc, ho, e | e⟩ := h
    · exact .inl (.guard g.pos g.owner g.leaf 0 (Nat.zero_le _) ⟨c, hc, ho, e.1, by omega⟩)
    · omega
  | .inl (.inr c), h => by
    obtain ⟨ds, e, hs⟩ := h
    exact .inl (.chain c.l c.tree c.leaf c.ci 0 (Nat.zero_le _) ⟨ds, e, Nat.le_zero.1 hs⟩)
  | .inr (.bgsGuard pos ow x st), h => by
    rcases guardK_down h with h | ⟨hs, h⟩ | h
    · exact .inl (.guard pos ow x (st.val + 1) st.isLt h)
    · refine .inl ?_
      have hn : nOwners (posU pos.val) 14 = 512 := rfl
      have := Sent.edge (sw := sw) pos 14 ⟨ow.val, lt_of_lt_of_eq ow.isLt hn.symm⟩ ⟨1, by decide⟩ ⟨x.val, x.isLt⟩ 0 (Nat.zero_le _) h
      have e : st = ⟨18, by decide⟩ := Fin.ext (by change st.val = 18; omega)
      rw [e]; exact this
    · exact .inr ⟨_, rfl, fun p hp => by rw [List.mem_singleton.1 hp]; exact (discK_guard ..).2 h⟩
  | .inr (.bgsMerge pos r ow x), h => by
    rcases edgeK_down_leaf r.isLt x.isLt h with h | h
    · refine .inl ?_
      have hL := roundL_pos r.val
      have hr := r.isLt
      have hx : x.val < 2 ^ (roundL r.val - 1 + 1) := by rw [Nat.sub_add_cancel hL]; exact x.isLt
      have := Sent.edge (sw := sw) pos ⟨r.val, by omega⟩ ow ⟨roundL r.val - 1, Nat.sub_lt hL Nat.one_pos⟩ ⟨x.val, hx⟩ 0 (Nat.zero_le _) h
      unfold edgeLabel at this
      rwa [dif_pos (Nat.sub_add_cancel hL), dif_neg (by dsimp only; omega)] at this
    · exact .inr ⟨_, rfl, edgeK_tops h⟩
  | .inr (.bgsEdge pos r ow d i st), h => by
    rcases edgeK_down_step h with h | h
    · exact .inl (.edge pos r ow d i (st.val + 1) st.isLt h)
    · exact .inr ⟨_, rfl, fun p hp => by rw [List.mem_singleton.1 hp]; exact (discK_edge ..).2 h⟩
  | .inr (.bgsNode pos r ow ⟨0, hd⟩ i hr), h => by
    have hr0 : r = 0 := Fin.ext (by rcases hr with hr | hr; exacts [hr, absurd rfl hr])
    subst hr0
    have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)
    subst hi0
    have hU : ow.val < posU pos.val := ow.isLt
    have h : TreeK (posU pos.val) (hist sd pos.val) 0 ow.val := h
    rcases (treeK_zero hU).1 h with h | h
    · have hw : ow.val < 2 ^ (posULog pos.val - 0) := ow.isLt
      exact .inl (.tree pos 0 ow.val (Nat.zero_le _) hw (by simpa only [pow_zero, Nat.div_one] using h))
    · exact .inr ⟨_, rfl, edgeK_tops (r := 0) h⟩
  | .inr (.bgsNode pos r ow ⟨d + 1, hd⟩ i hr), h => by
    have h : EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d i.val 0 := h
    by_cases hs : EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d i.val 0
    · refine .inl ?_
      have := Sent.edge (sw := sw) pos r ow ⟨d, by omega⟩ i 0 (Nat.zero_le _) hs
      unfold edgeLabel at this
      rwa [dif_neg (by dsimp only; omega)] at this
    · exact .inr ⟨_, rfl, forall_pair ((discK_edgeEnd ..).2 ((edgeK_down_node hd (by dsimp only; omega) h).resolve_left hs))
        ((discK_edgeEnd ..).2 ((edgeK_down_node hd (by dsimp only; omega) h).resolve_left hs))⟩
  | .inr (.bgsMerkle pos k i), h => by
    by_cases hs : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 0 / 2 ^ (k.val + 1) ^^^ 1 = i.val
    · have hi : i.val < 2 ^ (posULog pos.val - (k.val + 1)) := lt_of_lt_of_eq i.isLt (by congr 1; omega)
      exact .inl (.tree pos (k.val + 1) i.val k.isLt hi hs)
    · exact .inr ⟨_, rfl, forall_pair ((discK_owner ..).2 ((treeK_down (by omega) h).resolve_left hs))
        ((discK_owner ..).2 ((treeK_down (by omega) h).resolve_left hs))⟩
  | .inr (.htF l tree lf ci st), h => by
    obtain ⟨ds, e, hs⟩ := h
    rcases Nat.eq_or_lt_of_le hs with hs | hs
    · exact .inl (.chain l tree lf ci (st.val + 1) st.isLt ⟨ds, e, hs⟩)
    · exact .inr ⟨_, rfl, fun p hp => by rw [List.mem_singleton.1 hp]; exact (discK_chain ..).2 ⟨ds, e, Nat.lt_succ_iff.1 hs⟩⟩
  | .inr (.htLeaf l tree lf), h => (sent_or_step_leaf l tree lf h).imp id fun h => ⟨_, rfl, h⟩
  | .inr (.htH l tree k i), h => (sent_or_step_call l tree k i h).imp id fun h => ⟨_, rfl, h⟩

theorem disclosed_of_discK (u : Label) (h : DiscK sd sw u) : Disclosed sd sw u := by
  induction hn : labelDepth u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases sent_or_step u h with h | ⟨s, rfl, hs⟩
    · exact .sent h
    · exact .step s fun p hp => ih _ (hn ▸ labelDepth_parent_lt s hp) p (hs p hp) rfl

/-- **Exact description of the disclosed sites.** -/
theorem disclosed_iff (u : Label) : Disclosed sd sw u ↔ DiscK sd sw u := by
  refine ⟨fun h => ?_, disclosed_of_discK u⟩
  induction h with
  | sent h => exact discK_of_sent h
  | step s _ ih => exact discK_step s ih

end ShrincsGolfCandidate.S2795.Red
