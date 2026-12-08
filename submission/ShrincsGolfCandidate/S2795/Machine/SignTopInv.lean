import ShrincsGolfCandidate.S2795.Machine.Defs
import ShrincsGolfCandidate.S2795.CorrectProof

/-! # Lane S0: ranges and lengths of what the signer computes, for all hash answers -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Correct

set_option maxRecDepth 8000

/-- Every result of `oa`, under all answers, satisfies `Q`. -/
def Leaves {α : Type} (Q : α → Prop) (oa : OracleComp HashSpec α) : Prop := OracleComp.construct Q (fun _ _ next => ∀ v, next v) oa

theorem lv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Leaves Q (pure a : OracleComp HashSpec α) := h
theorem lv_query {Q : BitVec 256 → Prop} (q : Query) (h : ∀ v, Q v) : Leaves Q (hQuery q) := h
theorem lv_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : Leaves P oa) (hf : ∀ a, P a → Leaves Q (f a)) : Leaves Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hf a h
  | query_bind q k ih => rw [bind_assoc]; exact fun v => ih v (h v)
theorem lv_true {α : Type} (oa : OracleComp HashSpec α) : Leaves (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact fun v => ih v
theorem lv_mono {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α} (h : Leaves P oa) (hPQ : ∀ a, P a → Q a) : Leaves Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hPQ a h
  | query_bind q k ih => exact fun v => ih v (h v)

theorem lv_seq {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ j, i ≤ j → j < i + n → Leaves (P j) (f j)) →
    Leaves (fun r => r.length = n ∧ ∀ j < n, P (i + j) (r.getD j d)) (seqM f n i)
  | 0, _, _ => lv_pure ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, i, h => by
    refine lv_bind (h i le_rfl (by omega)) fun a ha => lv_bind (lv_seq d n (i + 1) fun j h1 h2 => h j (by omega) (by omega)) fun as has => lv_pure ⟨by simp [has.1], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using has.2 j (by omega)

theorem mem_getD {α : Type} {l : List α} {x d : α} (h : x ∈ l) : ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, (List.getElem_eq_getD d).symm⟩

/-- All results of one kind. -/
theorem lv_seq' {α : Type} {f : Nat → OracleComp HashSpec α} {P : α → Prop} (d : α) (n i : Nat) (h : ∀ j, Leaves P (f j)) :
    Leaves (fun r => r.length = n ∧ ∀ x ∈ r, P x) (seqM f n i) :=
  lv_mono (lv_seq (P := fun _ => P) d n i fun j _ _ => h j) fun r hr => ⟨hr.1, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_getD (d := d) hx; exact hr.2 j (hr.1 ▸ hj)⟩

theorem merkle_chain {e : Nat} {x : Node} (h : InMerkle e x) : InChain x :=
  lt_of_lt_of_le h ((merkleRadix_le e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))))
theorem chain_hi (a : BitVec 256) : InChain (chainNodeOf a) := inChain_chainNodeOf a

/-! ### Few-time layer -/

theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed; split
  · exact inStep1_step1NodeOf a
  · exact chain_step1 (chain_hi a)

theorem ftsChain_step1 (pos r ow d idx : Nat) : ∀ n st nd, InStep1 nd → Leaves InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)

theorem ftsChain_in (pos r ow d idx : Nat) : ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) → Leaves InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => lv_pure (h rfl)
  | n + 1, st, _, _, h2 => lv_bind (lv_query _ fun _ => trivial) fun a _ =>
      ftsChain_in pos r ow d idx n (st + 1) _ (fun hn => by
        unfold ftsRed; rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]; exact chain_hi a) fun h => by have := h2 h; omega

/-- A level without the guard. -/
theorem ftsSave_in (pos r ow d idx e : Nat) (nd : Node) (h : InChain nd) (hd : ¬(r = 14 ∧ d = 2)) :
    Leaves (fun x => InChain x.1 ∧ InChain x.2) (ftsChainSaveM pos r ow d idx e nd) :=
  lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun _ => h) fun h' => absurd h' hd) fun _ hm =>
    lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun _ => hm) fun h' => absurd h' hd) fun _ hf => lv_pure ⟨hf, hm⟩

theorem ftsGuard_in (pos ow idx e : Nat) (nd : Node) (h : InStep1 nd) : Leaves (fun x => InChain x.1 ∧ InStep1 x.2) (ftsChainSaveM pos 14 ow 2 idx e nd) := by
  have hc : cap 14 2 = 19 := rfl
  unfold ftsChainSaveM
  rw [hc]
  by_cases he : e = 0
  · subst he
    exact lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun h => absurd h (by decide)) fun _ => by decide) fun _ hm => lv_bind (lv_pure hm) fun _ hf => lv_pure ⟨hf, chain_step1 hm⟩
  · exact lv_bind (ftsChain_step1 _ _ _ _ _ _ _ _ h) fun _ hm =>
      lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun h => absurd h he) fun _ => by omega) fun _ hf => lv_pure ⟨hf, hm⟩

theorem ftsLeaves_in (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (e : Nat) :
    Leaves (fun L => ∀ x ∈ L, InChain x.1 ∧ InStep1 x.2) (ftsLeavesM seed pos r ow tops e) := by
  unfold ftsLeavesM
  split
  · exact lv_bind (lv_true _) fun a _ => lv_bind (lv_true _) fun b _ => lv_mono (lv_seq' 0 _ _ fun j => ftsGuard_in _ _ _ _ _ (seed_in _)) fun _ h => h.2
  · exact lv_mono (lv_seq' 0 _ _ fun j => lv_bind (lv_true _) fun a _ => lv_pure ⟨chain_hi a, chain_step1 zero_chain⟩) fun _ h => h.2

theorem inMerkle_zero {e : Nat} {x : Node} (h : InMerkle e x) : InMerkle 0 x :=
  lt_of_lt_of_le h (merkleRadix_le e)

theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) :
    Leaves (fun x => InChain x ∧ (r = 0 → d = 0 → InMerkle (bgsNodeExtra pos 0 0) x)) (ftsNodeM pos r ow d idx a b) :=
  lv_bind (lv_true _) fun v _ => lv_pure (by
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨merkle_chain (inMerkle_merkleNodeOf _ v), fun _ _ => inMerkle_merkleNodeOf _ v⟩
    · rename_i h; exact ⟨chain_hi v, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩)

theorem ftsClimb_in (pos r ow lf : Nat) (ds : List Nat) : ∀ d cur, (∀ x ∈ cur, InChain x) → (r = 14 → d ≤ 2) → (d = 0 → r = 0 → ∀ x ∈ cur, InMerkle (bgsNodeExtra pos 0 0) x) →
    Leaves (fun o => (r = 0 → ∀ x ∈ o.1, InMerkle (bgsNodeExtra pos 0 0) x) ∧ o.2.length = d ∧ ∀ x ∈ o.2, InChain x) (ftsClimbM pos r ow lf ds d cur)
  | 0, _, _, _, h => lv_pure ⟨h rfl, rfl, fun _ h => by cases h⟩
  | d + 1, cur, h, hd, _ => by
    rw [Red.ftsClimbM_succ]
    refine lv_bind (lv_seq' 0 _ _ fun j => ftsSave_in _ _ _ _ _ _ _ (getD_in zero_chain h j) fun h' => by have := hd h'.1; omega) fun ch hch => ?_
    refine lv_bind (P := fun n => (∀ x ∈ n, InChain x) ∧ (d = 0 → r = 0 → ∀ x ∈ n, InMerkle (bgsNodeExtra pos 0 0) x)) ?_ fun nxt hn =>
      lv_bind (ftsClimb_in pos r ow lf ds d nxt hn.1 (fun h' => by have := hd h'; omega) hn.2) fun o ho => lv_pure ⟨ho.1, by simp [ho.2.1], fun x hx => ?_⟩
    · split
      · rename_i h'
        refine lv_pure ⟨fun x hx => ?_, fun _ h0 => absurd h0 h'.1⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hch.2 y hy).1
      · exact lv_mono (lv_seq' 0 _ _ fun p => ftsNode_in _ _ _ _ _ _ _) fun _ h => ⟨fun x hx => (h.2 x hx).1, fun h1 h2 x hx => (h.2 x hx).2 h2 h1⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact ho.2.2 x hx
      · rw [List.mem_singleton.1 hx]
        generalize lf / 2 ^ (roundL r - 1 - d) ^^^ 1 = i
        by_cases hi : i < ch.length
        · rw [← List.getElem_eq_getD (h := hi)]; exact (hch.2 _ (List.getElem_mem hi)).2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact zero_chain

theorem ftsOwner_in (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    Leaves (fun o => (r = 0 → InMerkle (bgsNodeExtra pos 0 0) o.1.1) ∧ InStep1 o.2.1 ∧ o.2.2.length = roundL r ∧ ∀ x ∈ o.2.2, InChain x) (ftsOwnerM seed pos r tops lf ds ow) := by
  refine lv_bind (ftsLeaves_in _ _ _ _ _ _) fun L hL => lv_bind (ftsClimb_in _ _ _ _ _ _ _ ?_ ?_ ?_) fun o ho => lv_pure ⟨?_, ?_, ho.2⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hL y hy).1
  · rintro rfl; decide
  · intro h1 h2; subst h2; cases h1
  · exact fun h => getD_in (zero_in _) (ho.1 h) 0
  · change InStep1 (L.getD lf 0).2
    by_cases hi : lf < L.length
    · rw [← List.getElem_eq_getD (h := hi)]; exact (hL _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact chain_step1 zero_chain

/-- Edges of the first `n` rounds. -/
def eLen : Nat → Nat
  | 0 => 0
  | r + 1 => eLen r + roundL r

theorem ftsRounds_in (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, n ≤ 15 → (n = 0 → ∀ x ∈ tops, InMerkle (bgsNodeExtra gd.pos.nat 0 0) x.1) →
    Leaves (fun o => (∀ x ∈ o.1, InMerkle (bgsNodeExtra gd.pos.nat 0 0) x.1) ∧ InStep1 o.2.1 ∧ o.2.2.length = eLen n ∧ ∀ x ∈ o.2.2, InChain x) (ftsRoundsM seed gd n tops)
  | 0, _, _, h => lv_pure ⟨h rfl, chain_step1 zero_chain, rfl, fun _ h => by cases h⟩
  | r + 1, tops, hn, _ => by
    refine lv_bind (lv_seq' ((0, 0), 0, []) _ _ fun ow => ftsOwner_in seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) ow) fun os hos => ?_
    have ho : gd.owner r < os.length := hos.1 ▸ Red.owner_lt_nOwners (Nat.two_pow_pos _) gd.ch r (by omega)
    have hq := hos.2 _ (List.getElem_mem ho)
    rw [List.getElem_eq_getD ((0, 0), 0, [])] at hq
    refine lv_bind (ftsRounds_in seed gd r _ (by omega) ?_) fun t ht => lv_pure ⟨ht.1, ?_, ?_, ?_⟩
    · rintro h0 x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hos.2 y hy).1 h0
    · dsimp only; split
      · exact hq.2.1
      · exact ht.2.1
    · simp only [List.length_append, ht.2.2.1, hq.2.2.1, eLen]
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact ht.2.2.2 x hx
      · exact hq.2.2.2 x hx

theorem ftsTree_in (pos : Nat) : ∀ n k idx cur, (∀ x ∈ cur, InMerkle 0 x ∧ (posSh pos ≤ k → InMerkle 1 x)) →
    Leaves (fun o => o.2.length = n + 1 ∧ ∀ j < n + 1, InMerkle 0 (o.2.getD j 0) ∧ (posSh pos ≤ k + j → InMerkle 1 (o.2.getD j 0))) (ftsTreeM pos n k idx cur)
  | 0, k, idx, cur, h => lv_pure ⟨rfl, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact getD_in (P := fun x => InMerkle 0 x ∧ (posSh pos ≤ k → InMerkle 1 x)) ⟨zero_in 0, fun _ => zero_in 1⟩ h _⟩
  | n + 1, k, idx, cur, h =>
    lv_bind (lv_seq' 0 _ _ fun p => lv_bind (Q := fun x => InMerkle 0 x ∧ (posSh pos ≤ k + 1 → InMerkle 1 x)) (lv_true _) fun v _ =>
      lv_pure ⟨in_zero _ v, fun hle => by rw [show bgsMerkleExtra pos k = 1 from if_pos hle]; exact inMerkle_merkleNodeOf 1 v⟩) fun nxt hn =>
      lv_bind (ftsTree_in pos n (k + 1) (idx / 2) nxt hn.2) fun o ho => lv_pure ⟨by simp [ho.1], fun j hj => by
        cases j with
        | zero =>
          exact getD_in (P := fun x => InMerkle 0 x ∧ (posSh pos ≤ k → InMerkle 1 x)) ⟨zero_in 0, fun _ => zero_in 1⟩ h _
        | succ j =>
          have := ho.2 j (by omega)
          rwa [show k + 1 + j = k + (j + 1) by omega] at this⟩

/-- Guard, edges and siblings. -/
structure FtsFine (p : HTPos) (g : Node) (eds path : List Node) : Prop where
  g : InStep1 g
  el : eds.length = 46
  e : ∀ x ∈ eds, InChain x
  pl : path.length = p.uLog
  p0 : ∀ j < p.uLog, InMerkle 0 (path.getD j 0)
  p1 : ∀ j < p.uLog, p.sh ≤ j → InMerkle 1 (path.getD j 0)

theorem ftsSign_in (seed : BitVec 128) (gd : GoodDigest) : Leaves (fun o => FtsFine gd.pos o.2.1 o.2.2.1 o.2.2.2) (ftsSignM seed gd) := by
  refine lv_bind (ftsRounds_in seed gd ROUNDS [] (by decide) fun h => absurd h (by decide)) fun o ho => lv_bind (ftsTree_in _ _ _ _ _ ?_) fun t ht => lv_pure ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have h0 := ho.1 y hy
    refine ⟨inMerkle_zero h0, fun hle => ?_⟩
    have e : bgsNodeExtra gd.pos.nat 0 0 = 1 := if_pos ⟨rfl, rfl, by omega⟩
    rwa [e] at h0
  · have hlen : t.2.length = gd.pos.uLog := by rw [ht.1]; unfold HTPos.uLog; omega
    refine ⟨ho.2.1, ho.2.2.1, ho.2.2.2, hlen, fun j hj => (ht.2 j (by omega)).1, fun j hj hsh => ?_⟩
    exact (ht.2 j (by omega)).2 (by rw [posSh_nat]; omega)

/-! ### Hypertree -/

theorem htChain_in (l tree lf ch : Nat) : ∀ n st nd, InChain nd → Leaves InChain (htChainM l tree lf ch st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => htChain_in l tree lf ch n (st + 1) _ (chain_hi a)

/-- Opened chain values of one leaf. -/
def ChOk (l : Nat) (cs : List Node) : Prop := cs.length = htL l ∧ ∀ x ∈ cs, InChain x

theorem htLeaf_in (l tree lf : Nat) (co ds : List Nat) : Leaves (fun r => InMerkle (htLeafExtra l) r.1 ∧ ChOk l r.2) (htLeafM l tree lf co ds) := by
  refine lv_bind (lv_seq' (P := fun x => InChain x.1 ∧ InChain x.2) 0 _ _ fun c => lv_bind (htChain_in _ _ _ _ _ _ _ (inChain_startOf _ _ _)) fun m hm =>
    lv_bind (htChain_in _ _ _ _ _ _ _ hm) fun f hf => lv_pure ⟨hf, hm⟩) fun cs hcs => lv_bind (lv_true _) fun a _ =>
      lv_pure ⟨inMerkle_merkleNodeOf (htLeafExtra l) a, by simp [hcs.1], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact (hcs.2 y hy).2

/-- Blocks of four; only the last one may be shorter. -/
theorem flat4 {α : Type} {P : Nat → α → Prop} (d : α) : ∀ (gs : List (List α)) (a : Nat), (∀ g < gs.length, ∀ j < (gs.getD g []).length, P (4 * (a + g) + j) ((gs.getD g []).getD j d)) →
    (∀ g, g + 1 < gs.length → (gs.getD g []).length = 4) → ∀ i < gs.flatten.length, P (4 * a + i) (gs.flatten.getD i d)
  | [], _, _, _ => fun i hi => by simp at hi
  | g :: gs, a, h, h4 => fun i hi => by
    rw [List.flatten_cons] at hi ⊢
    by_cases hg : i < g.length
    · have := h 0 (by simp) i (by simpa using hg)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hg, ← List.getD_eq_getElem?_getD]
      simpa using this
    · rw [List.length_append] at hi
      have hne : gs ≠ [] := by rintro rfl; simp at hi; omega
      have h0 : g.length = 4 := by simpa using h4 0 (by simpa using List.length_pos_iff.2 hne)
      have := flat4 d gs (a + 1) (fun k hk j hj => by
        have := h (k + 1) (by simpa using hk) j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) (fun k hk => by simpa using h4 (k + 1) (by simpa using hk)) (i - 4) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, h0]
      rwa [show 4 * a + i = 4 * (a + 1) + (i - 4) by omega]

theorem flat_len {α : Type} (f : Nat → Nat) : ∀ (gs : List (List α)) (a : Nat), (∀ g < gs.length, (gs.getD g []).length = f (a + g)) →
    gs.flatten.length = ((List.range' a gs.length).map f).sum
  | [], _, _ => rfl
  | g :: gs, a, h => by
    rw [List.flatten_cons, List.length_append, flat_len f gs (a + 1) fun k hk => by
      have := h (k + 1) (by simpa using hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this]
    have := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at this
    rw [this, List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]

theorem grps (l : Nat) (hl : l < 4) : ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum = htN l ∧ ∀ g, g + 1 < nGrps l → grpLeaves l g = 4 := by
  refine ⟨by interval_cases l <;> decide +kernel, fun g hg => ?_⟩
  unfold nGrps at hg; unfold grpLeaves; omega

theorem htLeaves_in (seed : BitVec 128) (l tree : Nat) (hl : l < 4) (pre : Option Pre) (ds : List Nat) (hp : ∀ p, pre = some p → InMerkle (htLeafExtra l) p.nd) :
    Leaves (fun r => r.length = htN l ∧ ∀ i < htN l, InMerkle (htLeafExtra l) (r.getD i (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ i) → ChOk l (r.getD i (0, [])).2))
      (htLeavesM seed l tree pre ds) := by
  have key : ∀ g co, Leaves (fun r : List (Node × List Node) => r.length = grpLeaves l g ∧ ∀ j < grpLeaves l g,
      InMerkle (htLeafExtra l) (r.getD j (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ 4 * g + j) → ChOk l (r.getD j (0, [])).2))
      (seqM (fun j => match pre with
        | some p => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds
        | none => htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) := fun g co => by
    refine lv_mono (lv_seq (P := fun j r => InMerkle (htLeafExtra l) r.1 ∧ ((∀ p, pre = some p → p.lf ≠ 4 * g + j) → ChOk l r.2)) (0, []) _ _ fun j _ _ => ?_)
      fun r hr => ⟨hr.1, fun j hj => by simpa using hr.2 j hj⟩
    cases pre with
    | none => exact lv_mono (htLeaf_in _ _ _ _ _) fun _ h => ⟨h.1, fun _ => h.2⟩
    | some p =>
      dsimp only
      split
      · rename_i h; exact lv_pure ⟨hp p rfl, fun h' => absurd h (h' p rfl)⟩
      · exact lv_mono (htLeaf_in _ _ _ _ _) fun _ h => ⟨h.1, fun _ => h.2⟩
  unfold htLeavesM
  refine lv_bind (lv_seq (P := fun g (r : List (Node × List Node)) => r.length = grpLeaves l g ∧ ∀ j < grpLeaves l g,
    InMerkle (htLeafExtra l) (r.getD j (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ 4 * g + j) → ChOk l (r.getD j (0, [])).2)) [] _ _ fun g _ _ => ?_) fun gs hgs => lv_pure ?_
  · cases pre with
    | none => exact lv_bind (lv_true _) fun co _ => key g co
    | some p =>
      dsimp only
      split
      · exact key g p.coefs
      · exact lv_bind (lv_true _) fun co _ => key g co
  · have hg := grps l hl
    have h1 : gs.flatten.length = htN l := by
      rw [flat_len (grpLeaves l) gs 0 fun g h => by rw [hgs.1] at h; exact (hgs.2 g h).1, hgs.1, hg.1]
    refine ⟨h1, fun i hi => ?_⟩
    have := flat4 (P := fun i r => InMerkle (htLeafExtra l) r.1 ∧ ((∀ p, pre = some p → p.lf ≠ i) → ChOk l r.2)) (0, []) gs 0
      (fun g h j hj => by rw [hgs.1] at h; have := hgs.2 g h; rw [this.1] at hj; simpa using this.2 j hj)
      (fun g h => by rw [hgs.1] at h; rw [(hgs.2 g (by omega)).1, Nat.zero_add]; exact hg.2 g h) i (h1 ▸ hi)
    simpa using this

/-- Nodes of a tree by height: the doubled ones are below the smaller radix. -/
def RowOk (l k : Nat) (r : List Node) : Prop := ∀ x ∈ r, InMerkle 0 x ∧ (htHeight l ≤ k + htDbl l → InMerkle 1 x)
def TreeOk (l : Nat) (lv : List (List Node)) : Prop := ∀ k < htHeight l, RowOk l k (lv.getD k [])

theorem htLevels_in (l tree : Nat) (hl : l < 4) (sh : List Node) (hsh : RowOk l 1 sh) : ∀ n k cur, k + n + 1 ≤ htHeight l →
    Leaves (fun r => ∀ j < n, RowOk l (k + 1 + j) (r.getD j [])) (htLevelsM l tree sh n k cur)
  | 0, _, _, _ => lv_pure fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, cur, hk => by
    refine lv_bind (lv_seq' (P := fun x => InMerkle 0 x ∧ (htHeight l ≤ k + 1 + htDbl l → InMerkle 1 x)) 0 _ _ fun i => lv_bind (lv_true _) fun a _ => lv_pure ⟨in_zero _ a, fun h => ?_⟩)
      fun ps hps => lv_bind (htLevels_in l tree hl sh hsh n (k + 1) _ (by omega)) fun up hup => lv_pure fun j hj => ?_
    · have e : htNodeExtra l k = 1 := if_pos ⟨by omega, h⟩
      rw [e]; exact inMerkle_merkleNodeOf 1 a
    · cases j with
      | zero =>
        change RowOk l (k + 1) (if k = 0 then ps ++ sh else ps)
        split
        · rename_i h0; subst h0
          exact fun x hx => (List.mem_append.1 hx).elim (hps.2 x) (hsh x)
        · exact hps.2
      | succ j => have := hup j (by omega); rwa [show k + 1 + 1 + j = k + 1 + (j + 1) by omega] at this

theorem htTree_in (seed : BitVec 128) (l tree : Nat) (hl : l < 4) (pre : Option Pre) (ds : List Nat) (hp : ∀ p, pre = some p → InMerkle (htLeafExtra l) p.nd) :
    Leaves (fun r => TreeOk l r.1 ∧ ∀ i < htN l, (∀ p, pre = some p → p.lf ≠ i) → ChOk l (r.2.getD i [])) (htTreeM seed l tree pre ds) := by
  have hc : 1 ≤ htHeight l ∧ htDbl l < htHeight l ∧ (htDeep l < htN l → htDbl l + 1 < htHeight l) := by interval_cases l <;> decide
  refine lv_bind (htLeaves_in seed l tree hl pre ds hp) fun L hL => ?_
  have hn : ∀ x ∈ L.map Prod.fst, InMerkle 0 x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_getD (d := (0, [])) hy
    exact inMerkle_zero (hL.2 i (hL.1 ▸ hi)).1
  refine lv_bind (htLevels_in l tree hl _ ?_ _ _ _ (by omega)) fun up hup => lv_pure ⟨fun k hk => ?_, fun i hi h => ?_⟩
  · intro x hx
    refine ⟨hn x (List.mem_of_mem_drop hx), fun h => ?_⟩
    have hd : htDeep l < htN l := by
      by_contra h'
      rw [List.drop_eq_nil_of_le (by rw [List.length_map, hL.1]; omega)] at hx
      cases hx
    have := hc.2.2 hd; omega
  · cases k with
    | zero => exact fun x hx => ⟨hn x (List.mem_of_mem_take hx), fun h => by omega⟩
    | succ k => simpa [Nat.add_comm 1 k] using hup k (by omega)
  · have hi' : i < L.length := hL.1 ▸ hi
    have := (hL.2 i hi).2 h
    rw [← List.getElem_eq_getD (h := hi')] at this
    dsimp only
    rw [← List.getElem_eq_getD (h := by simpa using hi'), List.getElem_map]
    exact this

end ShrincsGolfCandidate.S2795.Machine.SgTop
