import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.S2795.RedCircuitFts

set_option Elab.async false

/-! # Ranges and lengths of what the signer computes, for all hash answers

First the search (`searchP_fit`): a result has the shape of its tree, nonces in range, and Merkle nodes as values (`searchP_fit`), then the few-time layer, the hypertree, and `sig_encodable`. -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Corr ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (seqM searchSkipM)

open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

/-! ### Results of a computation under all answers. `Leaves` is `Base.PathInv` -/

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

/-- Blocks of twelve; only the last one may be shorter. -/
theorem flat12 {α : Type} {P : Nat → α → Prop} (d : α) : ∀ (gs : List (List α)) (a : Nat), (∀ g < gs.length, ∀ j < (gs.getD g []).length, P (12 * (a + g) + j) ((gs.getD g []).getD j d)) →
    (∀ g, g + 1 < gs.length → (gs.getD g []).length = 12) → ∀ i < gs.flatten.length, P (12 * a + i) (gs.flatten.getD i d)
  | [], _, _, _ => fun i hi => by simp at hi
  | g :: gs, a, h, h4 => fun i hi => by
    rw [List.flatten_cons] at hi ⊢
    by_cases hg : i < g.length
    · have := h 0 (by simp) i (by simpa using hg)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hg, ← List.getD_eq_getElem?_getD]
      simpa using this
    · rw [List.length_append] at hi
      have hne : gs ≠ [] := by rintro rfl; simp at hi; omega
      have h0 : g.length = 12 := by simpa using h4 0 (by simpa using List.length_pos_iff.2 hne)
      have := flat12 d gs (a + 1) (fun k hk j hj => by
        have := h (k + 1) (by simpa using hk) j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) (fun k hk => by simpa using h4 (k + 1) (by simpa using hk)) (i - 12) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, h0]
      rwa [show 12 * a + i = 12 * (a + 1) + (i - 12) by omega]

theorem flat_len {α : Type} (f : Nat → Nat) : ∀ (gs : List (List α)) (a : Nat), (∀ g < gs.length, (gs.getD g []).length = f (a + g)) →
    gs.flatten.length = ((List.range' a gs.length).map f).sum
  | [], _, _ => rfl
  | g :: gs, a, h => by
    rw [List.flatten_cons, List.length_append, flat_len f gs (a + 1) fun k hk => by
      have := h (k + 1) (by simpa using hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this]
    have := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at this
    rw [this, List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]

theorem search_in {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k,
    Leaves (fun r => ∀ x, r = some x → x.1 < ctr + fuel) (searchSkipM inp dec ok fuel ctr k)
  | 0, _, _ => lv_pure fun _ h => by cases h
  | fuel + 1, ctr, k => by
    have ih := fun k => lv_mono (search_in inp dec ok fuel (ctr + 1) k) (Q := fun r => ∀ x, r = some x → x.1 < ctr + (fuel + 1)) fun r h x hx => by have := h x hx; omega
    refine lv_bind (lv_true _) fun a _ => ?_
    cases dec a with
    | none => exact ih k
    | some v =>
      dsimp only
      split
      · exact lv_pure fun x hx => by cases hx; dsimp only; omega
      · cases k with
        | zero => exact lv_pure fun _ h => by cases h
        | succ k => exact ih k

/-! ### The search -/

/-- Entries refer to entries of the children. -/
def EOk (X Y : Nat) (es : List PEnt) : Prop := ∀ e ∈ es, InMerkle e.v ∧ e.li < X ∧ e.ri < Y
def QOk (X Y : Nat) (q : List (Nat × Nat)) : Prop := ∀ p ∈ q, p.1 < X ∧ p.2 < Y

def POk : Tr → PSt → Prop
  | .tip r, .tip es => es.length ≤ r ∧ ∀ e ∈ es, InMerkle e.v
  | .join _ _ a b, .join es l r _ q => POk a l ∧ POk b r ∧ EOk l.es.length r.es.length es ∧ QOk l.es.length r.es.length q
  | _, _ => False

theorem EOk.mono {X Y X' Y' : Nat} {es : List PEnt} (h : EOk X Y es) (hx : X ≤ X') (hy : Y ≤ Y') : EOk X' Y' es := fun e he =>
  ⟨(h e he).1, lt_of_lt_of_le (h e he).2.1 hx, lt_of_lt_of_le (h e he).2.2 hy⟩
theorem QOk.mono {X Y X' Y' : Nat} {q : List (Nat × Nat)} (h : QOk X Y q) (hx : X ≤ X') (hy : Y ≤ Y') : QOk X' Y' q := fun p hp =>
  ⟨lt_of_lt_of_le (h p hp).1 hx, lt_of_lt_of_le (h p hp).2 hy⟩
theorem EOk.snoc {X Y : Nat} {es : List PEnt} (h : EOk X Y es) {e : PEnt} (he : InMerkle e.v ∧ e.li < X ∧ e.ri < Y) : EOk X Y (es ++ [e]) := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact he

theorem init_ok : ∀ t : Tr, POk t (PSt.init t)
  | .tip _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | .join _ _ a b => ⟨init_ok a, init_ok b, fun _ h => (by cases h), fun _ h => by cases h⟩

theorem pick_fit : ∀ (t : Tr) (st : PSt) (j : Nat), POk t st → j < st.es.length → Fit t (st.pick j)
  | .tip r, .tip es, j, h, hj => by
    have hj : j < es.length := hj
    refine ⟨?_, lt_of_lt_of_le hj h.1⟩
    rw [← List.getElem_eq_getD (h := hj)]; exact h.2 _ (List.getElem_mem hj)
  | .join _ _ a b, .join es l r _ q, j, h, hj => by
    have hj : j < es.length := hj
    have he := h.2.2.1 _ (List.getElem_mem hj)
    rw [List.getElem_eq_getD default] at he
    exact ⟨he.1, pick_fit a l _ h.1 he.2.1, pick_fit b r _ h.2.1 he.2.2⟩
  | .tip _, .join _ _ _ _ _, _, h, _ => h.elim
  | .join _ _ _ _, .tip _, _, h, _ => h.elim

theorem newP_ok (b : Nat) (X Y : List PEnt) (s : Nat) : QOk X.length Y.length (newP b X Y s) := by
  intro p hp
  unfold newP at hp
  split at hp
  · split at hp
    · cases hp
    · rename_i x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      have := List.mem_range.1 (List.mem_filter.1 hj).1
      exact ⟨(List.getElem?_eq_some_iff.1 hx).1, by dsimp only; omega⟩
  · split at hp
    · cases hp
    · rename_i x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      have := List.mem_range.1 (List.mem_filter.1 hj).1
      exact ⟨by dsimp only; omega, (List.getElem?_eq_some_iff.1 hx).1⟩

theorem ask_ok (c : Ctx) (k i : Nat) (l r : PSt) (p : Nat × Nat) : Leaves (fun e => InMerkle e.v ∧ e.li = p.1 ∧ e.ri = p.2) (askP c k i l r p) :=
  lv_bind (lv_true _) fun a _ => lv_pure ⟨ShrincsGolfCandidate.S2769.Corr.inMerkle_merkleNodeOf a, rfl, rfl⟩
theorem tip_ok (c : Ctx) (k i n : Nat) : Leaves (fun e => InMerkle e.v) (tipP c k i n) := lv_bind (lv_true _) fun a _ => lv_pure (ShrincsGolfCandidate.S2769.Corr.inMerkle_merkleNodeOf a)

/-- A step of a node keeps `POk` and drops no entry. -/
abbrev Grow (t : Tr) (st : PSt) (st' : PSt) : Prop := POk t st' ∧ st.es.length ≤ st'.es.length

structure HOk (a b : Tr) (X Y : Nat) (h : HalfP) : Prop where
  l : POk a h.l
  r : POk b h.r
  lx : X ≤ h.l.es.length
  ry : Y ≤ h.r.es.length
  q : QOk h.l.es.length h.r.es.length h.q

theorem fill_ok {bt : Nat} {a b : Tr} {X Y : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : ∀ st, POk a st → Leaves (fun o => Grow a st o.2) (nl st))
    (hr : ∀ st, POk b st → Leaves (fun o => Grow b st o.2) (nr st)) : ∀ fuel h, HOk a b X Y h → Leaves (fun o => HOk a b X Y o.2) (fillP bt nl nr fuel h)
  | 0, h, H => lv_pure H
  | fuel + 1, h, H => by
    rw [fillP]
    split
    · exact lv_pure H
    split
    · refine lv_bind (hl _ H.l) fun o ho => ?_
      obtain ⟨ok, l'⟩ := o
      have h1 : X ≤ l'.es.length := H.lx.trans ho.2
      cases ok
      · exact lv_pure ⟨ho.1, H.r, h1, H.ry, H.q.mono ho.2 le_rfl⟩
      · exact fill_ok hl hr fuel _ ⟨ho.1, H.r, h1, H.ry, newP_ok _ _ _ _⟩
    · refine lv_bind (hr _ H.r) fun o ho => ?_
      obtain ⟨ok, r'⟩ := o
      have h1 : Y ≤ r'.es.length := H.ry.trans ho.2
      cases ok
      · exact lv_pure ⟨H.l, ho.1, H.lx, h1, H.q.mono le_rfl ho.2⟩
      · exact fill_ok hl hr fuel _ ⟨H.l, ho.1, H.lx, h1, newP_ok _ _ _ _⟩

theorem next_ok (c : Ctx) : ∀ (t : Tr) (k i : Nat) (st : PSt), POk t st → Leaves (fun o => Grow t st o.2) (nextP c t k i st)
  | .tip r, k, i, .tip es, h => by
    rw [nextP]
    split
    · rename_i hn
      refine lv_bind (tip_ok c k i _) fun e he => lv_pure ⟨⟨by rw [List.length_append]; exact hn, fun x hx => ?_⟩, by simp [PSt.es]⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact h.2 x hx
      · rw [List.mem_singleton.1 hx]; exact he
    · exact lv_pure ⟨h, le_rfl⟩
  | .join b n a d, k, i, .join es l r s q, h => by
    rw [nextP]
    split
    · refine lv_bind (fill_ok (X := l.es.length) (Y := r.es.length) (fun st => next_ok c a _ _ st) (fun st => next_ok c d _ _ st) _ _
        ⟨h.1, h.2.1, le_rfl, le_rfl, h.2.2.2⟩) fun o H => ?_
      obtain ⟨ok, ⟨l', r', s', q'⟩⟩ := o
      have he := h.2.2.1.mono H.lx H.ry
      have Hq := H.q
      dsimp only at Hq he ⊢
      split
      · rename_i p q''
        have hp := Hq p (List.mem_cons_self ..)
        exact lv_bind (ask_ok c k i _ _ p) fun e h1 => lv_pure ⟨⟨H.l, H.r, he.snoc ⟨h1.1, h1.2.1 ▸ hp.1, h1.2.2 ▸ hp.2⟩, fun x hx => Hq x (List.mem_cons_of_mem _ hx)⟩, by simp [PSt.es]⟩
      · exact lv_pure ⟨⟨H.l, H.r, he, Hq⟩, le_rfl⟩
    · exact lv_pure ⟨h, le_rfl⟩
  | .tip _, _, _, .join _ _ _ _ _, h => h.elim
  | .join _ _ _ _, _, _, .tip _, h => h.elim

theorem tips_ok (c : Ctx) (k i r : Nat) : ∀ m es, es.length + m ≤ r → (∀ e ∈ es, InMerkle e.v) →
    Leaves (fun o => es.length ≤ o.length ∧ o.length ≤ r ∧ ∀ e ∈ o, InMerkle e.v) (tipsP c k i m es)
  | 0, es, h, he => lv_pure ⟨le_rfl, h, he⟩
  | m + 1, es, h, he => lv_bind (tip_ok c k i _) fun e h1 =>
    lv_mono (tips_ok c k i r m (es ++ [e]) (by simp; omega) fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact he x hx
      · rw [List.mem_singleton.1 hx]; exact h1) fun o ho => ⟨by have := ho.1; simp at this; omega, ho.2⟩

theorem more_ok (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) (hX : X.length ≤ l.es.length) (hY : Y.length ≤ r.es.length) : ∀ fuel es s q,
    EOk l.es.length r.es.length es → QOk l.es.length r.es.length q → Leaves (fun o => es.length ≤ o.length ∧ EOk l.es.length r.es.length o) (moreP c b n k i l r X Y fuel es s q)
  | 0, es, _, _, h, _ => lv_pure ⟨le_rfl, h⟩
  | fuel + 1, es, s, q, h, hq => by
    rw [moreP.eq_def]
    dsimp only
    split
    · exact lv_pure ⟨le_rfl, h⟩
    cases q with
    | cons p q' =>
      have hp := hq p (List.mem_cons_self ..)
      exact lv_bind (ask_ok c k i _ _ p) fun e h1 => lv_mono (more_ok c b n k i l r X Y hX hY fuel (es ++ [e]) s q' (h.snoc ⟨h1.1, h1.2.1 ▸ hp.1, h1.2.2 ▸ hp.2⟩)
        fun x hx => hq x (List.mem_cons_of_mem _ hx)) fun o ho => ⟨by have := ho.1; simp at this; omega, ho.2⟩
    | nil =>
      dsimp only
      split
      · exact more_ok c b n k i l r X Y hX hY fuel es (s + 1) _ h ((newP_ok b X Y s).mono hX hY)
      · exact lv_pure ⟨le_rfl, h⟩

theorem use_ok (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ ps es out, QOk l.es.length r.es.length ps → F.length ≤ es.length → EOk l.es.length r.es.length es →
    (∀ j ∈ out, j < es.length) → Leaves (fun o => F.length ≤ o.1.length ∧ EOk l.es.length r.es.length o.1 ∧ ∀ j ∈ o.2, j < o.1.length) (useP c k i l r F ps es out)
  | [], es, out, _, hF, h, ho => lv_pure ⟨hF, h, ho⟩
  | p :: ps, es, out, hp, hF, h, ho => by
    have hp1 := hp p (List.mem_cons_self ..)
    have hp2 : QOk l.es.length r.es.length ps := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [useP]
    split
    · rename_i j hj
      refine use_ok c k i l r F ps es _ hp2 hF h fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact ho x hx
      · rw [List.mem_singleton.1 hx]; exact lt_of_lt_of_le (List.findIdx?_eq_some_iff_findIdx_eq.1 hj).1 hF
    · refine lv_bind (ask_ok c k i _ _ p) fun e h1 => use_ok c k i l r F ps _ _ hp2 (by simp; omega) (h.snoc ⟨h1.1, h1.2.1 ▸ hp1.1, h1.2.2 ▸ hp1.2⟩) fun x hx => ?_
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hx with hx | hx
      · exact (ho x hx).trans (Nat.lt_succ_self _)
      · rw [List.mem_singleton.1 hx]; exact Nat.lt_succ_self _

theorem pairs_ok {b X Y : Nat} {l r : PSt} {L R : List Nat} (hL : ∀ j ∈ L, j < X) (hR : ∀ j ∈ R, j < Y) : QOk X Y (pairsP b l r L R) := fun p hp => by
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
  exact ⟨hL x hx, hR y (List.mem_filter.1 hy).1⟩

theorem batch_ok (c : Ctx) : ∀ (t : Tr) (k i : Nat) (st : PSt), POk t st → Leaves (fun o => Grow t st o.1 ∧ ∀ j ∈ o.2.2, j < o.1.es.length) (batchP c t k i st)
  | .tip r, k, i, .tip es, h => by
    rw [batchP]
    exact lv_bind (tips_ok c k i r _ es (by have := h.1; omega) h.2) fun o ho => lv_pure ⟨⟨ho.2, ho.1⟩, fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1⟩
  | .join b n a d, k, i, .join es l r s q, h => by
    rw [batchP]
    refine lv_bind (batch_ok c a _ _ l h.1) fun o1 h1 => lv_bind (batch_ok c d _ _ r h.2.1) fun o2 h2 => ?_
    obtain ⟨l', nl, ul⟩ := o1
    obtain ⟨r', nr, ur⟩ := o2
    dsimp only at h1 h2 ⊢
    have hq := h.2.2.2.mono h1.1.2 h2.1.2
    refine lv_bind (more_ok c b n k i l' r' _ _ (List.length_take_le' ..) (List.length_take_le' ..) _ es s q (h.2.2.1.mono h1.1.2 h2.1.2) hq) fun F hF =>
      lv_bind (use_ok c k i l' r' F _ F [] (fun x hx => pairs_ok h1.2 h2.2 x (List.mem_of_mem_take hx)) le_rfl hF.2 fun _ h => by cases h) fun o ho => ?_
    exact lv_pure ⟨⟨⟨h1.1.1, h2.1.1, ho.2.1, hq⟩, hF.1.trans ho.1⟩, fun j hj => ho.2.2 j (List.mem_filter.1 hj).1⟩
  | .tip _, _, _, .join _ _ _ _ _, h => h.elim
  | .join _ _ _ _, _, _, .tip _, h => h.elim

/-- **Shape and range of a search result.** `Leaves` is `Base.PathInv`, so `SimRun.inv` applies. -/
theorem searchP_fit (c : Ctx) (t : Tr) (k : Nat) : Leaves (fun o => ∀ p, o = some p → FitPair t p) (searchP c t k) := by
  cases t with
  | tip r => exact lv_pure fun _ h => by cases h
  | join b n a d =>
    rw [searchP]
    refine lv_bind (fill_ok (X := 0) (Y := 0) (fun st => next_ok c a _ _ st) (fun st => next_ok c d _ _ st) _ _
      ⟨init_ok a, init_ok d, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩) fun o H => ?_
    obtain ⟨ok, ⟨l, r, s, q⟩⟩ := o
    dsimp only
    split
    · rename_i p q' _
      have hp := H.q p (List.mem_cons_self ..)
      refine lv_pure ?_
      rintro _ ⟨⟩
      exact ⟨pick_fit a _ _ H.l hp.1, pick_fit d _ _ H.r hp.2⟩
    · refine lv_bind (batch_ok c a _ _ l H.l) fun o1 h1 => lv_bind (batch_ok c d _ _ r H.r) fun o2 h2 => lv_pure fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hp
      have := pairs_ok h1.2 h2.2 x (List.mem_of_head? hx)
      exact ⟨pick_fit a _ _ h1.1.1 this.1, pick_fit d _ _ h2.1.1 this.2⟩

/-- Shape and range of the pairs of a joint search. -/
def JointFit (U : WordFn) : Prop := ∀ c A t k, Leaves (fun o => ∀ p a, o = some (p, a) → FitPair t p) (U c A t k)

theorem off_ok (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat), Leaves (fun o => ∀ p a, o = .inl (some (p, a)) → p ∈ ps) (offP c A k l r ps n j)
  | [], _, _ => lv_pure fun _ _ h => by cases h
  | q :: ps, n, j => by
    rw [offP]
    refine lv_bind (lv_true _) fun a _ => ?_
    split
    · exact lv_pure fun _ _ h => by cases h; exact List.mem_cons_self
    split
    · exact lv_pure fun _ _ h => by cases h
    · exact lv_mono (off_ok c A k l r ps _ _) fun _ h p a e => List.mem_cons_of_mem _ (h p a e)

theorem restUP_fit (c : Ctx) (A : Judge) (b : Nat) {tl tr : Tr} (m k n j : Nat) {h : HalfP} (H : HOk tl tr 0 0 h) :
    Leaves (fun o => ∀ p a, o = some (p, a) → FitPair (.join b m tl tr) p) (restUP c A b tl tr k n j h) := by
  rw [restUP]
  split
  · exact lv_pure fun _ _ h => by cases h
  refine lv_bind (batch_ok c tl _ _ h.l H.l) fun o1 h1 => lv_bind (batch_ok c tr _ _ h.r H.r) fun o2 h2 => lv_bind (off_ok c A k _ _ _ n j) fun x hx => ?_
  rcases x with (_ | ⟨p, a⟩) | y
  · exact lv_pure fun _ _ h => by cases h
  · refine lv_pure ?_
    rintro _ _ ⟨⟩
    have := pairs_ok h1.2 h2.2 p (List.mem_filter.1 (hx p a rfl)).1
    exact ⟨pick_fit tl _ _ h1.1.1 this.1, pick_fit tr _ _ h2.1.1 this.2⟩
  · exact lv_pure fun _ _ h => by cases h

theorem tryP_fit (c : Ctx) (A : Judge) (b : Nat) {tl tr : Tr} (m k : Nat) : ∀ (f n j : Nat) (h : HalfP), HOk tl tr 0 0 h →
    Leaves (fun o => ∀ p a, o = some (p, a) → FitPair (.join b m tl tr) p) (tryP c A b tl tr k f n j h)
  | 0, _, _, _, _ => lv_pure fun _ _ h => by cases h
  | f + 1, n, j, h, H => by
    rw [tryP]
    refine lv_bind (fill_ok (X := 0) (Y := 0) (fun st => next_ok c tl _ _ st) (fun st => next_ok c tr _ _ st) _ _ H) fun o H' => ?_
    obtain ⟨ok, h'⟩ := o
    dsimp only at H' ⊢
    split
    · refine lv_bind (off_ok c A k _ _ _ n j) fun x hx => ?_
      rcases x with (_ | ⟨p, a⟩) | ⟨n', j'⟩
      · exact lv_pure fun _ _ h => by cases h
      · refine lv_pure fun q a' e => ?_
        split at e
        · cases e
        · cases e
          have := H'.q p (hx p a rfl)
          exact ⟨pick_fit tl _ _ H'.l this.1, pick_fit tr _ _ H'.r this.2⟩
      · exact tryP_fit c A b m k f n' j' _ ⟨H'.l, H'.r, H'.lx, H'.ry, fun _ h => by cases h⟩
    · exact restUP_fit c A b m k n j H'

theorem fullUP_fit : JointFit fullUP := fun c A t k => by
  cases t with
  | tip r => exact lv_pure fun _ _ h => by cases h
  | join b n a d => exact tryP_fit c A b n k _ _ _ _ ⟨init_ok a, init_ok d, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩

/-- The search of the sign program. -/
theorem again_fit : JointFit (againU fullUP) := fun c A t k => by
  refine lv_bind (fullUP_fit c A t k) fun o h => ?_
  rcases o with _ | ⟨q, a⟩
  · exact lv_pure fun _ _ h => by cases h
  · exact lv_bind (lv_true _) fun _ _ => lv_pure fun p b e => by cases e; exact h q a rfl

/-! ### Few-time layer -/

theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed; split
  · exact ShrincsGolfCandidate.S2769.Corr.inStep1_step1NodeOf a
  · exact chain_step1 (ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a)

theorem ftsChain_step1 (pos r ow d idx : Nat) : ∀ n st nd, InStep1 nd → Leaves InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)

theorem ftsChain_in (pos r ow d idx : Nat) : ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) → Leaves InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => lv_pure (h rfl)
  | n + 1, st, _, _, h2 => lv_bind (lv_query _ fun _ => trivial) fun a _ =>
      ftsChain_in pos r ow d idx n (st + 1) _ (fun hn => by
        unfold ftsRed; rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]; exact ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a) fun h => by have := h2 h; omega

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

def GroupIn (g : List Node) : Prop := ∀ n ∈ g, InChain n
def RowIn (mg : List (List Node)) : Prop := ∀ g ∈ mg, GroupIn g

theorem group_in (pos r t : Nat) (tp : Node × Node) : Leaves GroupIn (ftsGroupM pos r t tp) := by
  unfold ftsGroupM
  split
  · refine lv_bind (lv_true _) fun hs _ => lv_pure fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact inChain_smValue _ j
  · exact lv_mono (lv_seq' (P := InChain) 0 _ _ fun _ =>
      lv_bind (lv_true _) fun a _ => lv_pure (ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a)) fun _ h => h.2

theorem row_in (pos r : Nat) (tops : List (Node × Node)) : Leaves RowIn (ftsMergeRowM pos r tops) := by
  unfold ftsMergeRowM
  split
  · exact lv_mono (lv_seq' [] _ _ fun t => group_in pos r t _) fun _ h => h.2
  · exact lv_pure fun _ h => by cases h

theorem ftsLeaves_in (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (hm : RowIn mg) (e : Nat) :
    Leaves (fun L => ∀ x ∈ L, InChain x.1 ∧ InStep1 x.2) (ftsLeavesM seed pos r ow tops mg e) := by
  unfold ftsLeavesM
  split
  · exact lv_bind (lv_true _) fun a _ => lv_bind (lv_true _) fun b _ => lv_mono (lv_seq' 0 _ _ fun j => ftsGuard_in _ _ _ _ _ (seed_in _)) fun _ h => h.2
  split
  · refine lv_pure fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have hg : GroupIn (mg.getD (child r ow j) []) := by
      by_cases hj : child r ow j < mg.length
      · rw [List.getD_eq_getElem _ _ hj]; exact hm _ (List.getElem_mem hj)
      · rw [List.getD_eq_default _ _ (by omega)]; exact fun _ h => by cases h
    exact ⟨getD_in zero_chain hg _, chain_step1 zero_chain⟩
  · exact lv_mono (lv_seq' 0 _ _ fun j => lv_bind (lv_true _) fun a _ => lv_pure ⟨ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a, chain_step1 zero_chain⟩) fun _ h => h.2

theorem ftsClimbM_succ (pos r ow lf : Nat) (ds : List Nat) (d : Nat) (cur : List Node) : ftsClimbM pos r ow lf ds (d + 1) cur =
    (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0 >>= fun ch =>
      (if d = 0 then pure (ch.map Prod.fst)
        else seqM (fun p => ftsNodeM pos r ow d p ((ch.map Prod.fst).getD (2 * p) 0) ((ch.map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) >>= fun nxt =>
      ftsClimbM pos r ow lf ds d nxt >>= fun t => pure (t.1, t.2 ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])) := by
  rw [ftsClimbM]; congr 1; funext ch; dsimp only; split_ifs <;> rfl

theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) : Leaves InChain (ftsNodeM pos r ow d idx a b) := lv_bind (lv_true _) fun v _ => lv_pure (ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf v)

theorem ftsClimb_in (pos r ow lf : Nat) (ds : List Nat) : ∀ d cur, (∀ x ∈ cur, InChain x) → (r = 14 → d ≤ 2) →
    Leaves (fun o => o.2.length = d ∧ ∀ x ∈ o.2, InChain x) (ftsClimbM pos r ow lf ds d cur)
  | 0, _, _, _ => lv_pure ⟨rfl, fun _ h => by cases h⟩
  | d + 1, cur, h, hd => by
    rw [ftsClimbM_succ]
    refine lv_bind (lv_seq' 0 _ _ fun j => ftsSave_in _ _ _ _ _ _ _ (getD_in zero_chain h j) fun h' => by have := hd h'.1; omega) fun ch hch => ?_
    refine lv_bind (P := fun n => ∀ x ∈ n, InChain x) ?_ fun nxt hn =>
      lv_bind (ftsClimb_in pos r ow lf ds d nxt hn (fun h' => by have := hd h'; omega)) fun o ho => lv_pure ⟨by simp [ho.1], fun x hx => ?_⟩
    · split
      · refine lv_pure fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hch.2 y hy).1
      · exact lv_mono (lv_seq' 0 _ _ fun p => ftsNode_in _ _ _ _ _ _ _) fun _ h => h.2
    · rcases List.mem_append.1 hx with hx | hx
      · exact ho.2 x hx
      · rw [List.mem_singleton.1 hx]
        generalize lf / 2 ^ (roundL r - 1 - d) ^^^ 1 = i
        by_cases hi : i < ch.length
        · rw [← List.getElem_eq_getD (h := hi)]; exact (hch.2 _ (List.getElem_mem hi)).2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact zero_chain

theorem ftsOwner_in (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (hm : RowIn mg) (lf : Nat) (ds : List Nat) (ow : Nat) :
    Leaves (fun o => InStep1 o.2.1 ∧ o.2.2.length = roundL r ∧ ∀ x ∈ o.2.2, InChain x) (ftsOwnerM seed pos r tops mg lf ds ow) := by
  refine lv_bind (ftsLeaves_in _ _ _ _ _ mg hm _) fun L hL => lv_bind (ftsClimb_in _ _ _ _ _ _ _ ?_ ?_) fun o ho => lv_pure ⟨?_, ho⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hL y hy).1
  · rintro rfl; decide
  · change InStep1 (L.getD lf 0).2
    by_cases hi : lf < L.length
    · rw [← List.getElem_eq_getD (h := hi)]; exact (hL _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact chain_step1 zero_chain

/-- Owners of the digest lie below the owner counts (`CodeW` owners). -/
theorem gd_owner_lt (gd : GoodDigest) {r : Nat} (_hr : r < 15) : gd.owner r < nOwners gd.pos.U r := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U
    have : gd.pos.uLog = 4 ∨ gd.pos.uLog = 5 ∨ gd.pos.uLog = 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega
    rcases this with h | h | h <;> rw [h] <;> decide
  obtain ⟨h0, h1, h2⟩ := CodeW.Mean.owner_lt hU gd.ch
  unfold GoodDigest.owner nOwners
  rcases r with _ | _ | r
  · simpa using h0
  · rw [if_neg (by omega), if_pos rfl]; exact lt_min h1 (h2 1)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h2 _

/-- Edges of the first `n` rounds. -/
def eLen : Nat → Nat
  | 0 => 0
  | r + 1 => eLen r + roundL r

theorem ftsRounds_in (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, n ≤ 15 →
    Leaves (fun o => InStep1 o.2.1 ∧ o.2.2.length = eLen n ∧ ∀ x ∈ o.2.2, InChain x) (ftsRoundsM seed gd n tops)
  | 0, _, _ => lv_pure ⟨chain_step1 zero_chain, rfl, fun _ h => by cases h⟩
  | r + 1, tops, hn => by
    refine lv_bind (row_in gd.pos.nat r tops) fun mg hm => ?_
    refine lv_bind (lv_seq' ((0, 0), 0, []) _ _ fun ow => ftsOwner_in seed gd.pos.nat r tops mg hm (gd.ch.leaf r) (gd.ch.digits r) ow) fun os hos => ?_
    have ho : gd.owner r < os.length := hos.1 ▸ gd_owner_lt gd (r := r) (by omega)
    have hq := hos.2 _ (List.getElem_mem ho)
    rw [List.getElem_eq_getD ((0, 0), 0, [])] at hq
    refine lv_bind (ftsRounds_in seed gd r _ (by omega)) fun t ht => lv_pure ⟨?_, ?_, ?_⟩
    · dsimp only; split
      · exact hq.1
      · exact ht.1
    · simp only [List.length_append, ht.2.1, hq.2.1, eLen]
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact ht.2.2 x hx
      · exact hq.2.2 x hx

/-! ### Ways down a chosen tree -/

/-- Nonces of the nonce node at the end of the way `bs`. -/
def wayR : Tr → List Bool → Option Nat
  | .tip r, [] => some r
  | .join _ _ a b, x :: xs => wayR (if x then b else a) xs
  | _, _ => none

theorem path_fit : ∀ (bs : List Bool) (t : Tr) (x : VT) (R : Nat), Fit t x → wayR t bs = some R → (x.path bs).1.length = bs.length ∧ (∀ y ∈ (x.path bs).1, InMerkle y) ∧ (x.path bs).2 < R
  | [], .tip r, .low v n, R, h, hw => by cases hw; exact ⟨rfl, fun _ h => (by cases h), h.2⟩
  | [], .join _ _ _ _, _, _, _, hw => by cases hw
  | _ :: _, .tip _, _, _, _, hw => by cases hw
  | _, .tip _, .up _ _ _, _, h, _ => h.elim
  | _, .join _ _ _ _, .low _ _, _, h, _ => h.elim
  | b :: bs, .join _ _ t1 t2, .up v x y, R, h, hw => by
    have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
      cases t <;> cases x <;> first | exact h.1 | exact h.elim
    cases b
    · have ih := path_fit bs t1 x R h.2.1 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact vl _ _ h.2.2
    · have ih := path_fit bs t2 y R h.2.2 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact vl _ _ h.2.1

theorem open_fit {t : Tr} {p : VT × VT} {bs : List Bool} {R : Nat} (h : FitPair t p) (hw : wayR t bs = some R) :
    (openPair p bs).1.length = bs.length ∧ (∀ y ∈ (openPair p bs).1, InMerkle y) ∧ (openPair p bs).2 < R := by
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 =>
    cases bs with
    | nil => cases hw
    | cons x xs => exact path_fit (x :: xs) (.join b n t1 t2) (.up 0 p.1 p.2) R ⟨by decide, h.1, h.2⟩ hw

private theorem way_bitsOn (t : Tr) (bs : List Bool) :
    wayR t bs = (ShrincsGolfCandidate.S2769.Corr.bitsOn t bs).map Prod.fst := by
  induction bs generalizing t with
  | nil => cases t <;> rfl
  | cons b bs ih =>
    cases t with
    | tip => rfl
    | join k n a c =>
      rw [wayR, ShrincsGolfCandidate.S2769.Corr.bitsOn, ih]
      cases ShrincsGolfCandidate.S2769.Corr.bitsOn (if b then c else a) bs <;> rfl

theorem way_ht : ∀ l < 4, ∀ lf < htN l, wayR (htShape l) (leafRoute l lf) = some (mNonce l) := by
  intro l hl lf hf
  rw [way_bitsOn, ShrincsGolfCandidate.S2769.Corr.bits_ht l hl lf hf]
  rfl

theorem way_fts : ∀ u < 7, 4 ≤ u → ∀ i < 2 ^ u, wayR (ftsShape u) (route u i) = some (mNonce 4) := by
  intro u hu h4 i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h4
  rw [way_bitsOn, ShrincsGolfCandidate.S2769.Corr.bits_fts k (by omega) i hi]
  rfl
theorem route_len (n i : Nat) : (route n i).length = n := by simp [route]

/-- What a successful few-time layer returns. -/
structure FtsFine (u : Nat) (f : FtsOut) : Prop where
  g : InStep1 f.guard
  el : f.edges.length = 46
  e : ∀ x ∈ f.edges, InChain x
  pl : f.path.length = u
  p : ∀ x ∈ f.path, InMerkle x
  n : f.nonce < mNonce 4

theorem uLog_le (p : HTPos) : 4 ≤ p.uLog ∧ p.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega

theorem ftsSign_in (seed : BitVec 128) (gd : GoodDigest) : Leaves (fun o => ∀ f, o = some f → FtsFine gd.pos.uLog f) (ftsSignS searchP seed gd) := by
  refine lv_bind (ftsRounds_in seed gd ROUNDS [] (by decide)) fun o ho => lv_bind (searchP_fit _ _ _) fun t ht => lv_pure fun f hf => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
  have hu := uLog_le gd.pos
  have := open_fit (ht p hp) (way_fts _ (by omega) hu.1 (gd.owner 0) (gd_owner_lt gd (r := 0) (by decide)))
  exact ⟨ho.1, ho.2.1, ho.2.2, this.1.trans (route_len _ _), this.2.1, this.2.2⟩

/-- The few-time top with offers (2,760). -/
theorem ftsOffer_in (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    Leaves (fun o => ∀ f d, o = some (f, d) → FtsFine gd.pos.uLog f) (ftsOfferU fullUP seed gd sib) := by
  refine lv_bind (ftsRounds_in seed gd ROUNDS [] (by decide)) fun o ho => lv_bind (fullUP_fit _ _ _ _) fun t ht => lv_pure fun f d hf => ?_
  obtain ⟨⟨p, a⟩, hp, e⟩ := Option.map_eq_some_iff.1 hf
  cases e
  have hu := uLog_le gd.pos
  have := open_fit (ht p a hp) (way_fts _ (by omega) hu.1 (gd.owner 0) (gd_owner_lt gd (r := 0) (by decide)))
  exact ⟨ho.1, ho.2.1, ho.2.2, this.1.trans (route_len _ _), this.2.1, this.2.2⟩

/-! ### Hypertree -/

theorem htChain_in (l tree lf ch : Nat) : ∀ n st nd, InChain nd → Leaves InChain (htChainM l tree lf ch st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => htChain_in l tree lf ch n (st + 1) _ (ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a)

/-- Opened chain values of one leaf. -/
def ChOk (l : Nat) (cs : List Node) : Prop := cs.length = htL l ∧ ∀ x ∈ cs, InChain x

theorem foldChain_in (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, InChain nd → Leaves InChain (Scheme.Fold.foldChainM l tree lf ch es st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => foldChain_in l tree lf ch es n (st + 1) _ (ShrincsGolfCandidate.S2769.Corr.inChain_chainNodeOf a)
theorem foldA_add (l : Nat) : Fold.foldA l + 3 = htL l := by
  unfold Fold.foldA; unfold htL; split <;> rfl

theorem leafFin_in (l tree lf : Nat) (a : BitVec 256) : Leaves (InLeaf l) (Fold.leafFinM l tree lf a) := by
  unfold Fold.leafFinM; cases DBL l
  · exact lv_pure (inLeaf_leafNodeOf _ _)
  · exact lv_bind (lv_true _) fun b _ => lv_pure (inLeaf_leafNodeOf _ _)

theorem htLeaf_in (l tree lf : Nat) (co ds : List Nat) : Leaves (fun r => InLeaf l r.1 ∧ ChOk l r.2) (htLeafM l tree lf co ds) := by
  refine lv_bind (lv_seq' (P := fun x => InChain x.1 ∧ InChain x.2) 0 _ _ fun c => lv_bind (htChain_in _ _ _ _ _ _ _ (start_in _ _ _)) fun m hm =>
    lv_bind (htChain_in _ _ _ _ _ _ _ hm) fun f hf => lv_pure ⟨hf, hm⟩) fun cs hcs => ?_
  refine lv_bind (lv_seq' (P := fun x => InChain x.1 ∧ InChain x.2) 0 _ _ fun c => lv_bind (foldChain_in _ _ _ _ _ _ _ _ (start_in _ _ _)) fun m hm =>
    lv_bind (foldChain_in _ _ _ _ _ _ _ _ hm) fun f hf => lv_pure ⟨hf, hm⟩) fun ts hts => lv_bind (lv_true _) fun a _ =>
      lv_bind (leafFin_in l tree lf a) fun nd hnd => lv_pure ⟨hnd, by rw [List.length_map, List.length_append, hcs.1, hts.1, foldA_add], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hy with hy | hy
  · exact (hcs.2 y hy).2
  · exact (hts.2 y hy).2

theorem grps (l : Nat) (hl : l < 4) : ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum = htN l ∧ ∀ g, g + 1 < nGrps l → grpLeaves l g = 12 := by
  refine ⟨by interval_cases l <;> decide +kernel, fun g hg => ?_⟩
  unfold nGrps at hg; unfold grpLeaves; omega

theorem htLeaves_in (seed : BitVec 128) (l tree : Nat) (hl : l < 4) (pre : Option Pre) (ds : List Nat) (hp : ∀ p, pre = some p → InLeaf l p.nd) :
    Leaves (fun r => r.length = htN l ∧ ∀ i < htN l, InLeaf l (r.getD i (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ i) → ChOk l (r.getD i (0, [])).2))
      (htLeavesM seed l tree pre ds) := by
  have key : ∀ g co, Leaves (fun r : List (Node × List Node) => r.length = grpLeaves l g ∧ ∀ j < grpLeaves l g,
      InLeaf l (r.getD j (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ 12 * g + j) → ChOk l (r.getD j (0, [])).2))
      (seqM (fun j => match pre with
        | some p => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds
        | none => htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) := fun g co => by
    refine lv_mono (lv_seq (P := fun j r => InLeaf l r.1 ∧ ((∀ p, pre = some p → p.lf ≠ 12 * g + j) → ChOk l r.2)) (0, []) _ _ fun j _ _ => ?_)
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
    InLeaf l (r.getD j (0, [])).1 ∧ ((∀ p, pre = some p → p.lf ≠ 12 * g + j) → ChOk l (r.getD j (0, [])).2)) [] _ _ fun g _ _ => ?_) fun gs hgs => lv_pure ?_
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
    have := flat12 (P := fun i r => InLeaf l r.1 ∧ ((∀ p, pre = some p → p.lf ≠ i) → ChOk l r.2)) (0, []) gs 0
      (fun g h j hj => by rw [hgs.1] at h; have := hgs.2 g h; rw [this.1] at hj; simpa using this.2 j hj)
      (fun g h => by rw [hgs.1] at h; rw [(hgs.2 g (by omega)).1, Nat.zero_add]; exact hg.2 g h) i (h1 ▸ hi)
    simpa using this

/-- What a whole tree returns. -/
structure TreeFine (l : Nat) (pre : Option Pre) (r : TreeOut) : Prop where
  len : r.nds.length = htN l
  nds : ∀ x ∈ r.nds, InLeaf l x
  mids : ∀ i < htN l, (∀ p, pre = some p → p.lf ≠ i) → ChOk l (r.mids.getD i [])
  top : ∀ p, r.top = some p → FitPair (htShape l) p

theorem htTree_in (seed : BitVec 128) (l tree : Nat) (hl : l < 4) (pre : Option Pre) (ds : List Nat) (hp : ∀ p, pre = some p → InLeaf l p.nd) :
    Leaves (TreeFine l pre) (htTreeS searchP seed l tree pre ds) := by
  refine lv_bind (htLeaves_in seed l tree hl pre ds hp) fun L hL => lv_bind (searchP_fit _ _ _) fun t ht => lv_pure ⟨by simp [hL.1], fun x hx => ?_, fun i hi h => ?_, ht⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_getD (d := (0, [])) hy
    exact (hL.2 i (hL.1 ▸ hi)).1
  · have hi' : i < L.length := hL.1 ▸ hi
    have := (hL.2 i hi).2 h
    rw [← List.getElem_eq_getD (h := hi')] at this
    dsimp only
    rw [← List.getElem_eq_getD (h := by simpa using hi'), List.getElem_map]
    exact this

/-! ### Layers -/

/-- What a successful layer returns. -/
structure Fine (t3 : Scheme.Top) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : o.ctr < htMaxCtr l
  nonce : o.nonce < mNonce l
  ch : ChOk l o.chains
  pl : o.path.length = pathLen l (p.leafAt l)
  path : ∀ x ∈ o.path, InMerkle x
  top : l = 3 → o.path = (authPath 3 (p.leafAt 3) t3.nds t3.pair).1
  a0 : InLeaf l (o.path.getD 0 0)

theorem inLeaf_zero (l : Nat) : InLeaf l 0 := by unfold InLeaf LEAF_RADIX; cases DBL l <;> decide

theorem auth_head {l lf : Nat} {nds : List Node} (hn : ∀ x ∈ nds, InLeaf l x) (q : VT × VT) : InLeaf l ((authPath l lf nds q).1.getD 0 0) :=
  getD_in (inLeaf_zero l) hn _

theorem leaf_lt (p : HTPos) : ∀ l < 4, p.leafAt l < htN l := Bind.leafAt_lt p

theorem auth_fit {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) {nds : List Node} (hn : ∀ x ∈ nds, InMerkle x) {q : VT × VT} (hq : FitPair (htShape l) q) :
    (authPath l lf nds q).1.length = pathLen l lf ∧ (∀ x ∈ (authPath l lf nds q).1, InMerkle x) ∧ (authPath l lf nds q).2 < mNonce l := by
  have h := open_fit hq (way_ht l hl lf hlf)
  have hp : 1 ≤ pathLen l lf := by have := Bind2.lvls_len l lf; omega
  refine ⟨?_, fun x hx => ?_, h.2.2⟩
  · change (openPair q (leafRoute l lf)).1.length + 1 = _
    rw [h.1, leafRoute, route_len]; omega
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact getD_in (by decide) hn _
    · exact h.2.1 x hx

/-- The word of the counter search. -/
theorem ctr_in (p : HTPos) (sib : Node) (msg : Node × Node) : Leaves (fun r => ∀ x, r = some x → x.1 < htMaxCtr 0) (ctrM p sib msg) :=
  lv_mono (search_in _ _ _ _ _ _) fun r hr x hx => by simpa using hr x hx

theorem sib_in (seed : BitVec 128) (t3 : Scheme.Top) (h3 : ∀ x ∈ t3.nds, InLeaf 3 x) (p : HTPos) (l : Nat) : Leaves (fun r => InLeaf l r.nd ∧ r.lf = p.leafAt l ^^^ 1) (sibM seed t3 p l) := by
  unfold sibM
  split
  · rename_i h; subst h; exact lv_pure ⟨getD_in (by decide) h3 _, rfl⟩
  · exact lv_bind (lv_true _) fun co _ => lv_bind (htLeaf_in _ _ _ _ _) fun s hs => lv_pure ⟨hs.1, rfl⟩

theorem tree_in {U : WordFn} (hU : JointFit U) (seed : BitVec 128) (t3 : Scheme.Top) (p : HTPos) {l ctr : Nat} (hl : l < 3) {pre up : Pre} (hp : InLeaf l pre.nd ∧ pre.lf = p.leafAt l ^^^ 1) (ds : List Nat)
    (hc : ctr < htMaxCtr l) : Leaves (fun r => ∀ o d, r = .inr (o, d) → Fine t3 p l o) (signTreeS U seed p l ctr pre up ds) := by
  have hlf := leaf_lt p l (by omega)
  unfold signTreeS htTreeU
  simp only [bind_assoc, pure_bind]
  refine lv_bind (htLeaves_in seed l _ (by omega) (some pre) ds fun q hq => by cases hq; exact hp.1) fun L hL => lv_bind (hU _ _ _ _) fun t ht => ?_
  rcases t with _ | ⟨q, a⟩
  · exact lv_pure fun _ _ h => by cases h
  refine lv_pure ?_
  rintro _ _ ⟨⟩
  have hnl : ∀ x ∈ L.map Prod.fst, InLeaf l x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_getD (d := (0, [])) hy
    exact (hL.2 i (hL.1 ▸ hi)).1
  have hn : ∀ x ∈ L.map Prod.fst, InMerkle x := fun x hx => (hnl x hx).inMerkle
  have ha := auth_fit (by omega) hlf hn (ht q a rfl)
  have hi' : p.leafAt l < L.length := hL.1 ▸ hlf
  have hm := (hL.2 _ hlf).2 fun q hq => by cases hq; rw [hp.2]; exact Red.xor_one_ne _
  rw [← List.getElem_eq_getD (h := hi')] at hm
  refine ⟨hc, ha.2.2, ?_, ha.1, ha.2.1, fun h => absurd h (by omega), auth_head hnl _⟩
  dsimp only
  rw [← List.getElem_eq_getD (h := by simpa using hi'), List.getElem_map]
  exact hm

/-- A resumed chain may take zero steps, so every checkpoint used as a start must fit. -/
def CacheRange (t3 : Scheme.Top) := ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7,
  InChain (Sparse.read (t3.cache.getD lf []) c k)

theorem sparseOpen_in (t3 : Scheme.Top) (cache : CacheRange t3) (lf : Nat) (hl : lf < htN 3) (ds : List Nat) :
    Leaves (ChOk 3) (Sparse.openM lf (t3.cache.getD lf []) ds) := by
  unfold Sparse.openM
  refine lv_mono (lv_seq (P := fun _ => InChain) 0 _ _ ?_) ?_
  · intro j _ hj
    rw [Nat.zero_add] at hj
    have h := cache lf hl j hj ((htW 3 - 1 - ds.getD j 0) / 8) (by change (43 - 1 - _)/8 < 7; omega)
    simp only [Sparse.resumeM]
    split
    · exact htChain_in _ _ _ _ _ _ _ h
    · exact foldChain_in _ _ _ _ _ _ _ _ h
  · intro xs hx
    refine ⟨hx.1,fun x he => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_getD (d := 0) he
    exact hx.2 i (by rw [← hx.1]; exact hi)

theorem top_in (seed : BitVec 128) (t3 : Scheme.Top) (h3 : ∀ x ∈ t3.nds, InLeaf 3 x) (h3' : FitPair (htShape 3) t3.pair) (cache : CacheRange t3) (p : HTPos) (ds : List Nat) : Leaves (Fine t3 p 3) (signTopM seed t3 p ds) := by
  have ha := auth_fit (by decide) (leaf_lt p 3 (by decide)) (fun x hx => (h3 x hx).inMerkle) h3'
  exact lv_bind (sparseOpen_in t3 cache _ (leaf_lt p 3 (by decide)) ds) fun cs hcs => lv_pure ⟨Nat.one_pos, ha.2.2, hcs, ha.1, ha.2.1, fun _ => rfl, auth_head h3 _⟩

abbrev oZ : LayerOut := ⟨0, 0, [], [], (0, 0)⟩

theorem rest_in {U : WordFn} (hU : JointFit U) (seed : BitVec 128) (t3 : Scheme.Top) (h3 : ∀ x ∈ t3.nds, InLeaf 3 x) (h3' : FitPair (htShape 3) t3.pair) (cache : CacheRange t3) (p : HTPos) : ∀ n l ctr pre ds, l + n = 3 →
    ctr < htMaxCtr l → InLeaf l pre.nd ∧ pre.lf = p.leafAt l ^^^ 1 →
    Leaves (fun r => ∀ os, r = .inr os → ∀ j < n + 1, Fine t3 p (l + j) (os.getD j oZ)) (signRestS U seed t3 p n l ctr pre ds)
  | 0, l, _, _, ds, hn, _, _ => by
    obtain rfl : l = 3 := by omega
    rw [signRestS]
    refine lv_bind (top_in seed t3 h3 h3' cache p ds) fun o ho => lv_pure ?_
    rintro _ ⟨⟩ j hj
    obtain rfl : j = 0 := by omega
    exact ho
  | n + 1, l, ctr, pre, ds, hn, hc, hp => by
    rw [signRestS]
    refine lv_bind (sib_in seed t3 h3 p (l + 1)) fun up hup => lv_bind (tree_in hU seed t3 p (by omega) hp ds hc) fun r hr => ?_
    rcases r with c | ⟨o, d⟩
    · exact lv_pure fun _ h => by cases h
    refine lv_bind (rest_in hU seed t3 h3 h3' cache p n (l + 1) 0 up d (by omega) (Nat.one_pos) hup) fun r' hr' => ?_
    rcases r' with k | os
    · exact lv_pure fun _ h => by cases h
    refine lv_pure ?_
    rintro _ ⟨⟩ j hj
    cases j with
    | zero => exact hr o d rfl
    | succ j => have := hr' os rfl j (by omega); rwa [show l + 1 + j = l + (j + 1) by omega] at this

theorem layers_in {U : WordFn} (hU : JointFit U) (seed : BitVec 128) (t3 : Scheme.Top) (h3 : ∀ x ∈ t3.nds, InLeaf 3 x) (h3' : FitPair (htShape 3) t3.pair) (cache : CacheRange t3) (p : HTPos) (msg : Node × Node) :
    Leaves (fun r => ∀ os, r = .inr os → ∀ j < 4, Fine t3 p j (os.getD j oZ)) (signLayersS U seed t3 p msg) := by
  rw [signLayersS]
  refine lv_bind (sib_in seed t3 h3 p 0) fun s0 hs => lv_bind (ctr_in p _ _) fun r hr => ?_
  rcases r with _ | ⟨ctr, d0⟩
  · exact lv_pure fun _ h => by cases h
  · refine lv_mono (rest_in hU seed t3 h3 h3' cache p 3 0 ctr s0 d0 rfl (hr _ rfl) hs) fun r h os e j hj => ?_
    have := h os e j hj
    rwa [Nat.zero_add] at this

/-- The layers of 2,760: the message call of the accepted pair once more, then trees 0 to 2 and layer 3. -/
theorem layers60_in {U : WordFn} (hU : JointFit U) (seed : BitVec 128) (t3 : Scheme.Top) (h3 : ∀ x ∈ t3.nds, InLeaf 3 x) (h3' : FitPair (htShape 3) t3.pair) (cache : CacheRange t3) (p : HTPos)
    (s0 : Pre) (d0 : List Nat) (msg : Node × Node) (hs : InLeaf 0 s0.nd ∧ s0.lf = p.leafAt 0 ^^^ 1) :
    Leaves (fun r => ∀ os, r = .inr os → ∀ j < 4, Fine t3 p j (os.getD j oZ)) (signLayers60S U seed t3 p s0 d0 msg) := by
  unfold signLayers60S againS0
  refine lv_bind (lv_bind (lv_true _) fun _ _ => lv_pure (Q := fun _ => True) trivial) fun _ _ => ?_
  refine lv_mono (rest_in hU seed t3 h3 h3' cache p 3 0 0 s0 d0 rfl (by decide) hs) fun r h os e j hj => ?_
  have := h os e j hj
  rwa [Nat.zero_add] at this

/-! ### The signature -/

section
variable {t3 : Scheme.Top} {gd : GoodDigest} (r : MRVal) {f : FtsOut} {o : Nat → LayerOut} (hf : FtsFine gd.pos.uLog f) (ho : ∀ l < 4, Fine t3 gd.pos l (o l))

include ho in
theorem blkLen {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := (ho l hl).pl
  unfold blk layLen
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]
  · rw [List.length_drop, e]; omega
include ho in
theorem blkGetD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blkLen ho hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD, Nat.add_comm]

include hf ho in
theorem sentLay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) hf.pl (fun _ _ => rfl) (fun l hl => blkLen ho hl) hl hj, blkGetD ho hl hj]
include hf in
theorem sentFts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [hf.pl]; exact hj)

include hf in
theorem sigEdge {i : Nat} (hi : i < 46) : (mkSig r gd.pos f o).chainLike (1 + i) = f.edges.getD i 0 := by
  have hn : i < N_CHAINS := hi.trans (by decide)
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [hf.el]; exact hi)
include hf ho in
theorem sigChain {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL hf.el (fun _ _ => rfl) (fun l hl => (ho l hl).ch.1) hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

include hf ho in
theorem sent_in : ∀ x ∈ sentNodes f o, InMerkle x := fun x hx => by
  have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
    unfold blk at hx
    split_ifs at hx with h3
    · exact (ho 3 (by decide)).path x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    · exact (ho l hl).path x (List.mem_of_mem_drop hx)
  rw [sent_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  exacts [hf.p x hx, hb 0 (by decide) x hx, hb 1 (by decide) x hx, hb 2 (by decide) x hx, hb 3 (by decide) x hx]

include hf ho in
theorem sig_encodable : Encodable (mkSig r gd.pos f o) := by
  have hT : InMerkle ((o 3).path.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
    exact getD_in (by decide) (ho 3 (by decide)).path _
  refine ⟨fun l => (ho _ l.isLt).ctr, fun t => ?_, authTop_rem hT,
    fun l => auth0_rem l.isLt (ho _ l.isLt).a0, hf.g, fun i => ?_, fun j => ?_⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · exact (ho _ ht).nonce
    · rw [show t.val = 4 by omega]; exact hf.n
  · refine getD_in zero_chain (fun x hx => ?_) _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [hf.e x hx, (ho 0 (by decide)).ch.2 x hx, (ho 1 (by decide)).ch.2 x hx, (ho 2 (by decide)).ch.2 x hx, (ho 3 (by decide)).ch.2 x hx]
  · have h := getD_in (by decide) (sent_in hf ho) j.val
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))

end

theorem chain_cases : ∀ i < 132, i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by decide +kernel
/-- Where a path node comes from. -/
theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) : j < p.uLog ∨ ∃ l < 4, ∃ i < layLen p l, j = laySlot p l + i := by
  have h4 : laySlot p 4 = 36 := Bind2.laySlot_four p
  by_cases h0 : j < laySlot p 0
  · exact Or.inl h0
  refine Or.inr ?_
  simp only [laySlot] at h4 h0
  by_cases h1 : j < laySlot p 1
  · exact ⟨0, by decide, j - laySlot p 0, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  by_cases h2 : j < laySlot p 2
  · exact ⟨1, by decide, j - laySlot p 1, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  by_cases h3 : j < laySlot p 3
  · exact ⟨2, by decide, j - laySlot p 2, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  · exact ⟨3, by decide, j - laySlot p 3, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩

/-- Memory of a successful attempt. -/
theorem sig_inMem {t3 : Scheme.Top} {gd : GoodDigest} {r : MRVal} {f : FtsOut} {o : Nat → LayerOut} (hf : FtsFine gd.pos.uLog f) (ho : ∀ l < 4, Fine t3 gd.pos l (o l)) {s : MachineState}
    (h0 : s.getMem ADDR_R97 = r.extractLsb' 0 64) (h1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (hc : W2At s ADDR_CARRY (authTopStrip ((o 3).path.getLastD 0)).1) (hg : FtsInMem s gd f) (hl : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    PackMem s (mkSig r gd.pos f o) (sentNodes f o) where
  r0 := h0
  r1 := h1
  ctr l h := by rw [dif_pos h]; exact (hl l h).ctr
  top := hc
  carried l h := by unfold ParsedSig.carried; rw [dif_pos h]; exact (hl l h).rem
  chains i hi := by
    cases i with
    | zero => exact hg.guard
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases i (by omega) with h | ⟨l, hl', c, hc, h⟩
      · rw [sigEdge r hf h]; exact hg.edges i h
      · rw [h, ← Nat.add_assoc, sigChain r hf ho hl' hc]; exact (hl l hl').chains c hc
  nonce t ht := by
    have e : (mkSig r gd.pos f o).non t = if t < 4 then (o t).nonce else f.nonce := by unfold ParsedSig.non; rw [dif_pos ht]; rfl
    rw [e]; split_ifs with h
    · exact (hl t h).nonce
    · rw [show t = 4 by omega]; exact hg.nonce
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩
    · rw [sentFts hf h]; exact hg.path j h
    · rw [h, sentLay hf ho hl' hi]; exact (hl l hl').path i (by unfold layLen at hi; omega)

end ShrincsGolfCandidate.S2769.Machine.SgTop
