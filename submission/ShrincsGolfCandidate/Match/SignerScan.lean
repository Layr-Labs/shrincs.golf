import ShrincsGolfCandidate.Match.SearchAll

/-! The second phase as the signer runs it, on lists. A node completes the list of the lazy phase (`lst`), then
takes the first `n` matched pairs of twin-free child values (`sel`); `exl` are all inputs that it has examined. -/

open Finset

namespace ShrincsGolfCandidate.Match

open Shp

/-- All related pairs of two lists. -/
def prs {α : Type*} (r : α → α → Bool) (L R : List α) : List (α × α) :=
  L.flatMap fun x => (R.filter fun y => r x y).map fun y => (x, y)

lemma mem_prs {α : Type*} (r : α → α → Bool) (L R : List α) (p : α × α) :
    p ∈ prs r L R ↔ p.1 ∈ L ∧ p.2 ∈ R ∧ r p.1 p.2 = true := by
  obtain ⟨x, y⟩ := p
  simp only [prs, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, e⟩, rfl, rfl⟩; exact ⟨ha, hb, e⟩
  · rintro ⟨ha, hb, e⟩; exact ⟨x, ha, y, ⟨hb, e⟩, rfl, rfl⟩

lemma prs_nodup {α : Type*} (r : α → α → Bool) (L R : List α) (hL : L.Nodup) (hR : R.Nodup) : (prs r L R).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => (hR.filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine hL.imp fun {a b} hab => ?_
  intro p hp hq
  simp only [List.mem_map, List.mem_filter] at hp hq
  obtain ⟨u, _, rfl⟩ := hp
  obtain ⟨v, _, e⟩ := hq
  exact hab (Prod.mk.inj e).1.symm

lemma prs_map {α β : Type*} (f : α → β) (r : β → β → Bool) (L R : List α) :
    prs r (L.map f) (R.map f) = (prs (fun x y => r (f x) (f y)) L R).map (Prod.map f f) := by
  simp only [prs, List.flatMap_map, List.map_flatMap, List.filter_map, List.map_map]
  rfl

/-- Values that occur once among the examined values. -/
def lon {N : Type*} [DecidableEq N] (ex l : List N) : List N := l.filter fun v => ex.count v == 1

lemma count_map_eq_one {α N : Type*} [DecidableEq α] [DecidableEq N] (g : α → N) (l : List α) (hl : l.Nodup) (x : α)
    (hx : x ∈ l) : (l.map g).count (g x) = 1 ↔ ∀ y ∈ l, y ≠ x → g y ≠ g x := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  set F := l.filter ((fun b => b == g x) ∘ g)
  have hF : F.Nodup := hl.filter _
  have mF : ∀ y, y ∈ F ↔ y ∈ l ∧ g y = g x := fun y => by simp [F, List.mem_filter]
  have xF : x ∈ F := (mF x).2 ⟨hx, rfl⟩
  constructor
  · intro h y hy hne e
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h
    rw [ha] at xF
    have yF := (mF y).2 ⟨hy, e⟩
    rw [ha] at yF
    exact hne ((List.mem_singleton.1 yF).trans (List.mem_singleton.1 xF).symm)
  · intro h
    have : F = [x] := by
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hF (List.nodup_singleton x)).2 fun y => ?_)
      rw [mF, List.mem_singleton]
      constructor
      · rintro ⟨hy, e⟩; by_contra hne; exact h y hy hne e
      · rintro rfl; exact ⟨hx, rfl⟩
    rw [this]; rfl

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b))

/-- Used and examined inputs of a node. -/
def scn : ∀ s : Shp, Orc N V s → List (Inp N s) × List (Inp N s)
  | tip r, _ => (List.finRange r, List.finRange r)
  | join b n l r, o =>
    let gl := fun i => π (o.1.2 i)
    let gr := fun i => π (o.2.2 i)
    let S : List (N × N) := (prs (eqr (res b)) (lon ((scn l o.1.1).2.map gl) ((scn l o.1.1).1.map gl))
      (lon ((scn r o.2.1).2.map gr) ((scn r o.2.1).1.map gr))).take n
    let F : List (N × N) := lst π res (join b n l r) o
    (S, (F ++ S).dedup)

def sel (s : Shp) (o : Orc N V s) : List (Inp N s) := (scn π res s o).1
def exl (s : Shp) (o : Orc N V s) : List (Inp N s) := (scn π res s o).2

/-- Usable values of a node: used, and without a twin among the examined ones. -/
def luv (s : Shp) (p : Orc N V s × (Inp N s → V)) : List N :=
  lon ((exl π res s p.1).map fun i => π (p.2 i)) ((sel π res s p.1).map fun i => π (p.2 i))

lemma sel_join (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) :
    sel π res (join b n l r) o = (prs (eqr (res b)) (luv π res l o.1) (luv π res r o.2)).take n := rfl

lemma exl_join (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) :
    exl π res (join b n l r) o =
    List.dedup (α := N × N) (List.append (lst π res (join b n l r) o) (sel π res (join b n l r) o)) := rfl

lemma exl_nodup : ∀ (s : Shp) (o : Orc N V s), (exl π res s o).Nodup
  | tip _, _ => List.nodup_finRange _
  | join _ _ _ _, _ => List.nodup_dedup _

lemma sel_sub : ∀ (s : Shp) (o : Orc N V s), ∀ x ∈ sel π res s o, x ∈ exl π res s o
  | tip _, _, _, h => h
  | join b n l r, o, x, h => by
    rw [exl_join]; exact List.mem_dedup.2 (List.mem_append_right _ h)

lemma lst_sub : ∀ (s : Shp) (o : Orc N V s), ∀ x ∈ lst π res s o, x ∈ exl π res s o
  | tip _, _, _, h => h
  | join b n l r, o, x, h => by
    rw [exl_join]; exact List.mem_dedup.2 (List.mem_append_left _ h)

lemma exl_length : ∀ (s : Shp) (o : Orc N V s), (exl π res s o).length ≤ 2 * s.cap
  | tip r, _ => by
    show (List.finRange r).length ≤ 2 * r
    rw [List.length_finRange]; omega
  | join b n l r, o => by
    have h1 := lst_le π res (join b n l r) o
    have h2 : (sel π res (join b n l r) o).length ≤ n := by rw [sel_join]; exact List.length_take_le _ _
    have h3 : (exl π res (join b n l r) o).length ≤ (lst π res (join b n l r) o).length + (sel π res (join b n l r) o).length :=
      (List.dedup_sublist _).length_le.trans (List.length_append).le
    simp only [Shp.cap] at h1 ⊢
    exact h3.trans (by omega)

/-- A usable value comes from exactly one examined input, and that one is used. -/
lemma mem_luv (s : Shp) (p : Orc N V s × (Inp N s → V)) (v : N) : v ∈ luv π res s p ↔
    ∃ i ∈ sel π res s p.1, π (p.2 i) = v ∧ Uniq (exl π res s p.1).toFinset (fun x => π (p.2 x)) i := by
  simp only [luv, lon, List.mem_filter, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    refine ⟨i, hi, rfl, fun y hy => ?_⟩
    exact (count_map_eq_one (fun i => π (p.2 i)) _ (exl_nodup π res s p.1) i (sel_sub π res s p.1 i hi)).1 h y
      (List.mem_toFinset.1 hy)
  · rintro ⟨i, hi, rfl, h⟩
    refine ⟨⟨i, hi, rfl⟩, ?_⟩
    exact (count_map_eq_one (fun i => π (p.2 i)) _ (exl_nodup π res s p.1) i (sel_sub π res s p.1 i hi)).2
      fun y hy => h y (List.mem_toFinset.2 hy)

lemma sel_luv_nodup : ∀ (s : Shp) (o : Orc N V s), (sel π res s o).Nodup ∧ ∀ h : Inp N s → V, (luv π res s (o, h)).Nodup := by
  have aux : ∀ (s : Shp) (o : Orc N V s), (sel π res s o).Nodup → ∀ h : Inp N s → V, (luv π res s (o, h)).Nodup := by
    intro s o hs h
    unfold luv lon
    rw [List.filter_map]
    refine List.Nodup.map_on ?_ (hs.filter _)
    intro x hx y hy e
    simp only [List.mem_filter, Function.comp, beq_iff_eq] at hx hy
    by_contra hne
    exact (count_map_eq_one (fun i => π (h i)) _ (exl_nodup π res s o) y (sel_sub π res s o y hy.1)).1 hy.2 x
      (sel_sub π res s o x hx.1) hne e
  intro s
  induction s with
  | tip r => exact fun o => ⟨List.nodup_finRange _, aux _ _ (List.nodup_finRange _)⟩
  | join b n l r hl hr =>
    intro o
    have : (sel π res (join b n l r) o).Nodup := by
      rw [sel_join]
      exact (prs_nodup _ _ _ ((hl o.1.1).2 o.1.2) ((hr o.2.1).2 o.2.2)).sublist (List.take_sublist _ _)
    exact ⟨this, aux _ _ this⟩

lemma prs_cnd (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) :
    (prs (eqr (res b)) (luv π res l o.1) (luv π res r o.2)).toFinset
      = cndP π res b l r (sel π res l o.1.1).toFinset (exl π res l o.1.1).toFinset (sel π res r o.2.1).toFinset
        (exl π res r o.2.1).toFinset o.1.2 o.2.2 := by
  ext ⟨u, v⟩
  simp only [List.mem_toFinset, mem_prs, mem_luv, cndP, mem_image, mem_filter, mem_product, eqr, decide_eq_true_eq,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi, rfl, ui⟩, ⟨j, hj, rfl, uj⟩, e⟩
    exact ⟨i, j, ⟨⟨hi, hj⟩, ui, uj, e⟩, rfl, rfl⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, ui, uj, e⟩, rfl, rfl⟩
    exact ⟨⟨i, hi, rfl, ui⟩, ⟨j, hj, rfl, uj⟩, e⟩

/-- **The signer's second phase obeys the rules of `full_fail`.** -/
def scan : Scan π res where
  I s o := (sel π res s o).toFinset
  U s o := (exl π res s o).toFinset
  sub s o x hx := List.mem_toFinset.2 (sel_sub π res s o x (List.mem_toFinset.1 hx))
  cardU s o := (List.toFinset_card_le _).trans (exl_length π res s o)
  tip r o := by
    show r ≤ #(List.finRange r).toFinset
    rw [List.toFinset_card_of_nodup (List.nodup_finRange r), List.length_finRange]
  mem b n l r o := by
    rw [← prs_cnd π res b n l r o]
    intro x hx
    exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
  enough b n l r o h := by
    have nd := prs_nodup (eqr (res b)) _ _ ((sel_luv_nodup π res l o.1.1).2 o.1.2) ((sel_luv_nodup π res r o.2.1).2 o.2.2)
    rw [← prs_cnd π res b n l r o, List.toFinset_card_of_nodup nd] at h
    rw [List.toFinset_card_of_nodup (sel_luv_nodup π res (join b n l r) o).1, sel_join]
    exact (le_min le_rfl h).trans (List.length_take).symm.le

/-- At the top pair: success gives a usable matched pair. -/
lemma full_top (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) (hn : 0 < n) (h : Fulln (scan π res) (join b n l r) o) :
    prs (eqr (res b)) (luv π res l o.1) (luv π res r o.2) ≠ [] := by
  intro e
  have h2 : n ≤ #(cndP π res b l r (sel π res l o.1.1).toFinset (exl π res l o.1.1).toFinset (sel π res r o.2.1).toFinset
        (exl π res r o.2.1).toFinset o.1.2 o.2.2) := h.2.2
  rw [← prs_cnd π res b n l r o, e] at h2
  simp at h2; omega

end

/-- Discovery commutes with a map of the entries. -/
lemma disc_map {α β : Type} (f : α → β) (r : β → β → Bool) (xs ys : List α) : ∀ s,
    disc r (xs.map f) (ys.map f) s = (disc (fun x y => r (f x) (f y)) xs ys s).map (Prod.map f f)
  | 0 => rfl
  | s + 1 => by
    simp only [disc, List.map_append, disc_map f r xs ys s]
    congr 1
    unfold newp
    split_ifs
    · rw [List.getElem?_map]
      cases xs[s / 2]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← List.map_take, List.filter_map, List.map_map]
        rfl
    · rw [List.getElem?_map]
      cases ys[s / 2]? with
      | none => rfl
      | some y =>
        simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← List.map_take, List.filter_map, List.map_map]
        rfl

end ShrincsGolfCandidate.Match
