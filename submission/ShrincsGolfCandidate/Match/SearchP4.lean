import ShrincsGolfCandidate.Match.SearchP2

/-!
# The second phase of the program, for every hash (`SearchP4.lean`)

`batchP_spec`: from any memory of the lazy phase, the usable entries have the values `UV` of the model and are alone among all examined inputs, as in
`Signer.batch_spec`. The program may examine an input twice, but at most `2 n` pairs per node, and only after a twin (`Nt`: no node has one).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon mem_prs prs_nodup count_map_eq_one disc_nodup)

attribute [local irreducible] merkleNodeOf

/-! ### Lists -/

theorem or7 {A B C D E F G : Prop} : (A ∨ B ∨ C ∨ D) ∨ E ∨ F ∨ G ↔ ((E ∨ C) ∨ D) ∨ (A ∨ F) ∨ B ∨ G := by tauto

theorem prs_map2 {α β : Type} (f g : α → β) (r : β → β → Bool) (L R : List α) :
    prs r (L.map f) (R.map g) = (prs (fun x y => r (f x) (g y)) L R).map (Prod.map f g) := by
  simp only [prs, List.flatMap_map, List.map_flatMap, List.filter_map, List.map_map]
  rfl

/-- A value that occurs once has one index. -/
theorem lone_index {L : List Node} {j j' : Nat} (hj : j < L.length) (hj' : j' < L.length) (hc : L.count (L.getD j 0) = 1) (e : L.getD j' 0 = L.getD j 0) : j' = j := by
  by_contra hne
  have key := count_map_eq_one (fun i => L.getD i 0) (List.range L.length) List.nodup_range j (List.mem_range.2 hj)
  rw [map_getD] at key
  exact key.1 hc j' (List.mem_range.2 hj') hne e

section
variable (h : Hash) (c : Ctx)

/-! ### Steps -/

theorem tips_spec (k i : Nat) : ∀ m j, evalWithAnswerFn h (tipsP c k i m ((List.range j).map fun n => ⟨tv h c k i n, 0, 0⟩)) =
    (List.range (j + m)).map (fun n => (⟨tv h c k i n, 0, 0⟩ : PEnt)) ∧
    ((List.range j).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) ++ asked h (tipsP c k i m ((List.range j).map fun n => ⟨tv h c k i n, 0, 0⟩)) =
      (List.range (j + m)).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2
  | 0, j => ⟨rfl, List.append_nil _⟩
  | m + 1, j => by
    obtain ⟨i1, i2⟩ := tips_spec k i m (j + 1)
    rw [tipsP]
    simp only [asked_bind, evalWithAnswerFn_bind, eval_tipP, asked_tipP, List.length_map, List.length_range]
    have e : (List.range j).map (fun n => (⟨tv h c k i n, 0, 0⟩ : PEnt)) ++ [⟨tv h c k i j, 0, 0⟩] = (List.range (j + 1)).map fun n => ⟨tv h c k i n, 0, 0⟩ := by
      rw [List.range_succ, List.map_append]; rfl
    rw [e, i1, show j + (m + 1) = j + 1 + m by omega]
    refine ⟨rfl, ?_⟩
    have e' : ((List.range (j + 1)).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) =
        ((List.range j).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) ++ [c.ask k i j (c.lv k i).1 (c.lv k i).2] := by
      rw [List.range_succ, List.map_append]; rfl
    rw [← i2, e', List.append_assoc]

/-- The call of an index pair of the complete lists. -/
abbrev aq (tl tr : Tr) (k i : Nat) (p : Nat × Nat) : Query := c.ask k i 0 ((XL h c tl k i).getD p.1 0) ((XR h c tr k i).getD p.2 0)

theorem moreP_succ (b n k i : Nat) (l r : PSt) (X Y : List PEnt) (fuel : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) :
    moreP c b n k i l r X Y (fuel + 1) es s q = if n ≤ es.length then pure es else match q with
      | p :: q' => askP c k i l r p >>= fun e => moreP c b n k i l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP c b n k i l r X Y fuel es (s + 1) (newP b X Y s) else pure es := by
  cases q <;> rfl

theorem more_spec {b n : Nat} {tl tr : Tr} {k i : Nat} {l r : PSt} {X Y : List PEnt} (hX : X.map PEnt.v = XL h c tl k i) (hY : Y.map PEnt.v = XR h c tr k i)
    (al : ∀ j < (XL h c tl k i).length, l.at' j = (XL h c tl k i).getD j 0) (ar : ∀ j < (XR h c tr k i).length, r.at' j = (XR h c tr k i).getD j 0) :
    ∀ fuel m s, m ≤ n → m ≤ (dt h c b tl tr k i s).length → s ≤ (XL h c tl k i).length + (XR h c tr k i).length →
      (n - m) + ((XL h c tl k i).length + (XR h c tr k i).length - s) ≤ fuel →
      evalWithAnswerFn h (moreP c b n k i l r X Y fuel ((EI h c (.join b n tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m)) = EI h c (.join b n tl tr) k i ∧
      ((dA h c b tl tr k i).take m).map (aq h c tl tr k i) ++
        asked h (moreP c b n k i l r X Y fuel ((EI h c (.join b n tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m)) =
        ((dA h c b tl tr k i).take n).map (aq h c tl tr k i)
  | fuel, m, s, hm, hd, hs, hf => by
    have hA : m ≤ (dA h c b tl tr k i).length := hd.trans (prefix_dI _ _ _ hs).length_le
    have hlen : ((EI h c (.join b n tl tr) k i).take m).length = m := by rw [List.length_take, EI, List.length_map, List.length_take]; omega
    have hEn : (EI h c (.join b n tl tr) k i).take n = EI h c (.join b n tl tr) k i := List.take_of_length_le (by rw [EI, List.length_map]; exact List.length_take_le _ _)
    by_cases hn : n ≤ m
    · obtain rfl : m = n := le_antisymm hm hn
      have : moreP c b m k i l r X Y fuel ((EI h c (.join b m tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m) = pure ((EI h c (.join b m tl tr) k i).take m) := by
        cases fuel
        · rfl
        · rw [moreP_succ, if_pos (by rw [hlen])]
      rw [this]
      exact ⟨hEn, List.append_nil _⟩
    match fuel with
    | 0 => omega
    | fuel + 1 =>
      rw [moreP_succ, if_neg (by rw [hlen]; exact hn)]
      by_cases hq : m < (dt h c b tl tr k i s).length
      · rw [List.drop_eq_getElem_cons hq]
        have hg : (dA h c b tl tr k i)[m]? = some ((dt h c b tl tr k i s)[m]) := by
          obtain ⟨z, hz⟩ := prefix_dI b (XL h c tl k i) (XR h c tr k i) hs
          rw [dA, dt, ← hz, List.getElem?_append_left hq, List.getElem?_eq_getElem hq]
        obtain ⟨-, -, b2, -, b4⟩ := mem_dI _ _ _ (List.getElem_mem hq)
        generalize (dt h c b tl tr k i s)[m] = p at hg b2 b4 ⊢
        have hE : (EI h c (.join b n tl tr) k i)[m]? = some (mkE h c tl tr k i p) := by
          rw [EI, List.getElem?_map, List.getElem?_take_of_lt (by omega), hg]; rfl
        obtain ⟨i1, i2⟩ := more_spec (b := b) (n := n) hX hY al ar fuel (m + 1) s (by omega) hq hs (by omega)
        simp only [asked_bind, evalWithAnswerFn_bind, eval_askP, asked_askP, al _ b2, ar _ b4]
        have he : (⟨jv h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0), p.1, p.2⟩ : PEnt) = mkE h c tl tr k i p := rfl
        rw [he, ← take_next hE]
        refine ⟨i1, ?_⟩
        rw [← i2, take_next hg, List.map_append, List.append_assoc]; rfl
      · have hd' : (dt h c b tl tr k i s).length = m := by omega
        rw [List.drop_eq_nil_of_le hd'.le]
        have lX : X.length = (XL h c tl k i).length := by rw [← hX, List.length_map]
        have lY : Y.length = (XR h c tr k i).length := by rw [← hY, List.length_map]
        dsimp only
        rw [lX, lY]
        by_cases hK : s < (XL h c tl k i).length + (XR h c tr k i).length
        · rw [if_pos hK]
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (A := X) (B := Y) (u := (XL h c tl k i).length) (v := (XR h c tr k i).length)
            (by rw [hX, List.take_length]) (by rw [hY, List.take_length]) (.inr le_rfl) (.inr le_rfl)
          have e : newP b X Y s = (dt h c b tl tr k i (s + 1)).drop m := by rw [dt, dn, ← hd', List.drop_left]
          rw [e]
          exact more_spec hX hY al ar fuel m (s + 1) hm (by rw [← hd']; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) hK (by omega)
        · rw [if_neg hK]
          obtain rfl : s = (XL h c tl k i).length + (XR h c tr k i).length := by omega
          have hd'' : (dA h c b tl tr k i).length = m := hd'
          refine ⟨List.take_of_length_le (by rw [EI, List.length_map, List.length_take]; omega), ?_⟩
          rw [asked_pure, List.append_nil, List.take_of_length_le hd''.le, List.take_of_length_le (by omega)]

/-- Entry and call of an index pair, for given memories. -/
def mk2 (k i : Nat) (l r : PSt) (p : Nat × Nat) : PEnt := ⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2⟩
theorem mk2_inj {k i : Nat} {l r : PSt} {p p' : Nat × Nat} (e : mk2 h c k i l r p = mk2 h c k i l r p') : p = p' := by
  simp only [mk2, PEnt.mk.injEq] at e; exact Prod.ext e.2.1 e.2.2

theorem use_spec (k i : Nat) (l r : PSt) (I : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (Z : List PEnt) (out : List Nat), ∃ O,
    evalWithAnswerFn h (useP c k i l r (I.map (mk2 h c k i l r)) ps (I.map (mk2 h c k i l r) ++ Z) out) =
      (I.map (mk2 h c k i l r) ++ Z ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r), out ++ O) ∧
    asked h (useP c k i l r (I.map (mk2 h c k i l r)) ps (I.map (mk2 h c k i l r) ++ Z) out) = (ps.filter (· ∉ I)).map (fun p => c.ask k i 0 (l.at' p.1) (r.at' p.2)) ∧
    O.map (fun j => (I.map (mk2 h c k i l r) ++ Z ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r))[j]?) = ps.map fun p => some (mk2 h c k i l r p)
  | [], Z, out => ⟨[], by rw [useP]; simp, by rw [useP]; simp, rfl⟩
  | p :: ps, Z, out => by
    rw [useP]
    by_cases hp : p ∈ I
    · rcases hf : (I.map (mk2 h c k i l r)).findIdx? (fun e => e.li == p.1 && e.ri == p.2) with _ | j
      · have := List.findIdx?_eq_none_iff.1 hf _ (List.mem_map_of_mem hp)
        simp [mk2] at this
      obtain ⟨hj, hj2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      have hjv : (I.map (mk2 h c k i l r))[j] = mk2 h c k i l r p := by
        rw [List.getElem_map] at hj2 ⊢
        simp only [mk2, Bool.and_eq_true, beq_iff_eq] at hj2
        rw [show I[j]'(by simpa using hj) = p from Prod.ext hj2.1 hj2.2]
      obtain ⟨O, o1, o2, o3⟩ := use_spec k i l r I ps Z (out ++ [j])
      have e : (p :: ps).filter (· ∉ I) = ps.filter (· ∉ I) := List.filter_cons_of_neg (by simpa using hp)
      rw [e, hf]
      dsimp only
      refine ⟨j :: O, by rw [o1, List.append_assoc out]; rfl, o2, ?_⟩
      rw [List.map_cons, o3, List.append_assoc, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hjv]; rfl
    · have hf : (I.map (mk2 h c k i l r)).findIdx? (fun e => e.li == p.1 && e.ri == p.2) = none := List.findIdx?_eq_none_iff.2 fun e he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        by_contra hc
        simp only [mk2, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        exact hp (Prod.ext hc.1 hc.2 ▸ hq)
      rw [hf]
      simp only [asked_bind, evalWithAnswerFn_bind, eval_askP, asked_askP]
      obtain ⟨O, o1, o2, o3⟩ := use_spec k i l r I ps (Z ++ [mk2 h c k i l r p]) (out ++ [(I.map (mk2 h c k i l r) ++ Z).length])
      have e : (p :: ps).filter (· ∉ I) = p :: ps.filter (· ∉ I) := List.filter_cons_of_pos (by simpa using hp)
      have he : (⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2⟩ : PEnt) = mk2 h c k i l r p := rfl
      have e2 : I.map (mk2 h c k i l r) ++ (Z ++ [mk2 h c k i l r p]) ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r) =
          I.map (mk2 h c k i l r) ++ Z ++ (p :: ps.filter (· ∉ I)).map (mk2 h c k i l r) := by simp
      rw [e2] at o1 o3
      rw [e, he, List.append_assoc (I.map _) Z]
      refine ⟨(I.map (mk2 h c k i l r) ++ Z).length :: O, ?_, ?_, ?_⟩
      · rw [o1, List.append_assoc out]; simp
      · rw [o2]; rfl
      · rw [List.map_cons, o3, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-! ### No twins -/

/-- No node at or below `(k, i)` has two examined inputs with the same value. -/
def Nt : Tr → Nat → Nat → Prop
  | .tip r, k, i => (E h c (.tip r) k i).Nodup
  | .join b n l r, k, i => ((((D h c b l r k i).take n ++ (prs (agree b) (UV h c l (k - 1) (2 * i)) (UV h c r (k - 1) (2 * i + 1))).take n).dedup).map (jv h c k i)).Nodup ∧
      Nt l (k - 1) (2 * i) ∧ Nt r (k - 1) (2 * i + 1)
theorem Nt.nodup : ∀ {t : Tr} {k i : Nat}, Nt h c t k i → (E h c t k i).Nodup
  | .tip _, _, _, e => e
  | .join b n l r, k, i, e => by
    have hd : (D h c b l r k i).Nodup := disc_nodup _ _ _ (Nt.nodup e.2.1) (Nt.nodup e.2.2) _
    change (((D h c b l r k i).take n).map (jv h c k i)).Nodup
    exact (hd.sublist (List.take_sublist _ _)).map_on fun x hx y hy e' =>
      List.inj_on_of_nodup_map e.1 (List.mem_dedup.2 (List.mem_append_left _ hx)) (List.mem_dedup.2 (List.mem_append_left _ hy)) e'

/-! ### The whole phase -/

/-- Result `y` of the second phase at node `(k, i)`. -/
structure Bt (t : Tr) (k i : Nat) (y : PSt × Nat × List Nat) : Prop where
  es : ∃ X, y.1.es = EI h c t k i ++ X
  len : y.2.1 = (EI h c t k i).length
  uv : y.2.2.map y.1.at' = UV h c t k i
  lt : ∀ j ∈ y.2.2, j < y.1.es.length
  one : ∀ j ∈ y.2.2, ∀ j' < y.1.es.length, y.1.at' j' = y.1.at' j → j' = j
  al : ∀ j ∈ y.2.2, Alone h c t k i (Lx h c t k i) (y.1.pick j)
  nd : y.2.2.Nodup

theorem pick_val (st : PSt) (j : Nat) : (st.pick j).val = st.at' j := by cases st <;> rfl

theorem Bt.at {t : Tr} {k i : Nat} {y : PSt × Nat × List Nat} (e : Bt h c t k i y) : y.1.es.take y.2.1 = EI h c t k i ∧
    (E h c t k i).length ≤ y.1.es.length ∧ ∀ j < (E h c t k i).length, y.1.at' j = (E h c t k i).getD j 0 := by
  obtain ⟨X, hX⟩ := e.es
  refine ⟨by rw [hX, e.len, List.take_left], by rw [hX, List.length_append, EI_len]; omega, fun j hj => ?_⟩
  rw [at_eq, hX, List.map_append, EI_v, List.getD_append _ _ _ _ hj]

set_option maxHeartbeats 600000 in
theorem batchP_spec : ∀ t k i p, PreP h c t k i p → Bt h c t k i (evalWithAnswerFn h (batchP c t k i p)) ∧
    (∀ q, q ∈ asked h (batchP c t k i p) ++ (ltP h c t k i p).qs c k i ↔ q ∈ (Lx h c t k i).qs c k i) ∧
    (asked h (batchP c t k i p)).length + (ltP h c t k i p).sz ≤ t.hardAt ∧
    (Nt h c t k i → (asked h (batchP c t k i p)).length + (ltP h c t k i p).sz = (Lx h c t k i).sz)
  | .tip r, k, i, .tip es, e => by
    obtain ⟨e1, e2⟩ := e
    generalize hm : es.length = m at e1 e2
    have e3 : es = (List.range m).map fun n => ⟨tv h c k i n, 0, 0⟩ := by rw [e2, EI, ← List.map_take, List.take_range, min_eq_left e1]
    obtain ⟨t1, t2⟩ := tips_spec h c k i (r - m) m
    rw [show m + (r - m) = r by omega, ← e3] at t1 t2
    rw [batchP, hm]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, t1]
    have hE : (List.range r).map (fun n => (⟨tv h c k i n, 0, 0⟩ : PEnt)) = EI h c (.tip r) k i := rfl
    have hv := EI_v h c (.tip r) k i
    have hL : (EI h c (.tip r) k i).length = r := by rw [← hE]; simp
    have hLE : (E h c (.tip r) k i).length = r := by rw [← EI_len, hL]
    have hat : ∀ j, (PSt.tip (EI h c (.tip r) k i)).at' j = (E h c (.tip r) k i).getD j 0 := fun j => by rw [at_eq, PSt.es, hv]
    have hat' : ∀ j, ((EI h c (.tip r) k i).getD j default).v = (E h c (.tip r) k i).getD j 0 := hat
    have hg : ∀ j < r, (E h c (.tip r) k i).getD j 0 = tv h c k i j := fun j hj => by simp [E, hj]
    rw [hE]
    have hmem : ∀ j ∈ loneP (EI h c (.tip r) k i) (List.range (EI h c (.tip r) k i).length), j < r ∧ (E h c (.tip r) k i).count ((E h c (.tip r) k i).getD j 0) = 1 := fun j hj => by
      obtain ⟨a, b⟩ := List.mem_filter.1 hj
      rw [hL] at a
      rw [hv, hat'] at b
      exact ⟨List.mem_range.1 a, beq_iff_eq.1 b⟩
    have hq : (ltP h c (.tip r) k i (.tip es)) = .tip (List.range m) := by
      change Lt.tip (List.range es.length) = _; rw [hm]
    rw [hq]
    have hlen := congrArg List.length t2
    simp only [List.length_append, List.length_map, List.length_range] at hlen
    refine ⟨⟨⟨[], (List.append_nil _).symm⟩, rfl, ?_, fun j hj => ?_, fun j hj j' hj' e => ?_, fun j hj => ?_, List.nodup_range.filter _⟩, fun q => ?_, ?_, fun _ => ?_⟩
    · dsimp only
      have : ((List.range r).map (PSt.tip (EI h c (.tip r) k i)).at') = E h c (.tip r) k i := by
        have a := map_getD (E h c (.tip r) k i)
        rw [hLE] at a
        conv_rhs => rw [← a]
        exact List.map_congr_left fun j _ => hat j
      rw [UV, lon]
      conv_rhs => rw [← this, List.filter_map]
      rw [this, loneP, hL, hv]; rfl
    · dsimp only [PSt.es]; rw [hL]; exact (hmem j hj).1
    · obtain ⟨a, b⟩ := hmem j hj
      dsimp only [PSt.es] at hj'
      rw [hL] at hj'
      dsimp only at e
      rw [hat, hat] at e
      exact lone_index (by rw [hLE]; exact a) (by rw [hLE]; exact hj') b e
    · obtain ⟨a, b⟩ := hmem j hj
      refine ⟨a, (hat' j).trans (hg j a), List.mem_range.2 a, fun n' hn' e => ?_⟩
      have hn' := List.mem_range.1 hn'
      refine lone_index (by rw [hLE]; exact a) (by rw [hLE]; exact hn') b ?_
      rw [hg n' hn', e]; exact hat' j
    · rw [Lx, Lt.qs, Lt.qs, ← t2, List.mem_append, List.mem_append, or_comm]
    · rw [Lt.sz, List.length_range, Tr.hardAt]; omega
    · rw [Lt.sz, Lx, Lt.sz, List.length_range, List.length_range]; omega
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, .join es l r s q, e => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    obtain ⟨a1, a2, a3, a4⟩ := batchP_spec tl (k - 1) (2 * i) l e6
    obtain ⟨b1, b2, b3, b4⟩ := batchP_spec tr (k - 1) (2 * i + 1) r e7
    rw [batchP]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    rw [ltP]
    generalize asked h (batchP c tl (k - 1) (2 * i) l) = Al at a2 a3 a4 ⊢
    generalize asked h (batchP c tr (k - 1) (2 * i + 1) r) = Ar at b2 b3 b4 ⊢
    generalize evalWithAnswerFn h (batchP c tl (k - 1) (2 * i) l) = yl at a1 ⊢
    generalize evalWithAnswerFn h (batchP c tr (k - 1) (2 * i + 1) r) = yr at b1 ⊢
    obtain ⟨l', nl, ul⟩ := yl
    obtain ⟨r', nr, ur⟩ := yr
    obtain ⟨c1, c2, c3⟩ := Bt.at h c a1
    obtain ⟨d1, d2, d3⟩ := Bt.at h c b1
    dsimp only at c1 c2 c3 d1 d2 d3 ⊢
    have hnl : nl = (XL h c tl k i).length := a1.len.trans (EI_len ..)
    have hnr : nr = (XR h c tr k i).length := b1.len.trans (EI_len ..)
    rw [c1, d1]
    generalize hm : es.length = m at e1 e2 e3 e5 ⊢
    subst e2 e5
    obtain ⟨m1, m2⟩ := more_spec h c (b := b) (n := n) (EI_v h c tl (k - 1) (2 * i)) (EI_v h c tr (k - 1) (2 * i + 1)) c3 d3 (n + nl + nr) m s e1 e3 e4 (by omega)
    rw [m1]
    generalize asked h (moreP c b n k i l' r' _ _ _ _ _ _) = Am at m2 ⊢
    -- the complete list, by index
    set I := (dA h c b tl tr k i).take n with hI
    have iI : ∀ p ∈ I, p.1 < (XL h c tl k i).length ∧ p.2 < (XR h c tr k i).length := fun p hp => by
      obtain ⟨-, -, x, -, y⟩ := mem_dI _ _ _ (List.mem_of_mem_take hp); exact ⟨x, y⟩
    let V : Nat × Nat → Node × Node := fun p => (l'.at' p.1, r'.at' p.2)
    have vI : ∀ p ∈ I, V p = vp (XL h c tl k i) (XR h c tr k i) p := fun p hp => Prod.ext (c3 _ (iI p hp).1) (d3 _ (iI p hp).2)
    have hF : EI h c (.join b n tl tr) k i = I.map (mk2 h c k i l' r') := by
      rw [EI]
      refine List.map_congr_left fun p hp => ?_
      have := vI p hp
      rw [mkE, mk2, ← this]
    have hD : (D h c b tl tr k i).take n = I.map V := by
      rw [D_eq, ← List.map_take]; exact List.map_congr_left fun p hp => (vI p hp).symm
    have nI : I.Nodup := (nodup_dI _ _ _ _).sublist (List.take_sublist _ _)
    -- the pairs of usable entries
    set C := (pairsP b l' r' ul ur).take n with hC
    have mC : ∀ p ∈ C, p.1 ∈ ul ∧ p.2 ∈ ur ∧ agree b (l'.at' p.1) (r'.at' p.2) = true := fun p hp =>
      (mem_prs (fun x y => agree b (l'.at' x) (r'.at' y)) ul ur p).1 (List.mem_of_mem_take hp)
    have nC : C.Nodup := (prs_nodup (fun x y => agree b (l'.at' x) (r'.at' y)) ul ur a1.nd b1.nd).sublist (List.take_sublist _ _)
    have hG : (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n = C.map V := by
      rw [← a1.uv, ← b1.uv, prs_map2, ← List.map_take]; rfl
    obtain ⟨O, o1, o2, o3⟩ := use_spec h c k i l' r' I C [] []
    rw [List.append_nil, ← hF] at o1 o2 o3
    rw [o1, o2]
    set N := C.filter (· ∉ I) with hN
    have mN : ∀ p, p ∈ I ++ N ↔ p ∈ I ∨ p ∈ C := fun p => by
      rw [List.mem_append, hN, List.mem_filter, decide_eq_true_eq]
      by_cases hp : p ∈ I <;> simp [hp]
    have nN : (I ++ N).Nodup := List.nodup_append'.2 ⟨nI, nC.filter _, fun p hp hp' => by
      have := (List.mem_filter.1 hp').2; simp [hp] at this⟩
    have hES : EI h c (.join b n tl tr) k i ++ N.map (mk2 h c k i l' r') = (I ++ N).map (mk2 h c k i l' r') := by rw [List.map_append, hF]
    rw [hES] at o3 ⊢
    rw [List.nil_append]
    -- a pair of usable entries has no second index pair
    have key : ∀ p ∈ C, ∀ p' ∈ I ++ N, V p' = V p → p' = p := fun p hp p' hp' e => by
      obtain ⟨x1, x2, -⟩ := mC p hp
      have lt' : p'.1 < l'.es.length ∧ p'.2 < r'.es.length := by
        rcases (mN p').1 hp' with a | a
        · exact ⟨(iI p' a).1.trans_le c2, (iI p' a).2.trans_le d2⟩
        · exact ⟨a1.lt _ (mC p' a).1, b1.lt _ (mC p' a).2.1⟩
      exact Prod.ext (a1.one _ x1 _ lt'.1 (Prod.ext_iff.1 e).1) (b1.one _ x2 _ lt'.2 (Prod.ext_iff.1 e).2)
    set J := ((D h c b tl tr k i).take n ++ (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).dedup with hJ
    have mJ : ∀ x, x ∈ J ↔ x ∈ (I ++ N).map V := fun x => by
      rw [hJ, List.mem_dedup, hD, hG, List.mem_append, List.mem_map, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
        · exact ⟨p, (mN p).2 (.inl hp), e⟩
        · exact ⟨p, (mN p).2 (.inr hp), e⟩
      · rintro ⟨p, hp, e⟩
        exact ((mN p).1 hp).imp (fun a => ⟨p, a, e⟩) fun a => ⟨p, a, e⟩
    have nJ : J.Nodup := List.nodup_dedup _
    have vES : ((I ++ N).map (mk2 h c k i l' r')).map PEnt.v = (I ++ N).map fun p => jv h c k i (V p) := by rw [List.map_map]; rfl
    have cnt : ∀ p ∈ C, ((I ++ N).map fun p => jv h c k i (V p)).count (jv h c k i (V p)) = 1 ↔ (J.map (jv h c k i)).count (jv h c k i (V p)) = 1 := fun p hp => by
      rw [count_map_eq_one (fun p => jv h c k i (V p)) _ nN p ((mN p).2 (.inr hp)), count_map_eq_one (jv h c k i) J nJ (V p) ((mJ _).2 (List.mem_map_of_mem ((mN p).2 (.inr hp))))]
      constructor
      · intro a x hx hne
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 ((mJ x).1 hx)
        exact a p' hp' fun e => hne (by rw [e])
      · intro a p' hp' hne
        exact a _ ((mJ _).2 (List.mem_map_of_mem hp')) fun e => hne (key p hp p' hp' e)
    have hO : ∀ j ∈ O, ∃ p ∈ C, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) := fun j hj => by
      have : ((I ++ N).map (mk2 h c k i l' r'))[j]? ∈ O.map fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]? := List.mem_map_of_mem (f := fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]?) hj
      rw [o3] at this
      obtain ⟨p, hp, e⟩ := List.mem_map.1 this
      exact ⟨p, hp, e.symm⟩
    have gO : ∀ {j p}, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) → ((I ++ N).map (mk2 h c k i l' r')).getD j default = mk2 h c k i l' r' p :=
      fun e => by rw [List.getD_eq_getElem?_getD, e]; rfl
    have atO : ∀ j, (PSt.join ((I ++ N).map (mk2 h c k i l' r')) l' r' s ((dt h c b tl tr k i s).drop m)).at' j = (((I ++ N).map (mk2 h c k i l' r')).getD j default).v := fun _ => rfl
    have hmem : ∀ j ∈ loneP ((I ++ N).map (mk2 h c k i l' r')) O, ∃ p ∈ C, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) ∧
        ((I ++ N).map fun p => jv h c k i (V p)).count (jv h c k i (V p)) = 1 := fun j hj => by
      obtain ⟨x, y⟩ := List.mem_filter.1 hj
      obtain ⟨p, hp, e⟩ := hO j x
      rw [vES, gO e] at y
      exact ⟨p, hp, e, beq_iff_eq.1 y⟩
    have nO : O.Nodup := by
      have : (O.map fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]?).Nodup := by
        rw [o3]; exact nC.map fun p p' e => mk2_inj h c (Option.some.inj e)
      exact this.of_map
    have jl : ∀ {j p}, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) → j < ((I ++ N).map (mk2 h c k i l' r')).length := fun e =>
      (List.getElem?_eq_some_iff.1 e).1
    have lI : I.length ≤ n := List.length_take_le _ _
    have lm := congrArg List.length m2
    have hA : m ≤ (dA h c b tl tr k i).length := e3.trans (prefix_dI _ _ _ e4).length_le
    rw [List.length_append, List.length_map, List.length_map, List.length_take, min_eq_left hA] at lm
    have lN : N.length ≤ C.length := List.length_filter_le _ _
    have lC : C.length ≤ n := List.length_take_le _ _
    have lD : ((D h c b tl tr k i).take m).length = m := by rw [List.length_take, D_len, min_eq_left hA]
    refine ⟨⟨⟨N.map (mk2 h c k i l' r'), hES.symm⟩, rfl, ?_, fun j hj => ?_, fun j hj j' hj' e => ?_, fun j hj => ?_, nO.filter _⟩, fun q => ?_, ?_, fun ht => ?_⟩
    · dsimp only
      have mO : O.map (PSt.join ((I ++ N).map (mk2 h c k i l' r')) l' r' s ((dt h c b tl tr k i s).drop m)).at' = (C.map V).map (jv h c k i) := by
        have := congrArg (List.map fun o : Option PEnt => (o.getD default).v) o3
        rw [List.map_map, List.map_map] at this
        rw [List.map_map]
        refine Eq.trans (List.map_congr_left fun j _ => ?_) this
        rw [atO, List.getD_eq_getElem?_getD]; rfl
      rw [UV, ← hJ, hG, ← mO, lon, List.filter_map, loneP]
      refine congrArg _ (List.filter_congr fun j hj => ?_)
      obtain ⟨p, hp, e⟩ := hO j hj
      rw [vES, Function.comp_apply, atO, gO e, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact cnt p hp
    · obtain ⟨p, _, e, _⟩ := hmem j hj; exact jl e
    · obtain ⟨p, hp, e', hc⟩ := hmem j hj
      dsimp only at e
      rw [at_eq, at_eq, PSt.es, vES] at e
      have hj'' : j' < ((I ++ N).map fun p => jv h c k i (V p)).length := by simpa [PSt.es] using hj'
      have hjj : j < ((I ++ N).map fun p => jv h c k i (V p)).length := by simpa using jl e'
      refine lone_index hjj hj'' ?_ e
      have : ((I ++ N).map fun p => jv h c k i (V p)).getD j 0 = jv h c k i (V p) := by
        rw [← vES, List.getD_eq_getElem?_getD, List.getElem?_map, e']; rfl
      rw [this]; exact hc
    · obtain ⟨p, hp, e', hc⟩ := hmem j hj
      obtain ⟨x1, x2, x3⟩ := mC p hp
      dsimp only
      rw [PSt.pick, gO e', Lx]
      refine ⟨?_, ?_, ?_, fun x hx e => ?_, a1.al _ x1, b1.al _ x2⟩
      · rw [pick_val, pick_val]; exact x3
      · rw [pick_val, pick_val]; rfl
      · rw [pick_val, pick_val]; exact (mJ _).2 (List.mem_map_of_mem (f := V) ((mN p).2 (.inr hp)))
      · rw [pick_val, pick_val]
        by_contra hne
        exact (count_map_eq_one (jv h c k i) J nJ (V p) ((mJ _).2 (List.mem_map_of_mem ((mN p).2 (.inr hp))))).1 ((cnt p hp).1 hc) x hx hne e
    · have q1 : q ∈ J.map (fun p => c.ask k i 0 p.1 p.2) ↔ q ∈ I.map (aq h c tl tr k i) ∨ q ∈ N.map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := by
        have : J.map (fun p => c.ask k i 0 p.1 p.2) ⊆ ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) ∧ ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) ⊆ J.map (fun p => c.ask k i 0 p.1 p.2) :=
          ⟨List.map_subset _ fun x hx => (mJ x).1 hx, List.map_subset _ fun x hx => (mJ x).2 hx⟩
        have e8 : I.map (aq h c tl tr k i) = I.map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := List.map_congr_left fun p hp => by
          rw [aq, ← c3 _ (iI p hp).1, ← d3 _ (iI p hp).2]
        rw [e8, ← List.mem_append, ← List.map_append]
        have e9 : ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) = (I ++ N).map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := by rw [List.map_map]; rfl
        rw [← e9]
        exact ⟨fun a => this.1 a, fun a => this.2 a⟩
      have q2 : q ∈ I.map (aq h c tl tr k i) ↔ q ∈ ((D h c b tl tr k i).take m).map (fun p => c.ask k i 0 p.1 p.2) ∨ q ∈ Am := by
        rw [← m2, List.mem_append, D_eq, ← List.map_take, List.map_map]; rfl
      have q3 := a2 q
      have q4 := b2 q
      rw [Lx, Lt.qs, Lt.qs]
      simp only [List.mem_append] at q3 q4 ⊢
      rw [← hJ, q1, q2, ← q3, ← q4]
      exact or7
    · rw [Lt.sz, lD, Tr.hardAt]
      simp only [List.length_append, List.length_map]
      omega
    · have inj : ((I ++ N).map V).Nodup := by
        have hd : (I.map V).Nodup := by
          rw [← hD]
          exact (disc_nodup _ _ _ (Nt.nodup h c ht.2.1) (Nt.nodup h c ht.2.2) _ : (D h c b tl tr k i).Nodup).sublist (List.take_sublist _ _)
        refine nN.map_on fun p hp p' hp' e => ?_
        rcases (mN p').1 hp' with x | x
        · rcases (mN p).1 hp with y | y
          · exact List.inj_on_of_nodup_map hd y x e
          · exact (key p y p' hp' e.symm).symm
        · exact key p' x p hp e
      have hl := ((List.perm_ext_iff_of_nodup nJ inj).2 mJ).length_eq
      have z1 := a4 ht.2.1
      have z2 := b4 ht.2.2
      rw [Lt.sz, lD, Lx, Lt.sz, ← hJ, hl]
      simp only [List.length_append, List.length_map]
      omega

end
end ShrincsGolfCandidate.S2769.SearchP
