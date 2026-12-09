import ShrincsGolfCandidate.Match.SearchP2

/-!
# When the lazy phase of `searchM` stops (`SearchP3.lean`)

Only a twin or the end of `Ok` stops it: `Inv` gives `Ok` and `Nf`, and while both hold for `m + 1`, `nextM` makes entry `m` (`next_go`, `fill_go`).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH lt_tauH)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem inv_ok : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → Ok h c t k i m ∧ Nf h c t k i m
  | .tip _, _, _, _, .tip _, e => ⟨e.1, Inv.nodup h c e⟩
  | .join .., _, _, _, .join .., e =>
    ⟨⟨e.1, by rw [← D_len]; exact e.2.1, (inv_ok e.2.2.2.2.l).1, (inv_ok e.2.2.2.2.r).1⟩, Inv.nodup h c e, (inv_ok e.2.2.2.2.l).2, (inv_ok e.2.2.2.2.r).2⟩
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

/-- `nx` delivers the first `u` entries. -/
def Go (t : Tr) (k i : Nat) (nx : St → OracleComp HashSpec (Option VT × St)) (u : Nat) : Prop :=
  ∀ m s, m < u → Inv h c t k i m s → ((evalWithAnswerFn h (nx s)).1).isSome

theorem fl_left {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hp : s % 2 = 0)
    (hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m) {v : VT} {l' : St}
    (g1 : (E h c tl (k - 1) (2 * i))[(s + 1) / 2]? = some v.val) (g2 : Mk h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1) v) (g3 : Inv h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1) l') :
    Flt h c b tl tr k i m (s + 1) { H with l := l', xs := H.xs ++ [v], q := (H.ys.filter fun y => agree b v.val y.val).map fun y => (v, y) } := by
  have e2 : (s + 1) / 2 = s / 2 := by omega
  have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
  rw [e2] at g1 g2 g3
  have dn := disc_left (agree b) _ (E h c tr (k - 1) (2 * i + 1)) hp g1
  refine ⟨by rw [e3]; exact g3, by rw [e2]; exact e.r, by rw [e3, take_next g1, List.map_append, e.xs, e2]; rfl, by rw [e2]; exact e.ys, ?_, ?_,
    by rw [e2]; exact e.gy, ?_, by rw [e3]; exact lt_of_get g1, by rw [e2]; exact e.ly, by rw [dn, List.length_append]; omega⟩
  · show List.map _ _ = _
    rw [new_left, e.ys, dn, ← hd, List.drop_left]
  · intro x hx
    rw [e3]
    rcases List.mem_append.1 hx with hx | hx
    · exact (e.gx x hx).mono _ _ (by omega)
    · rw [List.mem_singleton.1 hx]; exact g2
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), hy.1⟩

theorem fl_right {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hp : s % 2 = 1)
    (hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m) {v : VT} {r' : St}
    (g1 : (E h c tr (k - 1) (2 * i + 1))[s / 2]? = some v.val) (g2 : Mk h c tr (k - 1) (2 * i + 1) (s / 2 + 1) v) (g3 : Inv h c tr (k - 1) (2 * i + 1) (s / 2 + 1) r') :
    Flt h c b tl tr k i m (s + 1) { H with r := r', ys := H.ys ++ [v], q := (H.xs.filter fun x => agree b x.val v.val).map fun x => (x, v) } := by
  have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
  have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
  have dn := disc_right (agree b) (E h c tl (k - 1) (2 * i)) _ hp g1
  refine ⟨by rw [e2]; exact e.l, by rw [e3]; exact g3, by rw [e2]; exact e.xs, by rw [e3, take_next g1, List.map_append, e.ys]; rfl, ?_,
    by rw [e2]; exact e.gx, ?_, ?_, by rw [e2]; exact e.lx, by rw [e3]; exact lt_of_get g1, by rw [dn, List.length_append]; omega⟩
  · show List.map _ _ = _
    rw [new_right, e.xs, dn, ← hd, List.drop_left]
  · intro x hx
    rw [e3]
    rcases List.mem_append.1 hx with hx | hx
    · exact (e.gy x hx).mono _ _ (by omega)
    · rw [List.mem_singleton.1 hx]; exact g2
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact ⟨hy.1, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩

/-- If the children deliver what half-step `S` needs, the fill finds a pair. -/
theorem fill_go {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} (hl : Nx h c tl (k - 1) (2 * i) nl)
    (hr : Nx h c tr (k - 1) (2 * i + 1) nr) {m S : Nat} (gl : Go h c tl (k - 1) (2 * i) nl ((S + 1) / 2)) (gr : Go h c tr (k - 1) (2 * i + 1) nr (S / 2))
    (hS : m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) S).length) : ∀ fuel H s, Flt h c b tl tr k i m s H → S ≤ fuel + s →
      (evalWithAnswerFn h (fillM b nl nr fuel H)).1 = true
  | fuel, H, s, e, hf => by
    by_cases hq : H.q = []
    swap
    · have : (!H.q.isEmpty) = true := by simpa [List.isEmpty_iff] using hq
      have : fillM b nl nr fuel H = pure (true, H) := by cases fuel <;> simp [fillM, this]
      rw [this]; rfl
    have hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m := by
      have := e.q
      rw [hq] at this
      exact le_antisymm (List.drop_eq_nil_iff.1 this.symm) e.lm
    have hsS : s < S := by
      by_contra hc
      have := (ShrincsGolfCandidate.Match.disc_prefix (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) (not_lt.1 hc)).length_le
      omega
    have ha : H.xs.length = (s + 1) / 2 := by rw [← List.length_map (f := VT.val), e.xs, List.length_take, min_eq_left e.lx]
    have hb : H.ys.length = s / 2 := by rw [← List.length_map (f := VT.val), e.ys, List.length_take, min_eq_left e.ly]
    match fuel with
    | 0 => omega
    | fuel + 1 =>
      rw [fillM, if_neg (by simp [hq])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (by omega), evalWithAnswerFn_bind]
        have p2 := (hl _ _ e.l).2
        have p3 := gl _ _ (by omega) e.l
        generalize evalWithAnswerFn h (nl H.l) = y at p2 p3 ⊢
        obtain ⟨y, l'⟩ := y
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
        · exact fill_go hl hr gl gr hS fuel _ (s + 1) (fl_left h c e hp hd g1 g2 g3) (by omega)
        · cases p3
      · rw [if_neg (by omega), evalWithAnswerFn_bind]
        have p2 := (hr _ _ e.r).2
        have p3 := gr _ _ (by omega) e.r
        generalize evalWithAnswerFn h (nr H.r) = y at p2 p3 ⊢
        obtain ⟨y, r'⟩ := y
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
        · exact fill_go hl hr gl gr hS fuel _ (s + 1) (fl_right h c e (by omega) hd g1 g2 g3) (by omega)
        · cases p3

/-- **No twin, no stop.** -/
theorem next_go : ∀ {t : Tr} {k i u : Nat}, Ok h c t k i u → Nf h c t k i u → Go h c t k i (nextM c t k i) u
  | .tip r, k, i, u, ho, hn, m, .tip seen, hm, e => by
    have ho : u ≤ r := ho
    obtain ⟨e1, rfl, e2⟩ := e
    rw [nextM]
    simp only [List.length_map, List.length_range]
    rw [if_pos (by omega)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have ev : merkleNodeOf (h (c.ask k i m (c.lv k i).1 (c.lv k i).2)) = tv h c k i m := rfl
    have hc : tv h c k i m ∉ (List.range m).map (tv h c k i) := fun hc => by
      have := Nf.nodup h c (Nf.mono h c (show m + 1 ≤ u from hm) hn)
      rw [E, ← List.map_take, List.take_range, min_eq_left (by omega), List.range_succ, List.map_append] at this
      exact (List.nodup_append'.1 this).2.2 hc (List.mem_singleton.2 rfl)
    simp only [ev]
    rw [if_neg (by simpa using hc)]; rfl
  | .tip _, _, _, _, _, _, _, .join .., _, e => e.elim
  | .join .., _, _, _, _, _, _, .tip _, _, e => e.elim
  | .join b n tl tr, k, i, u, ho, hn, m, .join seen l r xs ys q, hm, e => by
    obtain ⟨o1, o2, o3, o4⟩ := Ok.mono h c (show m + 1 ≤ u from hm) ho
    obtain ⟨n1, n2, n3⟩ := Nf.mono h c (show m + 1 ≤ u from hm) hn
    have e0 := e
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    have hlen : seen.length = m := by rw [e3, List.length_map, List.length_take, min_eq_left e2]
    have hS := dt_ta h c o2
    rw [dt, ← len_dI] at hS
    have hg := fill_go h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) (next_go o3 n2) (next_go o4 n3) hS (tl.cap + tr.cap)
      ⟨l, r, xs, ys, q⟩ _ e5 (by
        have a1 : (XL h c tl k i).length ≤ tl.cap := E_len h c tl (k - 1) (2 * i)
        have a2 : (XR h c tr k i).length ≤ tr.cap := E_len h c tr (k - 1) (2 * i + 1)
        have := ta_le h c b tl tr k i (m + 1)
        omega)
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩ _ e5
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    -- the new value is entry `m`, by `next_spec`
    obtain ⟨-, p3⟩ := next_spec h c (.join b n tl tr) k i m _ e0
    rw [nextM, hlen, if_pos (by omega)] at p3 ⊢
    simp only [evalWithAnswerFn_bind] at p3 ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩) = y at hg p2 p3 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    obtain rfl : ok = true := hg
    rcases p2 with ⟨-, o, s, f1, f2⟩ | ⟨a, _⟩
    swap
    · cases a
    dsimp only at o f1 f2
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, -⟩ := List.cons.inj hq
    have tk : (D h c b tl tr k i).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).take (m + 1) := take_disc _ _ _ t1 t2
    have hgD : (D h c b tl tr k i)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b tl tr k i).take (m + 1))[m]? = (D h c b tl tr k i)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have ev : merkleNodeOf (h (c.ask k i 0 p.1.val p.2.val)) = jv h c k i (p.1.val, p.2.val) := rfl
    have hc : jv h c k i (p.1.val, p.2.val) ∉ seen.map Prod.snd := fun hc => by
      have e6 : seen.map Prod.snd = ((D h c b tl tr k i).take m).map (jv h c k i) := by rw [e3, List.map_map]; rfl
      have e7 : (E h c (.join b n tl tr) k i).take (m + 1) = ((D h c b tl tr k i).take (m + 1)).map (jv h c k i) := by
        rw [E, ← List.map_take, dl, List.take_take, min_eq_left o1]; rfl
      rw [e7, take_next hgD, List.map_append] at n1
      rw [e6] at hc
      exact (List.nodup_append'.1 n1).2.2 hc (List.mem_singleton.2 rfl)
    simp only [ev]
    rw [if_neg (by simpa using hc)]; rfl

end
end ShrincsGolfCandidate.S2769.SearchP
