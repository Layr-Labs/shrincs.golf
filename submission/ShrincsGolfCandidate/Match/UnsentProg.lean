-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolfCandidate.Match.SearchUP

/-!
# The search of trees 0 to 2 and F: program and scheme (`UnsentProg.lean`)

`fullUP` (`SearchUP.lean`) is the program's search, `fullU` (`SkelSearch.lean`) that of the scheme. For every hash:
* `fullUP_eq`: same result; the program also returns the answer of the accepted pair.
* `fullUP_mem`: the program asks every input that `fullU` asks (and more only after a twin).
* `fullUP_good`: on a good hash the same calls in the same order. `fullUP_len`, `fullUP_clean`: without twins the same number, including repeated guards.
* `fullUP_calls`: at most `n + Tr.lazyHard` calls, twins or not.

`Rel`, `next_sm`, `fill_sm`: one step of both first phases. The scheme stops at the first twin; the program goes on, and the twin stays in its lists (`twins_next`).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match (disc lt_tauH)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

/-! ### A twin stays -/

theorem twins_fill {b : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : ∀ s, s.twins = true → (evalWithAnswerFn h (nl s)).2.twins = true)
    (hr : ∀ s, s.twins = true → (evalWithAnswerFn h (nr s)).2.twins = true) : ∀ (fuel : Nat) (H : HalfP), (H.l.twins || H.r.twins) = true →
      ((evalWithAnswerFn h (fillP b nl nr fuel H)).2.l.twins || (evalWithAnswerFn h (fillP b nl nr fuel H)).2.r.twins) = true
  | 0, _, e => e
  | fuel + 1, H, e => by
    rw [fillP]
    split_ifs
    · exact e
    · rw [evalWithAnswerFn_bind]
      have g := hl H.l
      generalize evalWithAnswerFn h (nl H.l) = y at g ⊢
      obtain ⟨ok, l'⟩ := y
      have e' : (l'.twins || H.r.twins) = true := by rw [Bool.or_eq_true] at e ⊢; exact e.imp_left g
      cases ok
      · exact e'
      · exact twins_fill hl hr fuel _ e'
    · rw [evalWithAnswerFn_bind]
      have g := hr H.r
      generalize evalWithAnswerFn h (nr H.r) = y at g ⊢
      obtain ⟨ok, r'⟩ := y
      have e' : (H.l.twins || r'.twins) = true := by rw [Bool.or_eq_true] at e ⊢; exact e.imp_right g
      cases ok
      · exact e'
      · exact twins_fill hl hr fuel _ e'

theorem dup_app {es : List PEnt} {e : PEnt} (hn : ¬ (es.map PEnt.v).Nodup) : ¬ ((es ++ [e]).map PEnt.v).Nodup := fun g =>
  hn (g.sublist (by rw [List.map_append]; exact List.sublist_append_left _ _))

theorem twins_next : ∀ t k i s, s.twins = true → (evalWithAnswerFn h (nextP c t k i s)).2.twins = true
  | .tip r, k, i, .tip es, e => by
    rw [nextP]
    split_ifs
    · rw [evalWithAnswerFn_bind]
      have e : ¬ (es.map PEnt.v).Nodup := by simpa [PSt.twins] using e
      have := dup_app (e := evalWithAnswerFn h (tipP c k i es.length)) e
      change (!decide ((es ++ [_]).map PEnt.v).Nodup) = true
      simpa using this
    · exact e
  | .join b n tl tr, k, i, .join es l r s q, e => by
    rw [nextP]
    split_ifs
    swap
    · exact e
    rw [evalWithAnswerFn_bind]
    have g := twins_fill h (b := b) (twins_next tl (k - 1) (2 * i)) (twins_next tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, s, q⟩
    generalize evalWithAnswerFn h (fillP b _ _ (tl.cap + tr.cap) ⟨l, r, s, q⟩) = y at g ⊢
    obtain ⟨ok, ⟨l', r', s', q'⟩⟩ := y
    have e : ¬ (es.map PEnt.v).Nodup ∨ (l.twins || r.twins) = true := by simpa [PSt.twins, or_assoc] using e
    have key : ∀ es', (¬ (es.map PEnt.v).Nodup → ¬ (es'.map PEnt.v).Nodup) → ∀ s q, (PSt.join es' l' r' s q).twins = true := fun es' hn s q => by
      have : ¬ (es'.map PEnt.v).Nodup ∨ (l'.twins || r'.twins) = true := e.imp hn g
      simpa [PSt.twins, or_assoc] using this
    rcases ok with _ | _ <;> rcases q' with _ | ⟨p, q'⟩
    · exact key _ id _ _
    · exact key _ id _ _
    · exact key _ id _ _
    · dsimp only
      rw [evalWithAnswerFn_bind]
      exact key _ dup_app _ _
  | .tip _, _, _, .join .., e => e
  | .join .., _, _, .tip _, e => e

/-! ### One step of both first phases -/

theorem inv_clean : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → s.clean = true
  | .tip _, _, _, _, .tip _, e => by simpa [St.clean] using e.2.2
  | .join .., _, _, _, .join .., e => by
    obtain ⟨-, -, rfl, e4, e5⟩ := e
    have a := inv_clean e5.l
    have b := inv_clean e5.r
    simp only [St.clean, Bool.and_eq_true, decide_eq_true_eq, List.map_map]
    exact ⟨⟨e4, a⟩, b⟩
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim
theorem inv_lone {t : Tr} {k i m : Nat} {s : St} (e : Inv h c t k i m s) : (stP h c t k i m).twins = false := (twins_iff h c t k i m).2 (inv_ok h c e).2

/-- The scheme's step `y` with calls `LM`, the program's step `z` with calls `LP`: both go on, or the scheme has met a twin, or both lists end. -/
def Rel (t : Tr) (k i : Nat) (LM : List Query) (y : Option VT × St) (LP : List Query) (z : Bool × PSt) : Prop :=
  (y.1.isSome = true ∧ LM = LP) ∨ (y.1 = none ∧ y.2.clean = false ∧ z.2.twins = true ∧ LM <+: LP ∧ ¬ Nt h c t k i) ∨
    (y.1 = none ∧ y.2.clean = true ∧ z.2.twins = false ∧ z.1 = false ∧ LM = LP)
def Sm (t : Tr) (k i : Nat) (nx : St → OracleComp HashSpec (Option VT × St)) (np : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ m s, Inv h c t k i m s →
  Rel h c t k i (asked h (nx s)) (evalWithAnswerFn h (nx s)) (asked h (np (stP h c t k i m))) (evalWithAnswerFn h (np (stP h c t k i m)))

/-- The same for a fill. -/
def RelH (tl tr : Tr) (k i : Nat) (LM : List Query) (y : Bool × Half) (LP : List Query) (z : Bool × HalfP) : Prop :=
  (y.1 = true ∧ LM = LP) ∨
  (y.1 = false ∧ (y.2.l.clean && y.2.r.clean) = false ∧ (z.2.l.twins || z.2.r.twins) = true ∧ LM <+: LP ∧ ¬ (Nt h c tl (k - 1) (2 * i) ∧ Nt h c tr (k - 1) (2 * i + 1))) ∨
  (y.1 = false ∧ (y.2.l.clean && y.2.r.clean) = true ∧ (z.2.l.twins || z.2.r.twins) = false ∧ z.1 = false ∧ LM = LP ∧
    y.2.xs.map VT.val = (XL h c tl k i).take ((z.2.s + 1) / 2) ∧ y.2.ys.map VT.val = (XR h c tr k i).take (z.2.s / 2) ∧
    (z.2.s + 1) / 2 ≤ (XL h c tl k i).length ∧ z.2.s / 2 ≤ (XR h c tr k i).length)

theorem hf_left {b : Nat} {tl tr : Tr} {k i m s : Nat} (hp : s % 2 = 0) (hd : (dt h c b tl tr k i s).length = m) :
    (⟨stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1), (hf h c b tl tr k i m s).r, (hf h c b tl tr k i m s).s + 1,
      newP b (stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)).es (hf h c b tl tr k i m s).r.es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
  have e2 : (s + 1) / 2 = s / 2 := by omega
  have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
  have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2)) (.inl (by omega)) (.inl (by omega))
  simp only [hf, HalfP.mk.injEq]
  refine ⟨by rw [e3, e2], by rw [e2], trivial, ?_⟩
  rw [dt, dn, ← hd, List.drop_left]
theorem hf_right {b : Nat} {tl tr : Tr} {k i m s : Nat} (hp : ¬ s % 2 = 0) (hd : (dt h c b tl tr k i s).length = m) :
    (⟨(hf h c b tl tr k i m s).l, stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1), (hf h c b tl tr k i m s).s + 1,
      newP b (hf h c b tl tr k i m s).l.es (stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1)).es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
  have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
  have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
  have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2 + 1)) (.inl (by omega)) (.inl (by omega))
  simp only [hf, HalfP.mk.injEq]
  refine ⟨by rw [e2], by rw [e3], trivial, ?_⟩
  rw [dt, dn, ← hd, List.drop_left]

theorem fill_sm {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} {pl pr : PSt → OracleComp HashSpec (Bool × PSt)}
    (hl : Nx h c tl (k - 1) (2 * i) nl) (hr : Nx h c tr (k - 1) (2 * i + 1) nr) (hl' : NxP h c tl (k - 1) (2 * i) pl) (hr' : NxP h c tr (k - 1) (2 * i + 1) pr)
    (sl : Sm h c tl (k - 1) (2 * i) nl pl) (sr : Sm h c tr (k - 1) (2 * i + 1) nr pr) (tl' : ∀ s, s.twins = true → (evalWithAnswerFn h (pl s)).2.twins = true)
    (tr' : ∀ s, s.twins = true → (evalWithAnswerFn h (pr s)).2.twins = true) (m : Nat) : ∀ fuel H s, Flt h c b tl tr k i m s H →
      RelH h c tl tr k i (asked h (fillM b nl nr fuel H)) (evalWithAnswerFn h (fillM b nl nr fuel H)) (asked h (fillP b pl pr fuel (hf h c b tl tr k i m s)))
        (evalWithAnswerFn h (fillP b pl pr fuel (hf h c b tl tr k i m s)))
  | fuel, H, s, e => by
    have hq0 := e.q
    rw [disc_dI, ← List.map_drop] at hq0
    by_cases hq : H.q = []
    swap
    · have h1 : (!H.q.isEmpty) = true := by simpa [List.isEmpty_iff] using hq
      have h2 : (!(hf h c b tl tr k i m s).q.isEmpty) = true := by
        have : (hf h c b tl tr k i m s).q ≠ [] := fun a => hq (List.map_eq_nil_iff.1 (hq0.trans (by
          change List.drop m (dI b (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s) = [] at a
          rw [a]; rfl)))
        simpa [List.isEmpty_iff] using this
      have h3 : fillM b nl nr fuel H = pure (true, H) := by cases fuel <;> simp [fillM, h1]
      have h4 : fillP b pl pr fuel (hf h c b tl tr k i m s) = pure (true, hf h c b tl tr k i m s) := by cases fuel <;> simp [fillP, h2]
      rw [h3, h4]; exact .inl ⟨rfl, rfl⟩
    have q0 : (hf h c b tl tr k i m s).q = [] := by rw [hq] at hq0; exact List.map_eq_nil_iff.1 hq0.symm
    have hd' : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m := by
      have := e.q
      rw [hq] at this
      exact le_antisymm (List.drop_eq_nil_iff.1 this.symm) e.lm
    have hd : (dt h c b tl tr k i s).length = m := by rw [← len_dI]; exact hd'
    have ha : H.xs.length = (s + 1) / 2 := by rw [← List.length_map (f := VT.val), e.xs, List.length_take, min_eq_left e.lx]
    have hb : H.ys.length = s / 2 := by rw [← List.length_map (f := VT.val), e.ys, List.length_take, min_eq_left e.ly]
    have cl := inv_clean h c e.l
    have cr := inv_clean h c e.r
    have wl : (hf h c b tl tr k i m s).l.twins = false := inv_lone h c e.l
    have wr : (hf h c b tl tr k i m s).r.twins = false := inv_lone h c e.r
    match fuel with
    | 0 =>
      refine .inr (.inr ⟨?_, ?_, ?_, ?_, rfl, e.xs, e.ys, e.lx, e.ly⟩)
      · change (!H.q.isEmpty) = false; rw [hq]; rfl
      · change (H.l.clean && H.r.clean) = true; rw [cl, cr]; rfl
      · change ((hf h c b tl tr k i m s).l.twins || (hf h c b tl tr k i m s).r.twins) = false; rw [wl, wr]; rfl
      · change (!(hf h c b tl tr k i m s).q.isEmpty) = false; rw [q0]; rfl
    | fuel + 1 =>
      rw [fillM, fillP, if_neg (show ¬ (!H.q.isEmpty) = true by simp [hq]), if_neg (show ¬ (!(hf h c b tl tr k i m s).q.isEmpty) = true by simp [q0])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (show H.xs.length = H.ys.length by omega), if_pos (show (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        simp only [asked_bind, evalWithAnswerFn_bind]
        have p1 := (hl _ _ e.l).2
        have p2 := (hl' _ (inv_ok h c e.l).1).2
        have p3 := sl _ _ e.l
        change (_ ∧ evalWithAnswerFn h (pl (hf h c b tl tr k i m s).l) = _) ∨ _ at p2
        change Rel h c _ _ _ _ _ (asked h (pl (hf h c b tl tr k i m s).l)) (evalWithAnswerFn h (pl (hf h c b tl tr k i m s).l)) at p3
        generalize asked h (nl H.l) = LM at p3 ⊢
        generalize asked h (pl (hf h c b tl tr k i m s).l) = LP at p3 ⊢
        generalize evalWithAnswerFn h (nl H.l) = y at p1 p3 ⊢
        generalize evalWithAnswerFn h (pl (hf h c b tl tr k i m s).l) = z at p2 p3 ⊢
        obtain ⟨y, l'⟩ := y
        obtain ⟨ok, l2⟩ := z
        rcases p3 with ⟨a1, rfl⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, rfl⟩
        · rcases p1 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
          swap
          · cases a1
          rcases p2 with ⟨-, g4⟩ | ⟨g4, _⟩
          swap
          · exact absurd (inv_ok h c g3).1 g4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj g4
          dsimp only
          rw [if_pos rfl, hf_left h c hp hd]
          rcases fill_sm hl hr hl' hr' sl sr tl' tr' m fuel _ (s + 1) (fl_left h c e hp hd' g1 g2 g3) with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5, b6⟩
          · exact .inl ⟨b1, by rw [b2]⟩
          · exact .inr (.inl ⟨b1, b2, b3, (List.prefix_append_right_inj _).2 b4, b5⟩)
          · exact .inr (.inr ⟨b1, b2, b3, b4, by rw [b5], b6⟩)
        · obtain rfl : y = none := a1
          refine .inr (.inl ⟨rfl, ?_, ?_, ?_, fun g => a5 g.1⟩)
          · change (l'.clean && H.r.clean) = false; rw [show l'.clean = false from a2]; rfl
          · have a3 : l2.twins = true := a3
            cases ok
            · change (l2.twins || _) = true; rw [a3]; rfl
            · exact twins_fill h tl' tr' fuel _ (by rw [a3]; rfl)
          · simp only [asked_pure, List.append_nil]; exact a4.trans (List.prefix_append _ _)
        · obtain rfl : y = none := a1
          obtain rfl : ok = false := a4
          refine .inr (.inr ⟨rfl, ?_, ?_, rfl, rfl, e.xs, e.ys, e.lx, e.ly⟩)
          · change (l'.clean && H.r.clean) = true; rw [show l'.clean = true from a2, cr]; rfl
          · change (l2.twins || (hf h c b tl tr k i m s).r.twins) = false; rw [show l2.twins = false from a3, wr]; rfl
      · rw [if_neg (show ¬ H.xs.length = H.ys.length by omega), if_neg (show ¬ (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        simp only [asked_bind, evalWithAnswerFn_bind]
        have p1 := (hr _ _ e.r).2
        have p2 := (hr' _ (inv_ok h c e.r).1).2
        have p3 := sr _ _ e.r
        change (_ ∧ evalWithAnswerFn h (pr (hf h c b tl tr k i m s).r) = _) ∨ _ at p2
        change Rel h c _ _ _ _ _ (asked h (pr (hf h c b tl tr k i m s).r)) (evalWithAnswerFn h (pr (hf h c b tl tr k i m s).r)) at p3
        generalize asked h (nr H.r) = LM at p3 ⊢
        generalize asked h (pr (hf h c b tl tr k i m s).r) = LP at p3 ⊢
        generalize evalWithAnswerFn h (nr H.r) = y at p1 p3 ⊢
        generalize evalWithAnswerFn h (pr (hf h c b tl tr k i m s).r) = z at p2 p3 ⊢
        obtain ⟨y, r'⟩ := y
        obtain ⟨ok, r2⟩ := z
        rcases p3 with ⟨a1, rfl⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, rfl⟩
        · rcases p1 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
          swap
          · cases a1
          rcases p2 with ⟨-, g4⟩ | ⟨g4, _⟩
          swap
          · exact absurd (inv_ok h c g3).1 g4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj g4
          dsimp only
          rw [if_pos rfl, hf_right h c hp hd]
          rcases fill_sm hl hr hl' hr' sl sr tl' tr' m fuel _ (s + 1) (fl_right h c e (by omega) hd' g1 g2 g3) with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5, b6⟩
          · exact .inl ⟨b1, by rw [b2]⟩
          · exact .inr (.inl ⟨b1, b2, b3, (List.prefix_append_right_inj _).2 b4, b5⟩)
          · exact .inr (.inr ⟨b1, b2, b3, b4, by rw [b5], b6⟩)
        · obtain rfl : y = none := a1
          refine .inr (.inl ⟨rfl, ?_, ?_, ?_, fun g => a5 g.2⟩)
          · change (H.l.clean && r'.clean) = false; rw [show r'.clean = false from a2, Bool.and_false]
          · have a3 : r2.twins = true := a3
            cases ok
            · change (_ || r2.twins) = true; rw [a3, Bool.or_true]
            · exact twins_fill h tl' tr' fuel _ (by rw [a3, Bool.or_true])
          · simp only [asked_pure, List.append_nil]; exact a4.trans (List.prefix_append _ _)
        · obtain rfl : y = none := a1
          obtain rfl : ok = false := a4
          refine .inr (.inr ⟨rfl, ?_, ?_, rfl, rfl, e.xs, e.ys, e.lx, e.ly⟩)
          · change (H.l.clean && r'.clean) = true; rw [show r'.clean = true from a2, cl]; rfl
          · change ((hf h c b tl tr k i m s).l.twins || r2.twins) = false; rw [show r2.twins = false from a3, wl]; rfl

/-- Both fills find the same half-step, and the waiting pairs are the same. -/
theorem fill_both {b : Nat} {tl tr : Tr} {k i m s fuel : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hs : ∀ s' < s, (dt h c b tl tr k i s').length ≤ m)
    (hfu : tl.cap + tr.cap ≤ fuel + s)
    (ht : (evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel H)).1 = true) :
    ∃ S H', evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel H) = (true, H') ∧ H'.q ≠ [] ∧
      evalWithAnswerFn h (fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) fuel (hf h c b tl tr k i m s)) = (true, hf h c b tl tr k i m S) ∧
      Flt h c b tl tr k i m S H' ∧ (∀ s' < S, (dt h c b tl tr k i s').length ≤ m) ∧ m + 1 ≤ (dt h c b tl tr k i S).length ∧ ta h c b tl tr k i (m + 1) = S ∧
      S ≤ (XL h c tl k i).length + (XR h c tr k i).length := by
  obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) m fuel H s e (fun s' hs' => by rw [len_dI]; exact hs s' hs') hfu
  obtain ⟨-, q2⟩ := fillP_spec h c (b := b) (nextP_spec h c tl (k - 1) (2 * i)) (nextP_spec h c tr (k - 1) (2 * i + 1)) m fuel s (inv_ok h c e.l).1 (inv_ok h c e.r).1 hs
    (by rw [← len_dI]; exact e.lm) hfu
  generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel H) = y at ht p2 ⊢
  obtain ⟨ok, H'⟩ := y
  obtain rfl : ok = true := ht
  rcases p2 with ⟨-, o2, S, f1, f2⟩ | ⟨a, _⟩
  swap
  · cases a
  obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
  have kl := (inv_ok h c f1.l).1
  have kr := (inv_ok h c f1.r).1
  rw [len_dI] at t2
  refine ⟨S, H', rfl, o2, ?_, f1, fun s' hs' => by rw [← len_dI]; exact f2 s' hs', t2, t3, t1⟩
  rcases q2 with ⟨S', z1, -, -, -, z5⟩ | ⟨-, -, -, -, -, -, z7⟩
  · rw [z1, show S' = S from z5.symm.trans t3]
  · rw [t3] at z7
    exact absurd ⟨t2.trans (prefix_dI _ _ _ t1).length_le, kl, kr⟩ z7

/-- The waiting pairs, by index. -/
theorem wait_eq {b : Nat} {tl tr : Tr} {k i m S : Nat} {H : Half} (f : Flt h c b tl tr k i m S H) :
    H.q = (hf h c b tl tr k i m S).q.map fun p => ((hf h c b tl tr k i m S).l.pick p.1, (hf h c b tl tr k i m S).r.pick p.2) := by
  have kl := (inv_ok h c f.l).1
  have kr := (inv_ok h c f.r).1
  have hq := f.q
  rw [disc_dI, ← List.map_drop] at hq
  have hl := congrArg List.length hq
  rw [List.length_map, List.length_map] at hl
  have hl : H.q.length = (hf h c b tl tr k i m S).q.length := hl
  refine List.ext_getElem (by rw [List.length_map]; exact hl) fun n h1 h2 => ?_
  rw [List.getElem_map]
  have h3 : n < (hf h c b tl tr k i m S).q.length := by omega
  have pm := f.gq _ (List.getElem_mem h1)
  have ev : Prod.map VT.val VT.val H.q[n] = vp (XL h c tl k i) (XR h c tr k i) (hf h c b tl tr k i m S).q[n] := by
    have := congrArg (fun l => l[n]?) hq
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1] at this
    have h4 : (List.drop m (dI b (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) S))[n]? = some (hf h c b tl tr k i m S).q[n] := List.getElem?_eq_getElem h3
    rw [h4] at this
    exact Option.some.inj this
  have w := List.mem_of_mem_drop (show (hf h c b tl tr k i m S).q[n] ∈ List.drop m (dt h c b tl tr k i S) from List.getElem_mem h3)
  generalize (hf h c b tl tr k i m S).q[n] = w' at ev w
  generalize H.q[n] = p at ev pm
  obtain ⟨-, b1, -, b3, -⟩ := mem_dI _ _ _ w
  have hv := Prod.ext_iff.1 ev
  refine Prod.ext ?_ ?_
  · refine alone_uniq h c (Inv.alone h c f.l (f.gx _ pm.1)) (Inv.alone h c f.l (pick_mk h c kl b1)) ?_
    rw [pick_val]; exact hv.1.trans (at_stP h c _ _ _ b1).symm
  · refine alone_uniq h c (Inv.alone h c f.r (f.gy _ pm.2)) (Inv.alone h c f.r (pick_mk h c kr b3)) ?_
    rw [pick_val]; exact hv.2.trans (at_stP h c _ _ _ b3).symm

theorem next_sm : ∀ t k i, Sm h c t k i (nextM c t k i) (nextP c t k i)
  | .tip r, k, i, m, .tip seen, e => by
    have e0 := e
    have hc := inv_clean h c e
    have hw := inv_lone h c e
    have hlen := Ok.len h c (inv_ok h c e).1
    obtain ⟨-, p2⟩ := nextP_spec h c (.tip r) k i m (inv_ok h c e).1
    obtain ⟨e1, e2, e3⟩ := e
    have hs : seen.length = m := by rw [e2]; simp
    rw [stP] at p2 hw ⊢
    rw [nextP] at p2 ⊢
    rw [nextM]
    rw [hlen] at p2 ⊢
    rw [hs]
    by_cases hm : m < r
    swap
    · rw [if_neg hm, if_neg hm]
      exact .inr (.inr ⟨rfl, hc, hw, rfl, rfl⟩)
    rw [if_pos hm] at p2 ⊢
    rw [if_pos hm]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_tipP, eval_tipP, asked_pure, evalWithAnswerFn_pure, asked_hQuery, evalWithAnswerFn_hQuery, List.append_nil] at p2 ⊢
    have ev : evalWithAnswerFn h (c.finish k i (h (c.ask k i m (c.lv k i).1 (c.lv k i).2))) = (tv h c k i m, (tipOut h c k i m).2) := rfl
    simp only [ev]
    by_cases hd : tv h c k i m ∈ seen
    swap
    · rw [if_neg (by simpa using hd)]; exact .inl ⟨rfl, rfl⟩
    rw [if_pos (by simpa using hd)]
    have bad : ¬ ((E h c (.tip r) k i).take (m + 1)).Nodup := fun hn => by
      rw [E, ← List.map_take, List.take_range, min_eq_left (by omega), List.range_succ, List.map_append, ← e2] at hn
      exact (List.nodup_append'.1 hn).2.2 hd (List.mem_singleton.2 rfl)
    refine .inr (.inl ⟨rfl, ?_, ?_, List.prefix_refl _, fun hn => bad ((Nt.nodup h c hn).sublist (List.take_sublist _ _))⟩)
    · have : ¬ (seen ++ [tv h c k i m]).Nodup := fun hn => (List.nodup_append'.1 hn).2.2 hd (List.mem_singleton.2 rfl)
      simpa [St.clean] using this
    · rcases p2 with ⟨-, g⟩ | ⟨-, g, -⟩
      · rw [g]
        by_contra hn
        exact bad ((twins_iff h c (.tip r) k i (m + 1)).1 (by simpa using hn))
      · cases g
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, m, .join seen l r xs ys q, e => by
    have hc := inv_clean h c e
    have hw := inv_lone h c e
    have ho := (inv_ok h c e).1
    have hlen := Ok.len h c ho
    have hnd := Inv.nodup h c e
    obtain ⟨-, p2⟩ := nextP_spec h c (.join b n tl tr) k i m ho
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    have hs : seen.length = m := by rw [e3, List.length_map, List.length_take, min_eq_left e2]
    have hsm : ∀ s' < ta h c b tl tr k i m, (dt h c b tl tr k i s').length ≤ m := fun s' hs' => by
      have := (((lt_tauH _ _ _ _ _).1 hs').2).le; rwa [len_dI] at this
    have fs := fill_sm h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) (nextP_spec h c tl (k - 1) (2 * i)) (nextP_spec h c tr (k - 1) (2 * i + 1))
      (next_sm tl (k - 1) (2 * i)) (next_sm tr (k - 1) (2 * i + 1)) (twins_next h c tl _ _) (twins_next h c tr _ _) m (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩ _ e5
    have fb := fill_both h c (b := b) (fuel := tl.cap + tr.cap) e5 hsm (Nat.le_add_right _ _)
    have tf := twins_fill h (b := b) (twins_next h c tl (k - 1) (2 * i)) (twins_next h c tr (k - 1) (2 * i + 1))
    rw [stP] at p2 hw ⊢
    rw [nextP] at p2 ⊢
    rw [nextM]
    rw [hlen] at p2 ⊢
    rw [hs]
    by_cases hm : m < n
    swap
    · rw [if_neg hm, if_neg hm]
      exact .inr (.inr ⟨rfl, hc, hw, rfl, rfl⟩)
    rw [if_pos hm] at p2 ⊢
    rw [if_pos hm]
    have hfe : (⟨stP h c tl (k - 1) (2 * i) ((ta h c b tl tr k i m + 1) / 2), stP h c tr (k - 1) (2 * i + 1) (ta h c b tl tr k i m / 2), ta h c b tl tr k i m,
      (dt h c b tl tr k i (ta h c b tl tr k i m)).drop m⟩ : HalfP) = hf h c b tl tr k i m (ta h c b tl tr k i m) := rfl
    rw [hfe] at p2 ⊢
    simp only [asked_bind, evalWithAnswerFn_bind] at p2 ⊢
    have wes : ¬ (((EI h c (.join b n tl tr) k i).take m).map PEnt.v).Nodup → False := fun g => g (by rw [List.map_take, EI_v]; exact hnd)
    have cse : (seen.map Prod.snd).Nodup := by rw [e3, List.map_map]; exact e4
    generalize asked h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩) = LM at fs ⊢
    generalize asked h (fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) (hf h c b tl tr k i m (ta h c b tl tr k i m))) = LP at fs ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩) = y at fs fb ⊢
    generalize evalWithAnswerFn h (fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) (hf h c b tl tr k i m (ta h c b tl tr k i m))) = z at fs fb p2 ⊢
    rcases fs with ⟨a1, rfl⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, rfl, -⟩
    · -- both find the pair
      obtain ⟨S, H', rfl, o2, rfl, f1, -, t2, t3, t1⟩ := fb a1
      have hq := wait_eq h c f1
      have okn : Ok h c (.join b n tl tr) k i (m + 1) := by
        refine ⟨hm, t2.trans (prefix_dI _ _ _ t1).length_le, ?_⟩
        rw [t3]; exact ⟨(inv_ok h c f1.l).1, (inv_ok h c f1.r).1⟩
      rcases p2 with ⟨-, p2⟩ | ⟨g, _⟩
      swap
      · exact absurd okn g
      have hv := f1.q
      rw [List.drop_eq_getElem_cons (by rw [len_dI]; exact t2)] at hv
      obtain ⟨l', r', xs', ys', q'⟩ := H'
      generalize hf h c b tl tr k i m S = Z at hq p2 ⊢
      obtain ⟨Zl, Zr, Zs, Zq⟩ := Z
      rcases Zq with _ | ⟨w, ws⟩
      · exact absurd hq o2
      obtain rfl : q' = _ := hq
      rw [List.map_cons, List.map_cons] at hv
      obtain ⟨hv, -⟩ := List.cons.inj hv
      rw [List.map_cons]
      dsimp only at hv p2 ⊢
      simp only [asked_bind, evalWithAnswerFn_bind, asked_askP, asked_pure, evalWithAnswerFn_pure, asked_hQuery, evalWithAnswerFn_hQuery, List.append_nil, pick_val] at p2 ⊢
      rw [p2]
      generalize hP : (Zl.at' w.1, Zr.at' w.2) = P at hv ⊢
      have ev : evalWithAnswerFn h (c.finish k i (h (c.ask k i 0 (Zl.at' w.1) (Zr.at' w.2)))) = (jv h c k i P, (joinOut h c k i P).2) := by rw [← hP]; rfl
      simp only [ev]
      have hgD : (D h c b tl tr k i)[m]? = some P := by
        have a : ((D h c b tl tr k i).take (m + 1))[m]? = (D h c b tl tr k i)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
        have tk : (D h c b tl tr k i).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) S).take (m + 1) :=
          take_disc _ _ _ t1 (by rw [len_dI]; exact t2)
        rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by rw [len_dI]; exact t2), ← hv, ← hP]
        simp only [Prod.map, pick_val]
      by_cases hd : jv h c k i P ∈ seen.map Prod.snd
      swap
      · rw [if_neg (by simpa using hd)]; exact .inl ⟨rfl, rfl⟩
      rw [if_pos (by simpa using hd)]
      have bad : ¬ ((E h c (.join b n tl tr) k i).take (m + 1)).Nodup := fun hn => by
        have e6 : seen.map Prod.snd = ((D h c b tl tr k i).take m).map (jv h c k i) := by rw [e3, List.map_map]; rfl
        have e7 : (E h c (.join b n tl tr) k i).take (m + 1) = ((D h c b tl tr k i).take (m + 1)).map (jv h c k i) := by
          rw [E, ← List.map_take, dl, List.take_take, min_eq_left hm]; rfl
        rw [e7, take_next hgD, List.map_append] at hn
        rw [e6] at hd
        exact (List.nodup_append'.1 hn).2.2 hd (List.mem_singleton.2 rfl)
      refine .inr (.inl ⟨rfl, ?_, ?_, List.prefix_refl _, fun hn => bad ((Nt.nodup h c hn).sublist (List.take_sublist _ _))⟩)
      · have : ¬ ((seen ++ [(P, jv h c k i P)]).map Prod.snd).Nodup := fun hn => by
          rw [List.map_append] at hn; exact (List.nodup_append'.1 hn).2.2 hd (List.mem_singleton.2 rfl)
        change (decide ((seen ++ [(P, jv h c k i P)]).map Prod.snd).Nodup && _ && _) = false
        rw [decide_eq_false this, Bool.false_and, Bool.false_and]
      · by_contra hn
        exact bad (Nf.nodup h c ((twins_iff h c (.join b n tl tr) k i (m + 1)).1 (by simpa using hn)))
    · -- a twin below
      obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
      obtain rfl : ok = false := a1
      refine .inr (.inl ⟨rfl, ?_, ?_, ?_, fun hn => a5 hn.2⟩)
      · have a2 : (l'.clean && r'.clean) = false := a2
        change (decide (seen.map Prod.snd).Nodup && l'.clean && r'.clean) = false
        rw [Bool.and_assoc, a2, Bool.and_false]
      · obtain ⟨ok, ⟨l2, r2, s2, q2⟩⟩ := z
        have a3 : (l2.twins || r2.twins) = true := a3
        have key : ∀ es s q, (PSt.join es l2 r2 s q).twins = true := fun es s q => by rw [PSt.twins, Bool.or_assoc, a3, Bool.or_true]
        rcases ok with _ | _ <;> rcases q2 with _ | ⟨p, q2⟩
        · exact key ..
        · exact key ..
        · exact key ..
        · dsimp only; rw [evalWithAnswerFn_bind]; exact key ..
      · dsimp only
        rw [asked_pure, List.append_nil]
        exact a4.trans (List.prefix_append _ _)
    · -- both lists end
      obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
      obtain rfl : ok = false := a1
      obtain ⟨ok, ⟨l2, r2, s2, q2⟩⟩ := z
      obtain rfl : ok = false := a4
      refine .inr (.inr ⟨rfl, ?_, ?_, rfl, rfl⟩)
      · have a2 : (l'.clean && r'.clean) = true := a2
        change (decide (seen.map Prod.snd).Nodup && l'.clean && r'.clean) = true
        rw [Bool.and_assoc, a2, decide_eq_true cse]; rfl
      · have a3 : (l2.twins || r2.twins) = false := a3
        change (!decide (((EI h c (.join b n tl tr) k i).take m).map PEnt.v).Nodup || l2.twins || r2.twins) = false
        rw [Bool.or_assoc, a3, decide_eq_true (not_not.1 wes)]; rfl

/-! ### Offers -/

end

/-- `offP` for chosen nodes. -/
def offM (c : Ctx) (A : Judge) (k : Nat) : List (VT × VT) → Nat → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256) ⊕ (Nat × Nat))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offM c A k ps (n - 1) (A.left j a)

section
variable {c : Ctx} {A : Judge} {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))} {b : Nat} {tl tr : Tr} {k : Nat}

theorem fillM_wait {nl nr : St → OracleComp HashSpec (Option VT × St)} {H : Half} (h : H.q ≠ []) (fuel : Nat) : fillM b nl nr fuel H = pure (true, H) := by
  have e : H.q.isEmpty = false := by simpa using h
  cases fuel <;> simp [fillM, e]

theorem tryM_off (H : Half) : ∀ (q : List (VT × VT)) (n j : Nat), 1 ≤ n →
    tryM c A rest b tl tr k n j { H with q := q } = (offM c A k q n j >>= fun
      | .inl o => pure (o.map Prod.fst)
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] })
  | [], n, j, _ => by simp [offM]
  | p :: q, n + 1, j, _ => by
    simp only [tryM, offM]
    rw [fillM_wait (by simp), pure_bind, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : A.stop j a = true
      · simp [h1, h2]
      · cases n with
        | zero => simp [h1, h2, tryM]
        | succ n => simp only [h1, h2]; simpa using tryM_off H q (n + 1) (A.left j a) (by omega)

theorem offM_offP (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat),
    offM c A k (ps.map fun p => (l.pick p.1, r.pick p.2)) n j = (offP c A k l r ps n j >>= fun
      | .inl o => pure (.inl (o.map fun x => ((l.pick x.1.1, r.pick x.1.2), x.2)))
      | .inr y => pure (.inr y))
  | [], n, j => by simp [offM, offP]
  | p :: ps, n, j => by
    simp only [List.map_cons, offM, offP, pick_val, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offM_offP l r ps (n - 1) (A.left j a)

/-- The offers of a round. -/
theorem tryM_offP (H : Half) (l r : PSt) (ps : List (Nat × Nat)) (n j : Nat) (hn : 1 ≤ n) (hq : H.q = ps.map fun p => (l.pick p.1, r.pick p.2)) :
    tryM c A rest b tl tr k n j H = (offP c A k l r ps n j >>= fun
      | .inl o => pure (o.map fun x => (l.pick x.1.1, r.pick x.1.2))
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] }) := by
  have e : H = { H with q := ps.map fun p => (l.pick p.1, r.pick p.2) } := by rw [← hq]
  rw [e, tryM_off H _ n j hn, offM_offP, bind_assoc]
  refine bind_congr fun y => ?_
  rcases y with (_ | x) | y <;> simp

/-- A round of `tryM`: first the fill, then the offers. -/
theorem tryM_fill (H : Half) (n j : Nat) (hn : 1 ≤ n) : tryM c A rest b tl tr k n j H =
    (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H >>= fun x => if x.2.q = [] then rest j x.2 else tryM c A rest b tl tr k n j x.2) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [tryM]
  refine bind_congr fun x => ?_
  obtain ⟨ok, ⟨l, r, xs, ys, q⟩⟩ := x
  rcases q with _ | ⟨p, q⟩
  · simp
  · simp only [reduceCtorEq, if_false]
    rw [tryM, fillM_wait (by simp), pure_bind]

end

section
variable (h : Hash) (c : Ctx) (A : Judge)

/-- What one list of offers gives. -/
theorem off_facts (k : Nat) (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat), 1 ≤ n → (asked h (offP c A k l r ps n j)).length ≤ n ∧
    (∀ p a, evalWithAnswerFn h (offP c A k l r ps n j) = .inl (some (p, a)) → a = h (c.ask k 0 0 (l.at' p.1) (r.at' p.2))) ∧
    (∀ n' j', evalWithAnswerFn h (offP c A k l r ps n j) = .inr (n', j') → 1 ≤ n' ∧ n' + ps.length = n ∧ n' + (asked h (offP c A k l r ps n j)).length = n)
  | [], n, j, hn => by
    refine ⟨Nat.zero_le _, fun p a e => ?_, fun n' j' e => ?_⟩
    · cases e
    · cases e; exact ⟨hn, rfl, rfl⟩
  | p :: ps, n, j, hn => by
    rw [offP]
    rw [asked_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, asked_hQuery, List.length_append, List.length_singleton]
    obtain ⟨x, hx⟩ : ∃ x, x = h (c.ask k 0 0 (l.at' p.1) (r.at' p.2)) := ⟨_, rfl⟩
    rw [← hx]
    by_cases h1 : A x = true
    · rw [if_pos h1]
      refine ⟨hn, fun p' a e => ?_, fun n' j' e => ?_⟩
      · cases e; exact hx
      · cases e
    rw [if_neg h1]
    by_cases h2 : (A.stop j x || n == 1) = true
    · rw [if_pos h2]
      refine ⟨hn, fun p' a e => ?_, fun n' j' e => ?_⟩ <;> cases e
    · rw [if_neg h2]
      have h3 : n ≠ 1 := fun e => h2 (by simp [e])
      obtain ⟨i1, i2, i3⟩ := off_facts k l r ps (n - 1) (A.left j x) (by omega)
      refine ⟨by omega, i2, fun n' j' e => ?_⟩
      obtain ⟨u1, u2, u3⟩ := i3 n' j' e
      rw [List.length_cons]
      exact ⟨u1, by omega, by omega⟩

/-! ### After a twin -/

/-- A round of `tryP` after the fill. -/
def bodyP (b : Nat) (tl tr : Tr) (k f n j : Nat) (z : Bool × HalfP) : OracleComp HashSpec (Option ((VT × VT) × BitVec 256)) :=
  if z.1 then offP c A k z.2.l z.2.r z.2.q n j >>= fun
      | .inl (some (p, a)) => pure (if z.2.l.twins || z.2.r.twins then none else some ((z.2.l.pick p.1, z.2.r.pick p.2), a))
      | .inl none => pure none
      | .inr (n, j) => tryP c A b tl tr k f n j { z.2 with q := [] }
  else restUP z.2
theorem tryP_body (b : Nat) (tl tr : Tr) (k f n j : Nat) (H : HalfP) : tryP c A b tl tr k (f + 1) n j H =
    (fillP b (nextP c tl (k - 1) (2 * 0)) (nextP c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H >>= bodyP c A b tl tr k f n j) := by
  rw [tryP]; rfl

theorem body_twin {b : Nat} {tl tr : Tr} {k f : Nat} (ih : ∀ n j H, (H.l.twins || H.r.twins) = true → evalWithAnswerFn h (tryP c A b tl tr k f n j H) = none)
    (n j : Nat) (z : Bool × HalfP) (e : (z.2.l.twins || z.2.r.twins) = true) : evalWithAnswerFn h (bodyP c A b tl tr k f n j z) = none := by
  rw [bodyP]
  split_ifs
  · rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h (offP c A k z.2.l z.2.r z.2.q n j) with (_ | ⟨p, a⟩) | ⟨n', j'⟩
    · rfl
    · rfl
    · exact ih _ _ _ e
  · rfl
/-- **After a twin the program's search gives nothing.** -/
theorem tryP_twin {b : Nat} {tl tr : Tr} {k : Nat} : ∀ f n j H, (H.l.twins || H.r.twins) = true → evalWithAnswerFn h (tryP c A b tl tr k f n j H) = none
  | 0, _, _, _, _ => rfl
  | f + 1, n, j, H, e => by
    rw [tryP_body, evalWithAnswerFn_bind]
    exact body_twin h c A (tryP_twin f) n j _ (twins_fill h (twins_next h c tl _ _) (twins_next h c tr _ _) _ H e)

/-! ### The whole search -/

theorem hf_nil {b : Nat} {tl tr : Tr} {k i m S m' : Nat} (hm : (dt h c b tl tr k i S).length = m') : ({ hf h c b tl tr k i m S with q := [] } : HalfP) = hf h c b tl tr k i m' S := by
  rw [hf, hf, List.drop_eq_nil_of_le hm.le]
/-- Program `P` and scheme `M` from the same state. -/
structure Same (b N : Nat) (tl tr : Tr) (k : Nat) (P : OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (M : OracleComp HashSpec (Option (VT × VT))) : Prop where
  val : evalWithAnswerFn h P = (evalWithAnswerFn h M).map fun p => (p, h (c.ask k 0 0 p.1.val p.2.val))
  pref : asked h M <+: asked h P
  len : Nt h c tl (k - 1) (2 * 0) ∧ Nt h c tr (k - 1) (2 * 0 + 1) → (asked h P).length = (asked h M).length
  good : WFt (.join b N tl tr) → Gd h c (.join b N tl tr) k 0 → asked h P = asked h M

theorem try_same {b N : Nat} {tl tr : Tr} {k : Nat} : ∀ (f n j m s : Nat) (H : Half), H.q = [] → Flt h c b tl tr k 0 m s H → (∀ s' < s, (dt h c b tl tr k 0 s').length ≤ m) →
    m + n = N → 1 ≤ n → tl.cap + tr.cap + 1 ≤ f + s →
    Same h c b N tl tr k (tryP c A b tl tr k f n j (hf h c b tl tr k 0 m s)) (tryM c A restU b tl tr k n j H)
  | 0, n, j, m, s, H, _, e, _, _, _, hfu => by
    have a1 := e.lx
    have a2 := e.ly
    have a3 := E_len h c tl (k - 1) (2 * 0)
    have a4 := E_len h c tr (k - 1) (2 * 0 + 1)
    omega
  | f + 1, n, j, m, s, H, hq, e, hs, hN, hn, hfu => by
    have hd : (dt h c b tl tr k 0 s).length = m := by
      have := e.q
      rw [hq] at this
      have := List.drop_eq_nil_iff.1 this.symm
      rw [len_dI] at this
      exact le_antisymm this (by have := e.lm; rwa [len_dI] at this)
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s e
      (fun s' hs' => by rw [len_dI]; exact hs s' hs') (Nat.le_add_right _ _)
    have fs := fill_sm h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) (nextP_spec h c tl (k - 1) (2 * 0)) (nextP_spec h c tr (k - 1) (2 * 0 + 1))
      (next_sm h c tl (k - 1) (2 * 0)) (next_sm h c tr (k - 1) (2 * 0 + 1)) (twins_next h c tl _ _) (twins_next h c tr _ _) m (tl.cap + tr.cap) H s e
    have fb := fill_both h c (b := b) (fuel := tl.cap + tr.cap) e hs (Nat.le_add_right _ _)
    rw [tryP_body, tryM_fill H n j hn]
    generalize fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H = FM at *
    generalize fillP b (nextP c tl (k - 1) (2 * 0)) (nextP c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) (hf h c b tl tr k 0 m s) = FP at *
    -- a failed fill means a bad hash
    have bad : (evalWithAnswerFn h FM).1 = false → WFt (.join b N tl tr) → ¬ Gd h c (.join b N tl tr) k 0 := fun g w g' => by
      rcases p2 with ⟨a, _⟩ | ⟨-, -, -, -, a⟩
      · rw [g] at a; cases a
      · have := a w.2.2.1 w.2.2.2.1 w.2.2.2.2 g'.1.1 g'.1.2 g'.2.1 g'.2.2.1
        have := g'.2.2.2
        omega
    rcases fs with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5, x1, x2, x3, x4⟩
    · -- both find pairs
      obtain ⟨S, H', g1, g2, g3, g4, g5, g6, g7, g8⟩ := fb a1
      have wq := wait_eq h c g4
      have tw : ((hf h c b tl tr k 0 m S).l.twins || (hf h c b tl tr k 0 m S).r.twins) = false := by
        rw [show (hf h c b tl tr k 0 m S).l.twins = false from inv_lone h c g4.l, show (hf h c b tl tr k 0 m S).r.twins = false from inv_lone h c g4.r]; rfl
      have hlen : (hf h c b tl tr k 0 m S).q.length = (dt h c b tl tr k 0 S).length - m := List.length_drop
      have hsS : s < S := by
        by_contra hh
        have := (prefix_dI b (XL h c tl k 0) (XR h c tr k 0) (not_lt.1 hh)).length_le
        change (dt h c b tl tr k 0 S).length ≤ (dt h c b tl tr k 0 s).length at this
        omega
      obtain ⟨o1, o2, o3⟩ := off_facts h c A k (hf h c b tl tr k 0 m S).l (hf h c b tl tr k 0 m S).r (hf h c b tl tr k 0 m S).q n j hn
      have eM : evalWithAnswerFn h (FM >>= fun x => if x.2.q = [] then restU j x.2 else tryM c A restU b tl tr k n j x.2) =
          evalWithAnswerFn h (tryM c A restU b tl tr k n j H') := by rw [evalWithAnswerFn_bind, g1]; dsimp only; rw [if_neg g2]
      have aM : asked h (FM >>= fun x => if x.2.q = [] then restU j x.2 else tryM c A restU b tl tr k n j x.2) =
          asked h FM ++ asked h (tryM c A restU b tl tr k n j H') := by rw [asked_bind, g1]; dsimp only; rw [if_neg g2]
      have eP : evalWithAnswerFn h (FP >>= bodyP c A b tl tr k f n j) = evalWithAnswerFn h (bodyP c A b tl tr k f n j (true, hf h c b tl tr k 0 m S)) := by rw [evalWithAnswerFn_bind, g3]
      have aP : asked h (FP >>= bodyP c A b tl tr k f n j) = asked h FP ++ asked h (bodyP c A b tl tr k f n j (true, hf h c b tl tr k 0 m S)) := by rw [asked_bind, g3]
      rw [tryM_offP H' _ _ _ n j hn wq] at eM aM
      rw [bodyP, if_pos rfl] at eP aP
      replace eM := eM.trans (evalWithAnswerFn_bind ..)
      replace eP := eP.trans (evalWithAnswerFn_bind ..)
      rw [asked_bind (p := offP ..)] at aM aP
      dsimp only at eM aM eP aP
      rcases ho : evalWithAnswerFn h (offP c A k (hf h c b tl tr k 0 m S).l (hf h c b tl tr k 0 m S).r (hf h c b tl tr k 0 m S).q n j) with (_ | ⟨p, a⟩) | ⟨n', j'⟩ <;> rw [ho] at eM aM eP aP
      · dsimp only at eM aM eP aP
        rw [asked_pure] at aM aP
        refine ⟨by rw [eM, eP]; rfl, by rw [aM, aP, a2], fun _ => by rw [aM, aP, a2], fun _ _ => by rw [aM, aP, a2]⟩
      · dsimp only at eM aM eP aP
        rw [asked_pure] at aM aP
        rw [tw] at eP
        refine ⟨?_, by rw [aM, aP, a2], fun _ => by rw [aM, aP, a2], fun _ _ => by rw [aM, aP, a2]⟩
        · rw [eM, eP, o2 p a ho]
          change some (_, h (c.ask k 0 0 ((hf h c b tl tr k 0 m S).l.at' p.1) ((hf h c b tl tr k 0 m S).r.at' p.2))) =
            some (_, h (c.ask k 0 0 ((hf h c b tl tr k 0 m S).l.pick p.1).val ((hf h c b tl tr k 0 m S).r.pick p.2).val))
          rw [pick_val, pick_val]
      · obtain ⟨u1, u2, -⟩ := o3 n' j' ho
        have u3 : (dt h c b tl tr k 0 S).length + n' = N := by
          have u2 : n' + ((dt h c b tl tr k 0 S).length - m) = n := by rw [← hlen]; exact u2
          omega
        dsimp only at eM aM eP aP
        rw [hf_nil h c (m' := (dt h c b tl tr k 0 S).length) rfl] at eP aP
        have ih := try_same f n' j' (dt h c b tl tr k 0 S).length S { H' with q := [] } rfl
          ⟨g4.l, g4.r, g4.xs, g4.ys, by rw [List.drop_eq_nil_of_le (by rw [len_dI])]; rfl, g4.gx, g4.gy, by simp, g4.lx, g4.ly, by rw [len_dI]⟩
          (fun s' hs' => (g5 s' hs').trans (by omega)) u3 u1 (by omega)
        refine ⟨by rw [eM, eP]; exact ih.val, ?_, fun w => ?_, fun w g => ?_⟩
        · rw [aM, aP, a2]
          obtain ⟨tail, ht⟩ := ih.pref
          exact ⟨tail, by simp only [List.append_assoc, ht]⟩
        · rw [aM, aP, a2, List.length_append, List.length_append, List.length_append, List.length_append, ih.len w]
        · rw [aM, aP, a2, ih.good w g]
    · -- The ideal search stops at a twin. The remaining program calls cannot yield a winner.
      have y2 : (evalWithAnswerFn h FM).2.q = [] := by
        rcases p2 with ⟨a, _⟩ | ⟨-, a, -⟩
        · rw [a1] at a; cases a
        · exact a
      refine ⟨?_, ?_, fun w => absurd w a5, fun w g => absurd g (bad a1 w)⟩
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, if_pos y2, restU, body_twin h c A (tryP_twin h c A f) n j _ a3]; rfl
      · rw [asked_bind, if_pos y2, restU, asked_pure, List.append_nil, asked_bind]
        exact a4.trans (List.prefix_append _ _)
    · -- Both exhaust the same list. There is no batch recovery on these trees.
      rcases p2 with ⟨a, _⟩ | ⟨-, y2, -⟩
      · rw [a1] at a; cases a
      have eq : asked h (FP >>= bodyP c A b tl tr k f n j) =
          asked h (FM >>= fun x => if x.2.q = [] then restU j x.2 else tryM c A restU b tl tr k n j x.2) := by
        rw [asked_bind, bodyP, if_neg (by rw [a4]; decide), asked_bind, if_pos y2, a5]; rfl
      refine ⟨?_, eq ▸ List.prefix_refl _, fun _ => congrArg List.length eq, fun _ _ => eq⟩
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, if_pos y2, bodyP, if_neg (by rw [a4]; decide)]
      rfl

/-! ### The statements -/

theorem init_hf (b : Nat) (tl tr : Tr) (k : Nat) : (⟨PSt.init tl, PSt.init tr, 0, []⟩ : HalfP) = hf h c b tl tr k 0 0 0 := by
  have : dt h c b tl tr k 0 0 = [] := rfl
  rw [hf, this, ← stP_init h c tl (k - 1) (2 * 0), ← stP_init h c tr (k - 1) (2 * 0 + 1)]; rfl

theorem full_same (b n : Nat) (tl tr : Tr) (k : Nat) (hn : 1 ≤ n) : Same h c b n tl tr k (fullUP c A (.join b n tl tr) k) (fullU c A (.join b n tl tr) k) := by
  have key := try_same h c A (b := b) (N := n) (k := k) (tl.cap + tr.cap + 1) n SKIP_K 0 0 ⟨St.init tl, St.init tr, [], [], []⟩ rfl
    ⟨inv_init h c tl _ _, inv_init h c tr _ _, rfl, rfl, rfl, by simp, by simp, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_add n) hn le_rfl
  rw [← init_hf] at key
  exact key

/-- **Same result**, for every hash: the pair of `fullU` and the answer of its message call. -/
theorem fullUP_eq : ∀ t k, 0 < t.cap → evalWithAnswerFn h (fullUP c A t k) = (evalWithAnswerFn h (fullU c A t k)).map fun p => (p, h (c.ask k 0 0 p.1.val p.2.val))
  | .tip _, _, _ => rfl
  | .join b n tl tr, k, hn => (full_same h c A b n tl tr k hn).val

/-- All ideal calls occur first, in order, even when a guard address repeats. -/
theorem fullUP_prefix : ∀ t k, 0 < t.cap → asked h (fullU c A t k) <+: asked h (fullUP c A t k)
  | .tip _, _, _ => List.prefix_refl _
  | .join b n tl tr, k, hn => (full_same h c A b n tl tr k hn).pref

/-- **The program asks every input of `fullU`.** The converse is false after a twin. -/
theorem fullUP_mem (t : Tr) (k : Nat) (ht : 0 < t.cap) : ∀ q ∈ asked h (fullU c A t k), q ∈ asked h (fullUP c A t k) :=
  fun _ hq => (fullUP_prefix h c A t k ht).subset hq

/-- **Without twins, the same number of calls.** -/
theorem fullUP_len : ∀ t k, 0 < t.cap → NoTwin h c t k → (asked h (fullUP c A t k)).length = (asked h (fullU c A t k)).length
  | .tip _, _, _, _ => rfl
  | .join b n tl tr, k, hn, w => (full_same h c A b n tl tr k hn).len w

/-- Even repeated guard reads agree in order when no list has twins. -/
theorem fullUP_clean {t : Tr} {k : Nat} (ht : 0 < t.cap) (w : NoTwin h c t k) :
    asked h (fullUP c A t k) = asked h (fullU c A t k) :=
  ((fullUP_prefix h c A t k ht).eq_of_length (fullUP_len h c A t k ht w).symm).symm

/-- **On a good hash, the same calls in the same order.** -/
theorem fullUP_good : ∀ t k, WFt t → Gd h c t k 0 → asked h (fullUP c A t k) = asked h (fullU c A t k)
  | .tip _, _, _, _ => rfl
  | .join b n tl tr, k, w, g => (full_same h c A b n tl tr k w.1).good w g


/-- The extra read on a fresh win preserves the accepted answer. A repeated
guard address does not require an injectivity or freshness assumption. -/
theorem againU_refines (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    evalWithAnswerFn h (Bud.againU fullUP c A t k) = evalWithAnswerFn h (Bud.askU fullU c A t k) ∧
    (asked h (Bud.askU fullU c A t k)).length ≤ (asked h (Bud.againU fullUP c A t k)).length ∧
    (∀ q ∈ asked h (Bud.askU fullU c A t k), q ∈ asked h (Bud.againU fullUP c A t k)) := by
  have hp := fullUP_prefix h c A t k ht
  have hl := hp.length_le
  unfold Bud.againU Bud.askU
  simp only [evalWithAnswerFn_bind, asked_bind, fullUP_eq h c A t k ht]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none =>
    simp only [Option.map_none, asked_pure, List.append_nil]
    exact ⟨trivial, hl, fun _ hq => hp.subset hq⟩
  | some p =>
    simp only [Option.map_some, asked_bind, asked_pure, evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.append_nil, List.length_append]
    exact ⟨trivial, Nat.add_le_add_right hl _, fun q hq =>
      List.mem_append.mpr ((List.mem_append.mp hq).imp_left fun a => hp.subset a)⟩

/-! ### Hard cap including all guard calls, even after a twin -/

open ShrincsGolfCandidate.S2769.Bud (charge charge_append entry_cost Weigh)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)

variable (w : Nat → Nat) (hc : Bud.One c) (hw : Weigh h c w)

include hc hw in
theorem preP_bound : ∀ {t k i s}, PreP h c t k i s →
    charge ((ltP h c t k i s).log h c k i) ≤ t.lazyAt w k
  | .tip r, k, i, .tip es, e => by
    rw [ltP, PSt.es, Lt.log, entry_cost h c w hc hw k i (fun x => x)
      (fun _ => (c.lv k i).1) (fun _ => (c.lv k i).2), List.length_range, Tr.lazyAt]
    exact Nat.mul_le_mul_right _ e.1
    · simp
  | .join b n tl tr, k, i, .join es l r s q, e => by
    obtain ⟨hm, _, _, _, _, el, er⟩ := e
    rw [ltP, Lt.log, charge_append, charge_append, entry_cost h c w hc hw k i
      (fun _ => 0) Prod.fst Prod.snd, List.length_take, Tr.lazyAt]
    have := Nat.mul_le_mul_right (w k) ((min_le_left es.length (D h c b tl tr k i).length).trans hm)
    have := preP_bound el
    have := preP_bound er
    omega
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim

include hc in
theorem off_charge (k : Nat) (l r : PSt) : ∀ ps n j,
    charge (asked h (offP c A k l r ps n j)) = (asked h (offP c A k l r ps n j)).length
  | [], _, _ => rfl
  | p :: ps, n, j => by
    rw [offP, asked_bind, asked_hQuery, charge_append, List.length_append]
    have e : ∀ q : Query, q.blocks = 1 → charge [q] = [q].length := by
      intro q hq
      simp [charge, hq]
    rw [e _ (hc ..)]
    split_ifs
    · rfl
    · rfl
    · rw [off_charge]

include hc hw in
theorem tryP_calls {b : Nat} {tl tr : Tr} {k : Nat} : ∀ (f n j m s : Nat),
    Ok h c tl (k - 1) (2 * 0) ((s + 1) / 2) → Ok h c tr (k - 1) (2 * 0 + 1) (s / 2) →
    (∀ s' < s, (dt h c b tl tr k 0 s').length ≤ m) → (dt h c b tl tr k 0 s).length = m → 1 ≤ n →
    charge (asked h (tryP c A b tl tr k f n j (hf h c b tl tr k 0 m s))) +
      (charge ((Lz h c tl (k - 1) (2 * 0) ((s + 1) / 2)).log h c (k - 1) (2 * 0)) +
       charge ((Lz h c tr (k - 1) (2 * 0 + 1) (s / 2)).log h c (k - 1) (2 * 0 + 1))) ≤
      n + (tl.lazyAt w (k - 1) + tr.lazyAt w (k - 1))
  | 0, n, j, m, s, ol, or, _, _, _ => by
    have l := preP_bound h c w hc hw (Ok.pre h c ol)
    have r := preP_bound h c w hc hw (Ok.pre h c or)
    rw [Ok.lt h c ol] at l
    rw [Ok.lt h c or] at r
    rw [tryP, asked_pure, show charge [] = 0 from rfl]
    omega
  | f + 1, n, j, m, s, ol, or, hs, hd, hn => by
    obtain ⟨q1, q2⟩ := fillP_spec h c (b := b) (nextP_spec h c tl (k - 1) (2 * 0)) (nextP_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) s ol or hs hd.ge (Nat.le_add_right _ _)
    rw [tryP_body, asked_bind, charge_append]
    generalize fillP b (nextP c tl (k - 1) (2 * 0)) (nextP c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) (hf h c b tl tr k 0 m s) = FP at *
    have q3 : charge _ = charge _ := (q1.map Query.blocks).sum_eq
    simp only [charge_append] at q3
    rcases q2 with ⟨S, z1, z2, z3, z4, z5⟩ | ⟨z1, -, k1, k2, -⟩
    · have l := preP_bound h c w hc hw (Ok.pre h c z2)
      have r := preP_bound h c w hc hw (Ok.pre h c z3)
      rw [Ok.lt h c z2] at l
      rw [Ok.lt h c z3] at r
      rw [z1] at q3 ⊢
      have e1 : (ltP h c tl (k - 1) (2 * 0) (hf h c b tl tr k 0 m S).l) = _ := Ok.lt h c z2
      have e2 : (ltP h c tr (k - 1) (2 * 0 + 1) (hf h c b tl tr k 0 m S).r) = _ := Ok.lt h c z3
      dsimp only at q3
      rw [e1, e2] at q3
      obtain ⟨o1, -, o3⟩ := off_facts h c A k (hf h c b tl tr k 0 m S).l (hf h c b tl tr k 0 m S).r (hf h c b tl tr k 0 m S).q n j hn
      rw [bodyP, if_pos rfl, asked_bind, charge_append, off_charge h c A hc]
      dsimp only
      rcases ho : evalWithAnswerFn h (offP c A k (hf h c b tl tr k 0 m S).l (hf h c b tl tr k 0 m S).r (hf h c b tl tr k 0 m S).q n j) with (_ | ⟨p, a⟩) | ⟨n', j'⟩
      · dsimp only; rw [asked_pure, show charge [] = 0 from rfl]; omega
      · dsimp only; rw [asked_pure, show charge [] = 0 from rfl]; omega
      · obtain ⟨u1, -, u3⟩ := o3 n' j' ho
        dsimp only
        rw [hf_nil h c (m' := (dt h c b tl tr k 0 S).length) rfl]
        have ih := tryP_calls f n' j' (dt h c b tl tr k 0 S).length S z2 z3 (fun s' hs' => by
          have a : s' < ta h c b tl tr k 0 (m + 1) := by rw [z5]; exact hs'
          have := ((lt_tauH _ _ _ _ _).1 a).2
          rw [len_dI] at this
          exact (Nat.lt_succ_iff.1 this).trans (by omega)) rfl u1
        omega
    · rw [bodyP, if_neg (by rw [z1]; decide), restUP, asked_pure, show charge [] = 0 from rfl]
      have := preP_bound h c w hc hw k1
      have := preP_bound h c w hc hw k2
      omega

include hc hw in
/-- Each offer costs one block. Each lazy entry pays for its full finishing chain. -/
theorem fullUP_calls (b n : Nat) (tl tr : Tr) (k : Nat) (hn : 1 ≤ n) :
    compBlocks h (fullUP c A (.join b n tl tr) k) ≤ n + (Tr.join b n tl tr).lazyHard w k := by
  have key := tryP_calls h c A w hc hw (b := b) (k := k) (tl.cap + tr.cap + 1) n SKIP_K 0 0
    (ok_zero h c tl _ _) (ok_zero h c tr _ _) (fun _ h => absurd h (Nat.not_lt_zero _)) rfl hn
  rw [← init_hf] at key
  rw [compBlocks_asked]
  exact (Nat.le_add_right _ _).trans key

end
end ShrincsGolfCandidate.S2769.SearchP
