import ShrincsGolfCandidate.Match.SearchP1

/-! # The lazy phase of the program, for every hash (`SearchP2.lean`)

It reads entry after entry as long as `Ok` allows it, twins or not (`nextP_spec`, `fillP_spec`). -/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH lt_tauH)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem at_eq (st : PSt) (j : Nat) : st.at' j = (st.es.map PEnt.v).getD j 0 := by
  rw [PSt.at', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases st.es[j]? <;> rfl
theorem at_stP (t : Tr) (k i : Nat) {m j : Nat} (hj : j < m) : (stP h c t k i m).at' j = (E h c t k i).getD j 0 := by
  rw [at_eq, stP_v, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem eval_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : evalWithAnswerFn h (askP c k i l r p) = ⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2⟩ := by
  rw [askP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]; rfl
theorem asked_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : asked h (askP c k i l r p) = [c.ask k i 0 (l.at' p.1) (r.at' p.2)] := by
  rw [askP, asked_bind, asked_hQuery]; rfl
theorem eval_tipP (k i n : Nat) : evalWithAnswerFn h (tipP c k i n) = ⟨tv h c k i n, 0, 0⟩ := by
  rw [tipP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]; rfl
theorem asked_tipP (k i n : Nat) : asked h (tipP c k i n) = [c.ask k i n (c.lv k i).1 (c.lv k i).2] := by
  rw [tipP, asked_bind, asked_hQuery]; rfl

/-- `nx` makes entry `m`, or the lazy phase cannot read so far. -/
def NxP (t : Tr) (k i : Nat) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ m, Ok h c t k i m →
  (asked h (nx (stP h c t k i m)) ++ (Lz h c t k i m).qs c k i).Perm ((ltP h c t k i (evalWithAnswerFn h (nx (stP h c t k i m))).2).qs c k i) ∧
  ((Ok h c t k i (m + 1) ∧ evalWithAnswerFn h (nx (stP h c t k i m)) = (true, stP h c t k i (m + 1))) ∨
    (¬ Ok h c t k i (m + 1) ∧ (evalWithAnswerFn h (nx (stP h c t k i m))).1 = false ∧ PreP h c t k i (evalWithAnswerFn h (nx (stP h c t k i m))).2))

/-- Memory below a node after `s` half-steps, when `m` pairs are hashed. -/
def hf (b : Nat) (tl tr : Tr) (k i m s : Nat) : HalfP :=
  ⟨stP h c tl (k - 1) (2 * i) ((s + 1) / 2), stP h c tr (k - 1) (2 * i + 1) (s / 2), s, (dt h c b tl tr k i s).drop m⟩

theorem ta_eq {b : Nat} {tl tr : Tr} {k i m s : Nat} (h0 : s ≤ (XL h c tl k i).length + (XR h c tr k i).length) (h1 : ∀ s' < s, (dt h c b tl tr k i s').length ≤ m)
    (h2 : m + 1 ≤ (dt h c b tl tr k i s).length) : ta h c b tl tr k i (m + 1) = s :=
  tauH_eq _ _ _ h0 (fun s' hs' => by rw [len_dI]; exact Nat.lt_succ_of_le (h1 s' hs')) (by rw [len_dI]; exact h2)
theorem ta_gt {b : Nat} {tl tr : Tr} {k i m s : Nat} (h0 : s < (XL h c tl k i).length + (XR h c tr k i).length) (h1 : (dt h c b tl tr k i s).length ≤ m) :
    s + 1 ≤ ta h c b tl tr k i (m + 1) :=
  (lt_tauH _ _ _ _ _).2 ⟨h0, by rw [len_dI]; exact Nat.lt_succ_of_le h1⟩

theorem fillP_spec {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxP h c tl (k - 1) (2 * i) nl)
    (hr : NxP h c tr (k - 1) (2 * i + 1) nr) (m : Nat) : ∀ fuel s, Ok h c tl (k - 1) (2 * i) ((s + 1) / 2) → Ok h c tr (k - 1) (2 * i + 1) (s / 2) →
      (∀ s' < s, (dt h c b tl tr k i s').length ≤ m) → m ≤ (dt h c b tl tr k i s).length → tl.cap + tr.cap ≤ fuel + s →
      (asked h (fillP b nl nr fuel (hf h c b tl tr k i m s)) ++ ((Lz h c tl (k - 1) (2 * i) ((s + 1) / 2)).qs c (k - 1) (2 * i) ++
          (Lz h c tr (k - 1) (2 * i + 1) (s / 2)).qs c (k - 1) (2 * i + 1))).Perm
        ((ltP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.l).qs c (k - 1) (2 * i) ++
          (ltP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.r).qs c (k - 1) (2 * i + 1)) ∧
      ((∃ S, evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s)) = (true, hf h c b tl tr k i m S) ∧ Ok h c tl (k - 1) (2 * i) ((S + 1) / 2) ∧
          Ok h c tr (k - 1) (2 * i + 1) (S / 2) ∧ m + 1 ≤ (dt h c b tl tr k i S).length ∧ ta h c b tl tr k i (m + 1) = S) ∨
        ((evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).1 = false ∧ (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.q = [] ∧
          PreP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.l ∧
          PreP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.r ∧
          (dt h c b tl tr k i (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.s).length = m ∧
          (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.s ≤ (XL h c tl k i).length + (XR h c tr k i).length ∧
          ¬ (m + 1 ≤ (dA h c b tl tr k i).length ∧ Ok h c tl (k - 1) (2 * i) ((ta h c b tl tr k i (m + 1) + 1) / 2) ∧
            Ok h c tr (k - 1) (2 * i + 1) (ta h c b tl tr k i (m + 1) / 2))))
  | fuel, s, ol, or, hs, hm, hfu => by
    have l1 : (s + 1) / 2 ≤ (XL h c tl k i).length := ol.le
    have l2 : s / 2 ≤ (XR h c tr k i).length := or.le
    have hle : s ≤ (XL h c tl k i).length + (XR h c tr k i).length := by omega
    by_cases hq : m + 1 ≤ (dt h c b tl tr k i s).length
    · have hne : (!(hf h c b tl tr k i m s).q.isEmpty) = true := by
        have : (hf h c b tl tr k i m s).q ≠ [] := fun a => by have := List.drop_eq_nil_iff.1 a; omega
        simpa [List.isEmpty_iff] using this
      have : fillP b nl nr fuel (hf h c b tl tr k i m s) = pure (true, hf h c b tl tr k i m s) := by cases fuel <;> simp [fillP, hne]
      rw [this]
      refine ⟨?_, .inl ⟨s, rfl, ol, or, hq, ta_eq h c hle hs hq⟩⟩
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, hf, Ok.lt h c ol, Ok.lt h c or]
      exact List.Perm.refl _
    have hd : (dt h c b tl tr k i s).length = m := by omega
    have q0 : (hf h c b tl tr k i m s).q = [] := List.drop_eq_nil_of_le (by omega)
    match fuel with
    | 0 =>
      have : fillP b nl nr 0 (hf h c b tl tr k i m s) = pure (false, hf h c b tl tr k i m s) := by simp [fillP, q0]
      rw [this]
      refine ⟨?_, .inr ⟨rfl, q0, ol.pre, or.pre, hd, hle, fun a => ?_⟩⟩
      · simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, hf, Ok.lt h c ol, Ok.lt h c or]
        exact List.Perm.refl _
      · have h1 : (XL h c tl k i).length ≤ tl.cap := E_len h c tl (k - 1) (2 * i)
        have h2 : (XR h c tr k i).length ≤ tr.cap := E_len h c tr (k - 1) (2 * i + 1)
        have e : s = (XL h c tl k i).length + (XR h c tr k i).length := by omega
        have := a.1
        rw [dA, ← e, hd] at this; omega
    | fuel + 1 =>
      rw [fillP, if_neg (by simp [q0])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (show (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        obtain ⟨p1, p2⟩ := hl _ ol
        change (asked h (nl (hf h c b tl tr k i m s).l) ++ _).Perm _ at p1
        change (_ ∧ evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l) = _) ∨ (_ ∧ (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).1 = _ ∧
          PreP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).2) at p2
        change (asked h (nl (hf h c b tl tr k i m s).l) ++ _).Perm (Lt.qs c (ltP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).2) _ _) at p1
        simp only [asked_bind, evalWithAnswerFn_bind]
        have e2 : (s + 1) / 2 = s / 2 := by omega
        have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
        rcases p2 with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
        · rw [g2] at p1 ⊢
          rw [Ok.lt h c g1] at p1
          have g1' : Ok h c tl (k - 1) (2 * i) ((s + 1 + 1) / 2) := by rw [e3, ← e2]; exact g1
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2))
            (.inl (by omega)) (.inl (by omega))
          have st : (⟨stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1), (hf h c b tl tr k i m s).r, (hf h c b tl tr k i m s).s + 1,
              newP b (stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)).es (hf h c b tl tr k i m s).r.es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
            simp only [hf, HalfP.mk.injEq]
            refine ⟨by rw [e3, e2], by rw [e2], trivial, ?_⟩
            rw [dt, dn, ← hd, List.drop_left]
          dsimp only
          rw [if_pos rfl, st]
          have key := fillP_spec hl hr m fuel (s + 1) g1' (by rw [e2]; exact or) (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd])
            (by rw [← hd]; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          rw [List.append_assoc]
          refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
          rw [← List.append_assoc]
          have e4 : (s + 1 + 1) / 2 = (s + 1) / 2 + 1 := by omega
          rw [e4, show (s + 1) / 2 = s / 2 from e2] 
          rw [e2] at p1
          exact p1.append_right _
        · rw [g2]
          refine ⟨?_, .inr ⟨rfl, q0, g3, or.pre, hd, hle, fun a => g1 (a.2.1.mono _ _ ?_)⟩⟩
          · simp only [Bool.false_eq_true, if_false, asked_pure, List.append_nil, evalWithAnswerFn_pure]
            rw [← List.append_assoc]
            have : ltP h c tr (k - 1) (2 * i + 1) (hf h c b tl tr k i m s).r = _ := Ok.lt h c or
            rw [this]; exact p1.append_right _
          · rcases hle.lt_or_eq with hl' | hl'
            · have := ta_gt h c hl' hd.le; omega
            · have := a.1
              rw [dA, ← hl', hd] at this; omega
      · rw [if_neg (show ¬ (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        obtain ⟨p1, p2⟩ := hr _ or
        change (_ ∧ evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r) = _) ∨ (_ ∧ (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).1 = _ ∧
          PreP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).2) at p2
        change (asked h (nr (hf h c b tl tr k i m s).r) ++ _).Perm (Lt.qs c (ltP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).2) _ _) at p1
        simp only [asked_bind, evalWithAnswerFn_bind]
        have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
        have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
        have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
        rcases p2 with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
        · rw [g2] at p1 ⊢
          rw [Ok.lt h c g1] at p1
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2 + 1))
            (.inl (by omega)) (.inl (by omega))
          have st : (⟨(hf h c b tl tr k i m s).l, stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1), (hf h c b tl tr k i m s).s + 1,
              newP b (hf h c b tl tr k i m s).l.es (stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1)).es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
            simp only [hf, HalfP.mk.injEq]
            refine ⟨by rw [e2], by rw [e3], trivial, ?_⟩
            rw [dt, dn, ← hd, List.drop_left]
          dsimp only
          rw [if_pos rfl, st]
          have key := fillP_spec hl hr m fuel (s + 1) (by rw [e2]; exact ol) (by rw [e3]; exact g1)
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd])
            (by rw [← hd]; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          rw [List.append_assoc]
          refine (mv _ _ _).trans (List.Perm.append_left _ ?_)
          have e5 : Lz h c tr (k - 1) (2 * i + 1) ((s + 1) / 2) = Lz h c tr (k - 1) (2 * i + 1) (s / 2 + 1) := by rw [e3]
          rw [e2, e5]
          exact (mv _ _ _).trans (p1.append_left _)
        · rw [g2]
          refine ⟨?_, .inr ⟨rfl, q0, ol.pre, g3, hd, hle, fun a => g1 (a.2.2.mono _ _ ?_)⟩⟩
          · simp only [Bool.false_eq_true, if_false, asked_pure, List.append_nil, evalWithAnswerFn_pure]
            have : ltP h c tl (k - 1) (2 * i) (hf h c b tl tr k i m s).l = _ := Ok.lt h c ol
            rw [this]; exact (mv _ _ _).trans (p1.append_left _)
          · rcases hle.lt_or_eq with hl' | hl'
            · have := ta_gt h c hl' hd.le; omega
            · have := a.1
              rw [dA, ← hl', hd] at this; omega

theorem nextP_spec : ∀ t k i, NxP h c t k i (nextP c t k i)
  | .tip r, k, i, m, e => by
    have hlen := Ok.len h c e
    have e' : m ≤ r := e
    rw [stP, nextP, hlen]
    by_cases hm : m < r
    · rw [if_pos hm]
      have hE : (EI h c (.tip r) k i)[m]? = some ⟨tv h c k i m, 0, 0⟩ := by simp [EI, hm]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, eval_tipP, asked_tipP]
      rw [← take_next hE]
      have o1 : Ok h c (.tip r) k i (m + 1) := hm
      refine ⟨?_, .inl ⟨o1, rfl⟩⟩
      change List.Perm _ ((ltP h c (.tip r) k i (stP h c (.tip r) k i (m + 1))).qs c k i)
      rw [Ok.lt h c o1]
      simp only [Lz, Lt.qs, List.range_succ, List.map_append, List.map_singleton]
      exact List.perm_append_comm
    · rw [if_neg hm]
      refine ⟨?_, .inr ⟨fun a : m + 1 ≤ r => hm a, rfl, Ok.pre h c e⟩⟩
      have := Ok.lt h c e
      rw [stP] at this
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, this]
      exact List.Perm.refl _
  | .join b n tl tr, k, i, m, e => by
    have hlen := Ok.len h c e
    have e0 := e
    obtain ⟨e1, e2, e3, e4⟩ := e
    rw [stP, nextP, hlen]
    by_cases hm : m < n
    swap
    · rw [if_neg hm]
      refine ⟨?_, .inr ⟨fun a => hm a.1, rfl, Ok.pre h c e0⟩⟩
      have := Ok.lt h c e0
      rw [stP] at this
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, this]
      exact List.Perm.refl _
    rw [if_pos hm]
    obtain ⟨p1, p2⟩ := fillP_spec h c (b := b) (nextP_spec tl (k - 1) (2 * i)) (nextP_spec tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) (ta h c b tl tr k i m) e3 e4
      (fun s' hs' => by have := ((lt_tauH _ _ _ _ _).1 hs').2; rw [len_dI] at this; exact this.le) (dt_ta h c e2) (Nat.le_add_right _ _)
    simp only [asked_bind, evalWithAnswerFn_bind]
    have hh : (⟨stP h c tl (k - 1) (2 * i) ((ta h c b tl tr k i m + 1) / 2), stP h c tr (k - 1) (2 * i + 1) (ta h c b tl tr k i m / 2), ta h c b tl tr k i m,
      (dt h c b tl tr k i (ta h c b tl tr k i m)).drop m⟩ : HalfP) = hf h c b tl tr k i m (ta h c b tl tr k i m) := rfl
    rw [hh]
    generalize evalWithAnswerFn h (fillP b _ _ _ (hf h c b tl tr k i m (ta h c b tl tr k i m))) = y at p1 p2 ⊢
    have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
    rcases p2 with ⟨S, rfl, o1, o2, o3, o4⟩ | ⟨f1, f2, f3, f4, f5, f6, f7⟩
    · have hS : S ≤ (XL h c tl k i).length + (XR h c tr k i).length := o4 ▸ ta_le h c b tl tr k i (m + 1)
      have hA : m + 1 ≤ (dA h c b tl tr k i).length := o3.trans (prefix_dI _ _ _ hS).length_le
      have ok : Ok h c (.join b n tl tr) k i (m + 1) := ⟨hm, hA, by rw [o4]; exact o1, by rw [o4]; exact o2⟩
      have hg : (dA h c b tl tr k i)[m]? = some ((dt h c b tl tr k i S)[m]'(by omega)) := by
        obtain ⟨z, hz⟩ := prefix_dI b (XL h c tl k i) (XR h c tr k i) hS
        rw [dA, dt, ← hz, List.getElem?_append_left o3, List.getElem?_eq_getElem o3]
      have qe : (hf h c b tl tr k i m S).q = (dt h c b tl tr k i S)[m]'(by omega) :: (dt h c b tl tr k i S).drop (m + 1) := List.drop_eq_getElem_cons (by omega)
      generalize hpp : (dt h c b tl tr k i S)[m]'(by omega) = p at hg qe
      have hpm : p ∈ dt h c b tl tr k i S := hpp ▸ List.getElem_mem _
      obtain ⟨-, b1, b2, b3, b4⟩ := mem_dI _ _ _ hpm
      have a1 : (hf h c b tl tr k i m S).l.at' p.1 = (XL h c tl k i).getD p.1 0 := at_stP h c _ _ _ b1
      have a2 : (hf h c b tl tr k i m S).r.at' p.2 = (XR h c tr k i).getD p.2 0 := at_stP h c _ _ _ b3
      have hE : (EI h c (.join b n tl tr) k i)[m]? = some (mkE h c tl tr k i p) := by
        rw [EI, List.getElem?_map, List.getElem?_take_of_lt hm, hg]; rfl
      dsimp only
      rw [qe]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, eval_askP, asked_askP, a1, a2]
      have he : (⟨jv h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0), p.1, p.2⟩ : PEnt) = mkE h c tl tr k i p := rfl
      have fin : PSt.join ((EI h c (.join b n tl tr) k i).take m ++ [mkE h c tl tr k i p]) (hf h c b tl tr k i m S).l (hf h c b tl tr k i m S).r
          (hf h c b tl tr k i m S).s ((dt h c b tl tr k i S).drop (m + 1)) = stP h c (.join b n tl tr) k i (m + 1) := by
        rw [← take_next hE, stP, o4]; rfl
      rw [he, fin]
      refine ⟨?_, .inl ⟨ok, rfl⟩⟩
      rw [Ok.lt h c ok]
      have l1 : ltP h c tl (k - 1) (2 * i) (hf h c b tl tr k i m S).l = _ := Ok.lt h c o1
      have l2 : ltP h c tr (k - 1) (2 * i + 1) (hf h c b tl tr k i m S).r = _ := Ok.lt h c o2
      dsimp only at p1
      rw [l1, l2] at p1
      have hD : (D h c b tl tr k i)[m]? = some (vp (XL h c tl k i) (XR h c tr k i) p) := by rw [D_eq, List.getElem?_map, hg]; rfl
      simp only [Lz, Lt.qs, o4, take_next hD, List.map_append, List.map_singleton]
      refine List.Perm.trans ?_ (List.Perm.append_left _ p1)
      simp only [List.append_assoc]
      exact (mv _ _ _).trans (((mv _ _ _).append_left _).trans (mv _ _ _))
    · obtain ⟨ok, H⟩ := y
      dsimp only at f1 f2 f3 f4 f5 f6 p1
      subst f1
      simp only [asked_pure, evalWithAnswerFn_pure, List.append_nil]
      refine ⟨?_, .inr ⟨fun a => f7 ⟨a.2.1, a.2.2.1, a.2.2.2⟩, trivial, ?_⟩⟩
      · simp only [ltP, hlen, Lz, Lt.qs]
        exact (mv _ _ _).trans (p1.append_left _)
      · refine ⟨?_, ?_, ?_, f6, ?_, f3, f4⟩ <;> rw [hlen]
        · exact e1
        · exact f5.ge
        · rw [f2, List.drop_eq_nil_of_le f5.le]

end
end ShrincsGolfCandidate.S2769.SearchP
