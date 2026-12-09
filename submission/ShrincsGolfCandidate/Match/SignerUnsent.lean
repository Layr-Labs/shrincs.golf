import ShrincsGolfCandidate.Match.SignerLog

/-!
# The search without a sent counter returns a good tree (`SignerUnsent.lean`)

`fullU_good`: the returned pair is matched and honest at every node, and the root call (the message hash) accepts it. For every hash.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match (mem_disc)

variable (h : Hash) (c : Ctx) (A : Judge)

theorem lastM_some (k : Nat) : ∀ (ps : List (VT × VT)) (j : Nat) (p : VT × VT), evalWithAnswerFn h (lastM c A k j ps) = some p → p ∈ ps ∧ A (h (c.ask k 0 0 p.1.val p.2.val)) = true
  | [], _, p, e => by cases e
  | p' :: ps, j, p, e => by
    rw [lastM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    split_ifs at e with ha hs
    · obtain rfl := Option.some.inj e
      exact ⟨List.mem_cons_self, ha⟩
    · cases e
    · exact ⟨List.mem_cons_of_mem _ (lastM_some k ps _ p e).1, (lastM_some k ps _ p e).2⟩

theorem tryM_good {b N : Nat} {tl tr : Tr} {k : Nat} : ∀ (n j m s : Nat) (H : Half), Flt h c b tl tr k 0 m s H →
    (∀ s' < s, (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length ≤ m) → ∀ p,
    evalWithAnswerFn h (tryM c A (restU c A b N tl tr k) b tl tr k n j H) = some p → PairGood h c (.join b N tl tr) k p ∧ A (h (c.ask k 0 0 p.1.val p.2.val)) = true
  | 0, _, _, _, _, _, _, _, e => by cases e
  | n + 1, j, m, s, H, f, hs, p, e => by
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    rw [tryM, evalWithAnswerFn_bind] at e
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p2 e
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨-, o2, s', f1, f2⟩ | ⟨-, o2, f1, f2, -⟩
    · dsimp only at o2 f1 e
      obtain ⟨p', q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      have hm : m < (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length := by
        by_contra hm
        rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
      have hd : (p'.1.val, p'.2.val) ∈ ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s' :=
        List.mem_of_mem_drop (i := m) (hq ▸ List.mem_cons_self ..)
      rw [List.drop_eq_getElem_cons hm, List.map_cons] at hq
      dsimp only at e
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
      split_ifs at e with ha ht
      · obtain rfl := Option.some.inj e
        have pm := f1.gq p' (List.mem_cons_self ..)
        exact ⟨⟨(mem_disc _ _ _ _ _ hd).1, (Inv.alone h c f1.l (f1.gx _ pm.1)).good, (Inv.alone h c f1.r (f1.gy _ pm.2)).good⟩, ha⟩
      · cases e
      · exact tryM_good n _ (m + 1) s' ⟨l', r', xs', ys', q'⟩ ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm⟩
          (fun s'' h'' => (f2 s'' h'').trans (Nat.le_succ m)) p e
    · dsimp only at o2 f1 f2 e
      subst o2
      dsimp only at e
      obtain ⟨-, -, a3, -⟩ := batch_spec h c tl (k - 1) 0 l' f1
      obtain ⟨-, -, b3, -⟩ := batch_spec h c tr (k - 1) 1 r' f2
      unfold restU at e
      split_ifs at e
      swap
      · cases e
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
      obtain ⟨hp, ha⟩ := lastM_some h c A k _ _ p e
      obtain ⟨m1, m2, m3⟩ := mem_pairs (List.mem_filter.1 (List.mem_of_mem_take hp)).1
      exact ⟨⟨m3, (a3 _ m1).good, (b3 _ m2).good⟩, ha⟩

/-- **The returned tree matches, verifies, and the message hash accepts it.** -/
theorem fullU_good (t : Tr) (k : Nat) (p : VT × VT) (e : evalWithAnswerFn h (fullU c A t k) = some p) : PairGood h c t k p ∧ A (h (c.ask k 0 0 p.1.val p.2.val)) = true := by
  cases t with
  | tip r => cases e
  | join b n tl tr =>
    have i0 := inv_init h c (.join b n tl tr) k 0
    have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_, _, _, _, i0⟩ := i0
    rw [e0] at i0
    exact tryM_good h c A n _ 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) p e

/-- The nodes below the root do not use the root call. -/
theorem good_congr {c c' : Ctx} (hl : c.lv = c'.lv) {K : Nat} (ha : ∀ k < K, c.ask k = c'.ask k) : ∀ (t : Tr) (k i : Nat) (v : VT), k < K → v.Good h c t k i → v.Good h c' t k i
  | .tip _, k, i, .low _ _, hk, g => ⟨g.1, by rw [← ha k hk, ← hl]; exact g.2⟩
  | .join _ _ tl tr, k, i, .up _ x y, hk, g => ⟨g.1, by rw [← ha k hk]; exact g.2.1, good_congr hl ha tl _ _ x (by omega) g.2.2.1, good_congr hl ha tr _ _ y (by omega) g.2.2.2⟩
  | .tip _, _, _, .up .., _, g => g.elim
  | .join .., _, _, .low .., _, g => g.elim
theorem pair_congr {c c' : Ctx} (hl : c.lv = c'.lv) {k : Nat} (hk : 0 < k) (ha : ∀ j < k, c.ask j = c'.ask j) {t : Tr} {p : VT × VT} (g : PairGood h c t k p) : PairGood h c' t k p := by
  cases t with
  | tip r => exact g.elim
  | join b n tl tr => exact ⟨g.1, good_congr h hl ha tl _ _ _ (by omega) g.2.1, good_congr h hl ha tr _ _ _ (by omega) g.2.2⟩

end ShrincsGolfCandidate.S2769.Signer
