import ShrincsGolfCandidate.Match.SignerUnsent

/-! # Hard cap of the search without a sent counter (`UnsentPlantCalls.lean`): `fullU_calls`, for every hash -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked asked_pure asked_hQuery asked_bind)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)

variable (h : Hash) (c : Ctx) (A : Judge)

theorem pairs_x (b : Nat) (X Y : List VT) (x : VT) : (pairs b (X ++ [x]) Y).length = (pairs b X Y).length + (Y.filter fun y => agree b x.val y.val).length := by
  simp [pairs]
theorem pairs_y (b : Nat) (Y : List VT) (y : VT) : ∀ X : List VT, (pairs b X (Y ++ [y])).length = (pairs b X Y).length + (X.filter fun x => agree b x.val y.val).length
  | [] => rfl
  | x :: X => by
    have e : ∀ Z, (pairs b (x :: X) Z).length = (Z.filter fun y => agree b x.val y.val).length + (pairs b X Z).length := fun Z => by simp [pairs]
    rw [e, e, pairs_y b Y y X, List.filter_append, List.length_append, List.filter_cons]
    by_cases g : agree b x.val y.val = true <;> simp [g] <;> omega

/-- `m` pairs of the entries read so far are used, the others wait in `q`. -/
def Cnt (b m : Nat) (H : Half) : Prop := (pairs b H.xs H.ys).length = m + H.q.length

theorem fill_cnt {b m : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} : ∀ n H, Cnt b m H → Cnt b m (evalWithAnswerFn h (fillM b nl nr n H)).2
  | 0, _, e => e
  | n + 1, H, e => by
    unfold fillM
    by_cases hq : H.q = []
    swap
    · rw [if_pos (by simpa using hq)]; exact e
    rw [if_neg (by simp [hq])]
    have e0 : Cnt b m H := e
    unfold Cnt at e
    rw [hq] at e
    split_ifs
    · rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nl H.l) = o
      obtain ⟨_ | x, l'⟩ := o
      · exact e0
      · exact fill_cnt n _ (by unfold Cnt; dsimp only; rw [pairs_x, List.length_map, e]; rfl)
    · rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nr H.r) = o
      obtain ⟨_ | y, r'⟩ := o
      · exact e0
      · exact fill_cnt n _ (by unfold Cnt; dsimp only; rw [pairs_y, List.length_map, e]; rfl)

theorem lastM_calls (k : Nat) : ∀ (ps : List (VT × VT)) (j : Nat), (asked h (lastM c A k j ps)).length ≤ ps.length
  | [], _ => le_rfl
  | p :: ps, j => by
    rw [lastM, asked_bind, asked_hQuery, evalWithAnswerFn_hQuery, List.length_append, List.length_singleton, List.length_cons]
    split_ifs
    · simp
    · simp
    · have := lastM_calls k ps (A.left j (h (c.ask k 0 0 p.1.val p.2.val))); omega

/-- Calls from a state with `m` used pairs, and what the state has already cost. -/
theorem tryM_calls {b N : Nat} {tl tr : Tr} {k : Nat} : ∀ (n j m s : Nat) (H : Half), m + n = N → Flt h c b tl tr k 0 m s H →
    (∀ s' < s, (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length ≤ m) → Cnt b m H →
    (asked h (tryM c A (restU c A b N tl tr k) b tl tr k n j H)).length + ((lt H.l).sz + (lt H.r).sz) ≤ n + (tl.hardAt + tr.hardAt) := by
  have st : ∀ {m s : Nat} {H : Half}, Flt h c b tl tr k 0 m s H → (lt H.l).sz + (lt H.r).sz ≤ tl.hardAt + tr.hardAt := fun f => by
    rw [f.l.lt, f.r.lt]; exact add_le_add (fit_Lz h c f.l).sz (fit_Lz h c f.r).sz
  intro n
  induction n with
  | zero => intro j m s H _ f _ _; rw [tryM, asked_pure]; simpa using st f
  | succ n ih =>
    intro j m s H hN f hs hc
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    have p3 := fill_cnt h (nl := nextM c tl (k - 1) (2 * 0)) (nr := nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H hc
    have p4 := p1.length_eq
    simp only [List.length_append, Lt.length_qs] at p4
    rw [tryM, asked_bind, List.length_append]
    generalize (asked h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H)).length = K at p4 ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p2 p3 p4 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨-, o2, s', f1, f2⟩ | ⟨-, o2, f1, f2, -⟩
    · dsimp only at o2 f1 p3 p4 ⊢
      obtain ⟨p', q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      have hm : m < (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length := by
        by_contra hm
        rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
      rw [List.drop_eq_getElem_cons hm, List.map_cons] at hq
      have hz := st f1
      dsimp only at hz ⊢
      rw [asked_bind, asked_hQuery, evalWithAnswerFn_hQuery, List.length_append, List.length_singleton]
      split_ifs with ha ht
      · rw [asked_pure, List.length_nil]; omega
      · rw [asked_pure, List.length_nil]; omega
      · have := ih (A.left j (h (c.ask k 0 0 p'.1.val p'.2.val))) (m + 1) s' ⟨l', r', xs', ys', q'⟩ (by omega) ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm⟩
          (fun s'' h'' => (f2 s'' h'').trans (Nat.le_succ m)) (by unfold Cnt at p3 ⊢; dsimp only at p3 ⊢; rw [p3, List.length_cons]; omega)
        dsimp only at this
        omega
    · dsimp only at o2 f1 f2 p3 p4 ⊢
      subst o2
      dsimp only
      have a4 := (batch_spec h c tl (k - 1) 0 l' f1).2.2.2.length_eq
      have b4 := (batch_spec h c tr (k - 1) 1 r' f2).2.2.2.length_eq
      simp only [List.length_append, Lt.length_qs] at a4 b4
      have a5 := (fit_Lx h c tl (k - 1) 0).sz
      have b5 := (fit_Lx h c tr (k - 1) 1).sz
      unfold restU
      split_ifs
      swap
      · rw [asked_pure, List.length_nil]; omega
      rw [asked_bind, asked_bind, List.length_append, List.length_append]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (lastM_calls h c A k _ _) _) _) _) _) ?_
      have := List.length_take_le (N - (pairs b xs' ys').length) ((pairs b (evalWithAnswerFn h (batchM c tl (k - 1) 0 l')).2 (evalWithAnswerFn h (batchM c tr (k - 1) 1 r')).2).filter
        (newPair ⟨l', r', xs', ys', []⟩))
      unfold Cnt at p3
      dsimp only [List.length_nil] at p3 this ⊢
      omega

/-- **Hard cap of one search**, for every hash. -/
theorem fullU_calls (b n : Nat) (tl tr : Tr) (k : Nat) : (asked h (fullU c A (.join b n tl tr) k)).length ≤ n + (Tr.join b n tl tr).hard := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  rw [e0] at i0
  exact (Nat.le_add_right _ _).trans (tryM_calls h c A n _ 0 0 _ (Nat.zero_add n) i0 (fun _ h => absurd h (Nat.not_lt_zero _)) rfl)

end ShrincsGolfCandidate.S2769.Signer
