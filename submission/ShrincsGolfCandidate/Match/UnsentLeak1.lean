import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.SignerRand

/-!
# The search of an unsent counter, for every hash (`UnsentLeak1.lean`)
`try_log`: the search makes at most `n` message calls and at most `n + hard` calls (`fullU_len`); it fails exactly if every message answer is rejected; and on a good hash (`Gd`: long
lists, no twin) a failed search has made exactly `n` message calls, or has met `SKIP_K + 1` refused words.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery asked_pure)
open ShrincsGolfCandidate.S2769.Red (PkACD.Asks)
open ShrincsGolfCandidate.Match (prs)

variable (h : Hash) (c : Ctx) (A : Judge) (M : Query → Bool)

/-- Message calls of a program. -/
def cnt {α : Type} (p : OracleComp HashSpec α) : Nat := (asked h p).countP M

theorem cnt_bind {α β : Type} (p : OracleComp HashSpec α) (g : α → OracleComp HashSpec β) : cnt h M (p >>= g) = cnt h M p + cnt h M (g (evalWithAnswerFn h p)) := by
  unfold cnt; rw [asked_bind, List.countP_append]

/-- Refused words in the message answers of a program. -/
def cntB {α : Type} (p : OracleComp HashSpec α) : Nat := (asked h p).countP fun q => M q && A.bad (h q)
theorem cntB_bind {α β : Type} (p : OracleComp HashSpec α) (g : α → OracleComp HashSpec β) : cntB h A M (p >>= g) = cntB h A M p + cntB h A M (g (evalWithAnswerFn h p)) := by
  unfold cntB; rw [asked_bind, List.countP_append]
theorem left_lt {j m : Nat} {a : BitVec 256} (hs : ¬ A.stop j a = true) (h : A.left j a < m) : j < (if A.bad a = true then 1 else 0) + m := by
  unfold Judge.stop at hs
  unfold Judge.left at h
  by_cases hb : A.bad a = true
  · simp [hb] at hs h ⊢; omega
  · simp [hb] at h ⊢; omega

/-- A program without message calls. -/
def Quiet {α : Type} (p : OracleComp HashSpec α) : Prop := ∀ q ∈ asked h p, M q = false
theorem Quiet.cnt {α : Type} {p : OracleComp HashSpec α} (e : Quiet h M p) : cnt h M p = 0 := List.countP_eq_zero.2 fun q hq => by rw [e q hq]; decide
theorem Quiet.cntB {α : Type} {p : OracleComp HashSpec α} (e : Quiet h M p) : cntB h A M p = 0 := List.countP_eq_zero.2 fun q hq => by rw [e q hq]; simp
theorem quiet_of {α : Type} {p : OracleComp HashSpec α} (e : PkACD.Asks (fun q => M q = false) p) : Quiet h M p := by
  induction p using OracleComp.inductionOn with
  | pure a => intro q hq; cases hq
  | query_bind q k ih =>
    intro r hr
    change r ∈ q :: asked h (k (h q)) at hr
    rcases List.mem_cons.1 hr with rfl | hr
    exacts [e.1, ih _ (e.2 _) r hr]

/-- The result tells whether an answer was accepted. -/
def Tells {α : Type} (p : OracleComp HashSpec (Option α)) : Prop := evalWithAnswerFn h p = none ↔ ∀ q ∈ asked h p, M q = true → A (h q) = false

theorem tells_bind {α β : Type} {p : OracleComp HashSpec β} {g : β → OracleComp HashSpec (Option α)} (hp : Quiet h M p) (hg : Tells h A M (g (evalWithAnswerFn h p))) :
    Tells h A M (p >>= g) := by
  unfold Tells at hg ⊢
  rw [evalWithAnswerFn_bind, hg, asked_bind]
  refine ⟨fun e q hq hM => ?_, fun e q hq => e q (List.mem_append_right _ hq)⟩
  rcases List.mem_append.1 hq with hq | hq
  · rw [hp q hq] at hM; cases hM
  · exact e q hq hM

theorem tells_ask {α : Type} {q : Query} (hq : M q = true) {x : α} {p : BitVec 256 → OracleComp HashSpec (Option α)} (hp : Tells h A M (p (h q))) :
    ∀ j, Tells h A M (do let a ← hQuery q; if A a then pure (some x) else if A.stop j a then pure none else p a) := by
  intro j
  unfold Tells at hp ⊢
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, asked_bind, asked_hQuery, evalWithAnswerFn_hQuery]
  by_cases ha : A (h q) = true
  · rw [if_pos ha]
    exact ⟨fun e => (by cases e), fun e => absurd (e q (by simp) hq) (by rw [ha]; decide)⟩
  by_cases hs : A.stop j (h q) = true
  · rw [if_neg ha, if_pos hs]
    exact ⟨fun _ r hr _ => (by
      have hr : r ∈ [q] := by simpa [asked_pure] using hr
      rw [List.mem_singleton.1 hr]; simpa using ha), fun _ => rfl⟩
  · rw [if_neg ha, if_neg hs, hp]
    refine ⟨fun e r hr hM => ?_, fun e r hr => e r (List.mem_append_right _ hr)⟩
    rcases List.mem_append.1 hr with hr | hr
    · rw [List.mem_singleton.1 hr]; simpa using ha
    · exact e r hr hM

variable {k : Nat} (hM : ∀ a b, M (c.ask k 0 0 a b) = true)
include hM

theorem last_log : ∀ (ps : List (VT × VT)) (j : Nat), Tells h A M (lastM c A k j ps) ∧ (asked h (lastM c A k j ps)).length ≤ ps.length
  | [], _ => ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, le_rfl⟩
  | p :: ps, j => by
    obtain ⟨h1, h2⟩ := last_log ps (A.left j (h (c.ask k 0 0 p.1.val p.2.val)))
    unfold lastM
    refine ⟨tells_ask h A M (p := fun a => lastM c A k (A.left j a) ps) (hM _ _) h1 j, ?_⟩
    rw [asked_bind, asked_hQuery, List.length_append, evalWithAnswerFn_hQuery]
    split_ifs
    · simp [asked_pure]
    · simp [asked_pure]
    · simp only [List.length_cons, List.length_nil]; omega
omit hM

/-! ### Pairs of two lists -/

theorem pairs_left (b : Nat) (xs : List VT) (x : VT) (ys : List VT) : (pairs b (xs ++ [x]) ys).length = (pairs b xs ys).length + (ys.filter fun y => agree b x.val y.val).length := by
  simp [pairs]
theorem pairs_right (b : Nat) (xs ys : List VT) (y : VT) : (pairs b xs (ys ++ [y])).length = (pairs b xs ys).length + (xs.filter fun x => agree b x.val y.val).length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have e : ∀ zs, (pairs b (x :: xs) zs).length = (zs.filter fun z => agree b x.val z.val).length + (pairs b xs zs).length := fun zs => by simp [pairs]
    rw [e, e, ih, List.filter_append, List.length_append, List.filter_cons]
    by_cases hb : agree b x.val y.val = true <;> simp [hb] <;> omega

/-- `m` pairs are used and the others wait in `q`: together they are all pairs. -/
def All (b m : Nat) (H : Half) : Prop := m + H.q.length = (pairs b H.xs H.ys).length

theorem fill_all {b m : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} : ∀ n H, All b m H → All b m (evalWithAnswerFn h (fillM b nl nr n H)).2
  | 0, H, e => e
  | n + 1, H, e => by
    unfold fillM
    split_ifs with h1 h2
    · exact e
    · have hq : H.q = [] := by simpa using h1
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nl H.l) = y
      obtain ⟨_ | x, l'⟩ := y
      · exact e
      · refine fill_all n _ ?_
        unfold All at e ⊢
        rw [hq] at e
        simp only [List.length_nil, Nat.add_zero] at e
        simp only [List.length_map, pairs_left, e]
    · have hq : H.q = [] := by simpa using h1
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (nr H.r) = y
      obtain ⟨_ | x, l'⟩ := y
      · exact e
      · refine fill_all n _ ?_
        unfold All at e ⊢
        rw [hq] at e
        simp only [List.length_nil, Nat.add_zero] at e
        simp only [List.length_map, pairs_right, e]

/-- A pair is named by its two values. -/
abbrev kv (p : VT × VT) : Node × Node := Prod.map VT.val VT.val p

/-! ### The search -/

/-- Nodes below the root. -/
theorem low_fits {k : Nat} (hk : 0 < k) : ∀ (t : Tr) (j i : Nat), j < k → Red.PkACD.Fits (fun j _ _ => j < k) t j i
  | .tip _, _, _, hj => fun _ _ => hj
  | .join _ _ l r, j, i, hj => ⟨hj, low_fits hk l _ _ (by omega), low_fits hk r _ _ (by omega)⟩

include hM in
theorem try_log {b N : Nat} {tl tr : Tr} (hk : 0 < k) (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) : ∀ (n j m s : Nat) (H : Half), Flt h c b tl tr k 0 m s H →
    (∀ s' < s, (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length ≤ m) → All b m H → m + n = N →
    Tells h A M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) ∧
    (asked h (tryM c A (restU c A b N tl tr k) b tl tr k n j H)).length + ((lt H.l).sz + (lt H.r).sz) ≤ n + (tl.hardAt + tr.hardAt) ∧
    cnt h M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) ≤ n ∧
    (evalWithAnswerFn h (tryM c A (restU c A b N tl tr k) b tl tr k n j H) = none → WFt (.join b N tl tr) → Gd h c (.join b N tl tr) k 0 → cnt h M (tryM c A (restU c A b N tl tr k) b tl tr k n j H) = n ∨ j < cntB h A M (tryM c A (restU c A b N tl tr k) b tl tr k n j H))
  | 0, j, m, s, H, f, _, _, _ => by
    refine ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, ?_, le_rfl, fun _ _ _ => .inl rfl⟩
    have a1 : lt H.l = _ := Inv.lt h c f.l
    have a2 : lt H.r = _ := Inv.lt h c f.r
    rw [a1, a2]
    have := (fit_Lz h c f.l).sz; have := (fit_Lz h c f.r).sz
    change 0 + _ ≤ _; omega
  | n + 1, j, m, s, H, f, hs, al, hm => by
    have low : ∀ q, Red.PkACD.At (fun j _ _ => j < k) c q → M q = false := by rintro q ⟨j, i, n, a, b, hj, rfl⟩; exact hN j hj ..
    have mono : ∀ {α : Type} {p : OracleComp HashSpec α}, PkACD.Asks (Red.PkACD.At (fun j _ _ => j < k) c) p → Quiet h M p := fun {α p} e => by
      refine quiet_of h M ?_
      induction p using OracleComp.inductionOn with
      | pure a => trivial
      | query_bind q k ih => exact ⟨low q e.1, fun a => ih a (e.2 a)⟩
    have qF := mono (Red.PkACD.asks_fillM (b := b) (Red.PkACD.asks_nextM tl (k - 1) (2 * 0) (low_fits hk tl _ _ (by omega))) (Red.PkACD.asks_nextM tr (k - 1) (2 * 0 + 1) (low_fits hk tr _ _ (by omega))) (tl.cap + tr.cap) H)
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    have al' := fill_all h (nl := nextM c tl (k - 1) (2 * 0)) (nr := nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H al
    have p1 := p1.length_eq
    rw [List.length_append, List.length_append, List.length_append, Lt.length_qs, Lt.length_qs, Lt.length_qs, Lt.length_qs] at p1
    unfold tryM
    rw [asked_bind, List.length_append, cnt_bind, cntB_bind, qF.cnt, qF.cntB, Nat.zero_add, Nat.zero_add, evalWithAnswerFn_bind]
    generalize (asked h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H)).length = LF at p1 ⊢
    refine (fun (key : Tells h A M _ ∧ _) => ⟨tells_bind h A M qF key.1, key.2⟩) ?_
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p1 p2 al' ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨-, o2, s', f1, f2⟩ | ⟨-, o2, f1, f2, f3⟩
    · dsimp only at o2 f1 p1 ⊢
      obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      have hm' : m < (ShrincsGolfCandidate.Match.disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length := by
        by_contra hm
        rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
      rw [List.drop_eq_getElem_cons hm', List.map_cons] at hq
      obtain ⟨i1, i2, i3, i4⟩ := try_log (N := N) hk hN n (A.left j (h (c.ask k 0 0 p.1.val p.2.val))) (m + 1) s' ⟨l', r', xs', ys', q'⟩ ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm'⟩
        (fun s'' h'' => (f2 s'' h'').trans (Nat.le_succ m)) (by unfold All at al' ⊢; simp only [List.length_cons] at al' ⊢; omega) (by omega)
      dsimp only at i1 i2 i3 i4 ⊢
      refine ⟨tells_ask h A M (p := fun a => tryM c A (restU c A b N tl tr k) b tl tr k n (A.left j a) ⟨l', r', xs', ys', q'⟩) (hM _ _) i1 j, ?_⟩
      rw [asked_bind, cnt_bind, cntB_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have c2 : cntB h A M (hQuery (c.ask k 0 0 p.1.val p.2.val)) = if A.bad (h (c.ask k 0 0 p.1.val p.2.val)) = true then 1 else 0 := by simp [cntB, asked_hQuery, hM, List.countP_cons]
      have c1 : cnt h M (hQuery (c.ask k 0 0 p.1.val p.2.val)) = 1 := by simp [cnt, asked_hQuery, hM]
      rw [c1, c2, asked_hQuery]
      have a1 : lt l' = _ := Inv.lt h c f1.l
      have a2 : lt r' = _ := Inv.lt h c f1.r
      have b1 := (fit_Lz h c f1.l).sz; have b2 := (fit_Lz h c f1.r).sz
      rw [← a1] at b1; rw [← a2] at b2
      by_cases ha : A (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp only [if_pos ha, asked_pure, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, ?_, fun e => by cases e⟩
        change 1 + 0 ≤ _; omega
      by_cases hst : A.stop j (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp only [if_neg ha, if_pos hst, asked_pure, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, ?_, fun _ _ _ => .inr ?_⟩
        · change 1 + 0 ≤ _; omega
        · unfold Judge.stop at hst
          simp only [Bool.and_eq_true, beq_iff_eq] at hst
          rw [if_pos hst.1, hst.2]; omega
      · simp only [if_neg ha, if_neg hst, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by omega, by omega, fun e hw hg => ?_⟩
        rcases i4 e hw hg with i | i
        · exact .inl (by rw [i]; omega)
        · exact .inr (by have := left_lt A hst i; omega)
    · dsimp only at o2 f1 f2 p1 ⊢
      subst o2
      dsimp only
      obtain ⟨-, a2, -, a4⟩ := batch_spec h c tl (k - 1) 0 l' f1
      obtain ⟨-, b2, -, b4⟩ := batch_spec h c tr (k - 1) 1 r' f2
      have qL := mono (Red.PkACD.asks_batchM tl (k - 1) 0 (low_fits hk tl _ _ (by omega)) l')
      have qR := mono (Red.PkACD.asks_batchM tr (k - 1) 1 (low_fits hk tr _ _ (by omega)) r')
      have a4 := a4.length_eq; have b4 := b4.length_eq
      simp only [List.length_append, Lt.length_qs] at a4 b4
      have s1 := (fit_Lx h c tl (k - 1) 0).sz; have s2 := (fit_Lx h c tr (k - 1) 1).sz
      unfold All at al'
      simp only [List.length_nil, Nat.add_zero] at al'
      have bad : WFt (.join b N tl tr) → Gd h c (.join b N tl tr) k 0 → False := fun hw hg => by
        have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
        have := hg.2.2.2
        omega
      refine (fun (key : _ ∧ _ ∧ _) => ⟨key.1, key.2.1, key.2.2, fun _ hw hg => (bad hw hg).elim⟩) ?_
      unfold restU
      split_ifs
      swap
      · refine ⟨⟨fun _ q hq => (by cases hq), fun _ => rfl⟩, ?_, Nat.zero_le _⟩
        rw [asked_pure, List.length_nil]; omega
      dsimp only
      rw [asked_bind, asked_bind, cnt_bind, cnt_bind, qL.cnt, qR.cnt, ← al']
      generalize hps : ((pairs b (evalWithAnswerFn h (batchM c tl (k - 1) 0 l')).2 (evalWithAnswerFn h (batchM c tr (k - 1) 1 r')).2).filter (newPair ⟨l', r', xs', ys', []⟩)).take (N - m) = ps
      obtain ⟨e1, e2⟩ := last_log h c A M hM ps j
      have hl : ps.length ≤ n + 1 := by rw [← hps]; exact (List.length_take_le _ _).trans (by omega)
      refine ⟨tells_bind h A M qL (tells_bind h A M qR (by rw [← hps] at e1; exact e1)), ?_, ?_⟩
      · simp only [List.length_append]; omega
      · have : cnt h M (lastM c A k j ps) ≤ _ := List.countP_le_length; omega

include hM in
/-- **The whole search**: the result tells whether an answer was accepted; at most `n + hard` calls, at most `n` message calls; exactly `n` if it fails on a good hash,
unless it has met `SKIP_K + 1` refused words. -/
theorem full_log {b n : Nat} {tl tr : Tr} (hk : 0 < k) (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) :
    Tells h A M (fullU c A (.join b n tl tr) k) ∧ (asked h (fullU c A (.join b n tl tr) k)).length ≤ n + (Tr.join b n tl tr).hard ∧ cnt h M (fullU c A (.join b n tl tr) k) ≤ n ∧
    (evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = none → WFt (.join b n tl tr) → Gd h c (.join b n tl tr) k 0 →
      cnt h M (fullU c A (.join b n tl tr) k) = n ∨ SKIP_K < cntB h A M (fullU c A (.join b n tl tr) k)) := by
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨h1, h2, h3, h4⟩ := try_log h c A M hM (N := n) hk hN n SKIP_K 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) rfl (Nat.zero_add n)
  exact ⟨h1, le_trans (Nat.le_add_right _ _) h2, h3, h4⟩

end ShrincsGolfCandidate.S2769.Signer
