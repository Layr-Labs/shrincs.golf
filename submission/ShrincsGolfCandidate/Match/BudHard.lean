-- Modified 2026-12-15 (second and third follow-up entries): salt-retry limit set to 50,331,648, then to 37,748,736.
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SignerRand

/-!
# Hard cap of the matched search (`BudHard.lean`)

`cost_search`: both phases together make at most `Tr.hard` calls, for every oracle. This is the `C` of `SearchAll.total_moment`.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

/-! ### Hard cap of the search -/

/-- Every call of the context is one block. -/
def One (c : Ctx) : Prop := ∀ k i n a b, (c.ask k i n a b).blocks = 1

/-- **Hard cap**: both phases together, for every oracle. -/
theorem cost_search (h : Hash) {c : Ctx} (hp : Signer.Plain c) (hc : One c) (t : Tr) (k : Nat) :
    compBlocks h (searchM c t k) ≤ t.hard := Signer.blocks_search2_le c hp hc h t k

theorem plain_ht (l tree : Nat) (ends : List (List Node)) : Signer.Plain (htCtx l tree ends) :=
  fun _ _ _ => rfl

theorem one_ht (l tree : Nat) (ends : List (List Node)) : One (htCtx l tree ends) := fun k i n a b => by
  simp only [htCtx]
  split <;> rfl

theorem one_fts (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) : One (ftsCtx pos tops ds) :=
  fun k i n a b => by match k with | 0 | 1 | 2 | _ + 3 => rfl

theorem cost_trace (h : Hash) (run : Scheme.Sparse.Run) (save : Bool)
    (hr : ∀ st x, compBlocks h (run st 1 x) = 1) :
    ∀ n st x, compBlocks h (traceM run save n st x) = n
  | 0, _, _ => rfl
  | n+1, st, x => by
    rw [traceM, compBlocks_bind, hr, compBlocks_bind, cost_trace h run save hr n, compBlocks_pure]
    omega

theorem cost_htLeaf (h : Hash) (l tree lf : Nat) (co : List Nat) (save : Bool) :
    compBlocks h (htLeafM l tree lf co save) = htL l * (htW l - 1) := by
  have lo (c : Nat) := cost_trace h (htChainM l tree lf c) save (cost_htChain h l tree lf c 1)
  have hi (c : Nat) (es : List Node) :=
    cost_trace h (Fold.foldChainM l tree lf c es) save (cost_foldChain h l tree lf c es 1)
  simp only [htLeafM, compBlocks_bind, compBlocks_seqM, lo, hi, compBlocks_pure,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero]
  rw [← Nat.add_mul, foldA_add]

theorem cost_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    compBlocks h (htLeavesM seed l tree active) =
      ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * (htL l * (htW l - 1))) := by
  simp only [htLeavesM, compBlocks_bind, compBlocks_seqM, cost_coefs, cost_htLeaf, compBlocks_pure,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.zero_add, Nat.add_zero]

/-- Every lazy entry is charged for its first hash and its entire finishing chain. -/
def Weigh (h : Hash) (c : Ctx) (w : Nat → Nat) : Prop :=
  ∀ k i a, 1 + compBlocks h (c.finish k i a) = w k

theorem weigh_ht (h : Hash) (l tree : Nat) (ends : List (List Node)) :
    Weigh h (htCtx l tree ends) (fun _ => 1) := fun _ _ _ => rfl

theorem weigh_fts (h : Hash) (pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) : Weigh h (ftsCtx pos tops ds) ftsWeight := by
  intro k i a
  match k with
  | 0 | 1 =>
    simp only [ftsCtx, ftsWeight, ftsChainSaveM, compBlocks_bind, cost_ftsChain, compBlocks_pure,
      Nat.add_zero, Nat.sub_add_cancel (hd _)]
  | _ + 2 => rfl

theorem one_up {c : Ctx} (hc : One c) (K l tree lf : Nat) : One (upCtx c K l tree lf) := by
  intro k i n a b
  simp only [upCtx]
  split
  · exact blocks_wireHWots ..
  · exact hc ..

open Signer

def charge (qs : List Query) : Nat := (qs.map Query.blocks).sum

theorem charge_append (a b : List Query) : charge (a ++ b) = charge a + charge b := by
  simp only [charge, List.map_append, List.sum_append]

section
variable (h : Hash) (c : Ctx) (w : Nat → Nat) (hc : Bud.One c) (hw : Weigh h c w)

include hc hw in
theorem entry_cost {α : Type} (k i : Nat) (f : α → Nat) (a b : α → Node) (xs : List α) :
    charge (xs.flatMap fun p => entryLog h c k i (c.ask k i (f p) (a p) (b p))) = xs.length * w k := by
  induction xs with
  | nil => simp [charge]
  | cons p xs ih =>
    rw [List.flatMap_cons, charge_append, ih, entryLog, charge_append, List.length_cons, Nat.succ_mul]
    simp only [charge, List.map_singleton, List.sum_singleton, hc _ _ _ _ _, ← compBlocks_asked, hw _ _ _]
    omega

include hc hw in
theorem pre_bound : ∀ {t k i s}, Pre h c t k i s → charge ((lt s).log h c k i) ≤ t.lazyAt w k
  | .tip r, k, i, .tip seen, e => by
    rw [lt, Lt.log, entry_cost h c w hc hw k i (fun x => x) (fun _ => (c.lv k i).1) (fun _ => (c.lv k i).2),
      List.length_range, Tr.lazyAt]
    exact Nat.mul_le_mul_right _ e.1
  | .join b n tl tr, k, i, .join seen l r xs ys q, e => by
    obtain ⟨⟨m, hm, he, _⟩, el, er⟩ := e
    rw [lt, Lt.log, charge_append, charge_append, entry_cost h c w hc hw k i
      (fun _ => 0) Prod.fst Prod.snd, List.length_map, he, List.length_map, List.length_take, Tr.lazyAt]
    have h1 := pre_bound el
    have h2 := pre_bound er
    have h3 := Nat.mul_le_mul_right (w k) ((min_le_left m (D h c b tl tr k i).length).trans hm)
    omega
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim

end

theorem hard_vals :
    (htShape 0).lazyHard (fun _ => 1) (htHeight 0) = 80174 ∧
    (htShape 1).lazyHard (fun _ => 1) (htHeight 1) = 83576 ∧
    (htShape 2).lazyHard (fun _ => 1) (htHeight 2) = 81972 ∧
    (htShape 3).hard = 106700 ∧
    (ftsShape 4).lazyHard ftsWeight 6 = 48652 ∧
    (ftsShape 5).lazyHard ftsWeight 7 = 55276 ∧
    (ftsShape 6).lazyHard ftsWeight 8 = 72908 := by decide +kernel

theorem offer_counts : mTop 2 + mTop 1 + mTop 0 + mTop 4 = 4842785 ∧
    REJ_CAP + 1 = 26 ∧ M_FTS = 37748736 := by decide

open ShrincsGolfCandidate.Match (disc)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

def spent (h : Hash) (c : Ctx) (k : Nat) (H : Half) : Nat :=
  charge ((lt H.l).log h c (k - 1) 0 ++ (lt H.r).log h c (k - 1) 1)

section
variable (h : Hash) (c : Ctx) (w : Nat → Nat) (hc : Bud.One c) (hw : Weigh h c w)
  (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat)

include hc hw in
theorem spent_le (H : Half) (hl : Pre h c tl (k - 1) 0 H.l) (hr : Pre h c tr (k - 1) 1 H.r) :
    spent h c k H ≤ tl.lazyAt w (k - 1) + tr.lazyAt w (k - 1) := by
  rw [spent, charge_append]
  exact add_le_add (pre_bound h c w hc hw hl) (pre_bound h c w hc hw hr)

/- Already charged entries are not paid for again when the next offer needs more pairs. -/
include hc hw in
theorem try_bound : ∀ (n j m s : Nat) (H : Half), Flt h c b tl tr k 0 m s H →
    (∀ s' < s, (disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length ≤ m) →
    compBlocks h (tryM c A restU b tl tr k n j H) + spent h c k H ≤
      n + (tl.lazyAt w (k - 1) + tr.lazyAt w (k - 1))
  | 0, _, _, _, H, f, _ => by
    rw [tryM, compBlocks_pure, zero_add, zero_add]
    exact spent_le h c w hc hw tl tr k H f.l.pre f.r.pre
  | n+1, j, m, s, H, f, hs => by
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0))
      (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H s f hs (Nat.le_add_right _ _)
    have pay := (p1.map Query.blocks).sum_eq
    rw [List.map_append, List.sum_append, ← compBlocks_asked] at pay
    rw [tryM, compBlocks_bind]
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1))
      (tl.cap + tr.cap) H) = y at pay p2 ⊢
    obtain ⟨ok, l', r', xs', ys', q'⟩ := y
    change _ + spent h c k H = spent h c k ⟨l', r', xs', ys', q'⟩ at pay
    rcases p2 with ⟨-, o2, s', f1, f2⟩ | ⟨-, o2, f1, f2, -⟩
    · dsimp only at o2 f1
      obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      have hm : m < (disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s').length := by
        by_contra hm
        rw [List.drop_eq_nil_of_le (by omega)] at hq
        cases hq
      rw [List.drop_eq_getElem_cons hm, List.map_cons] at hq
      have bound := spent_le h c w hc hw tl tr k ⟨l', r', xs', ys', p :: q'⟩ f1.l.pre f1.r.pre
      dsimp only
      rw [compBlocks_bind, compBlocks_hQuery, hc]
      split_ifs
      · rw [compBlocks_pure]; omega
      · rw [compBlocks_pure]; omega
      · have ih := try_bound n (A.left j (evalWithAnswerFn h (hQuery (c.ask k 0 0 p.1.val p.2.val))))
          (m + 1) s' ⟨l', r', xs', ys', q'⟩
          ⟨f1.l, f1.r, f1.xs, f1.ys, (List.cons.inj hq).2, f1.gx, f1.gy,
           fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, hm⟩
          (fun s'' h'' => (f2 s'' h'').trans (Nat.le_succ m))
        change _ + spent h c k ⟨l', r', xs', ys', p :: q'⟩ ≤ _ at ih
        omega
    · dsimp only at o2 f1 f2
      subst o2
      have bound := spent_le h c w hc hw tl tr k ⟨l', r', xs', ys', []⟩ f1 f2
      dsimp only [restU]
      rw [compBlocks_pure]
      omega

include hc hw in
theorem full_bound (t : Tr) : compBlocks h (fullU c A t k) ≤ t.cap + t.lazyHard w k := by
  cases t with
  | tip r => exact Nat.zero_le _
  | join b n tl tr =>
    have i0 := inv_init h c (.join b n tl tr) k 0
    have e0 : ta h c b tl tr k 0 0 = 0 :=
      tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_, _, _, _, i0⟩ := i0
    rw [e0] at i0
    exact (Nat.le_add_right _ _).trans (try_bound h c w hc hw A b tl tr k n SKIP_K 0 0 _ i0
      (fun _ h => absurd h (Nat.not_lt_zero _)))

end
end ShrincsGolfCandidate.S2769.Bud
