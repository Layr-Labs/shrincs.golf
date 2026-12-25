-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Paired2753
set_option debug.skipKernelTC true

/-! The root answers form a list in discovery order. On good child lists
a failed search either misses on this whole list or sees too many refusals.
The statements concern physical hash keys, including when guards merge. -/
namespace ShrincsGolfCandidate.S2769.Red.Offer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun footprint tableDraw extend)
open ShrincsGolfCandidate.S2795.BudF (pr pr_le_one pr_or_le pr_mono pr_congr pr_false pr_le_ov ov ov_pos ov_neg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (disc disc_nodup lt_tauH errG pT)
open scoped ENNReal BigOperators

attribute [local instance 10] Classical.propDecidable
noncomputable section

def keys (h : Hash) (c : Ctx) : Tr → Nat → Nat → List Query
  | .tip n, k, i => (List.range n).map fun a => c.ask k i a (c.lv k i).1 (c.lv k i).2
  | .join b n l r, k, i =>
    ((D h c b l r k i).take n).map fun p => c.ask k i 0 p.1 p.2

def value (h : Hash) (c : Ctx) (k i : Nat) (q : Query) : Node :=
  (finishAt h c k i q).1

theorem entries (h : Hash) (c : Ctx) (t : Tr) (k i : Nat) :
    E h c t k i = (keys h c t k i).map (value h c k i) := by
  cases t <;> rw [E, keys, List.map_map] <;> rfl

theorem keys_len {h : Hash} {c : Ctx} {t : Tr} {k i : Nat} (hg : Gd h c t k i) :
    (keys h c t k i).length = t.cap := by
  simpa only [entries, List.length_map] using Gd.len h c hg

theorem keys_at {h : Hash} {c : Ctx} {t : Tr} {k i : Nat} {q : Query}
    (hq : q ∈ keys h c t k i) :
    ∃ n a b, At t k i k i n ∧ q = c.ask k i n a b := by
  cases t with
  | tip r =>
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
    exact ⟨n, _, _, ⟨rfl, rfl, List.mem_range.mp hn⟩, rfl⟩
  | join =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨0, _, _, .inl ⟨rfl, rfl, rfl⟩, rfl⟩

theorem keys_nodup {h : Hash} {c : Ctx} {t : Tr} {k i : Nat}
    (hc : AskInjAt c t k i) (hg : Gd h c t k i) : (keys h c t k i).Nodup := by
  cases t with
  | tip r =>
    refine List.nodup_range.map_on fun x hx y hy e => ?_
    exact (hc _ _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,List.mem_range.mp hx⟩ ⟨rfl,rfl,List.mem_range.mp hy⟩ e).2.2.1
  | join b n l r =>
    have hd : (D h c b l r k i).Nodup := disc_nodup _ _ _ hg.2.1 hg.2.2.1 _
    refine (hd.sublist (List.take_sublist n _)).map_on fun x _ y _ e => Prod.ext_iff.mpr ?_
    exact (hc _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl,rfl,rfl⟩) (.inl ⟨rfl,rfl,rfl⟩) e).2.2.2 (.inl ⟨rfl,rfl⟩)

def Lost (A : Judge) (j : Nat) (us : List Ans) : Prop :=
  (∀ a ∈ us, ¬ A a = true) ∨ j < us.countP A.bad

theorem lost_cons {A : Judge} {j : Nat} {u : Ans} {us : List Ans}
    (ha : ¬ A u = true) (hs : A.stop j u = true ∨ Lost A (A.left j u) us) :
    Lost A j (u :: us) := by
  rw [Lost, List.forall_mem_cons, List.countP_cons]
  simp only [Judge.stop, Bool.and_eq_true, beq_iff_eq, Lost, Judge.left] at hs
  rcases hs with ⟨hb,rfl⟩ | h | h
  · right; rw [if_pos hb]; omega
  · exact .inl ⟨ha,h⟩
  · right; split_ifs at * <;> omega

section
variable (h : Hash) (c : Ctx) (A : Judge) {b N : Nat} {l r : Tr} {k : Nat}
  (hw : WFt (.join b N l r)) (hg : Gd h c (.join b N l r) k 0)
include hw hg

theorem try_lost : ∀ (n j m : Nat) (H : Half),
    Flt h c b l r k 0 m (ta h c b l r k 0 m) H → m + n ≤ (D h c b l r k 0).length →
    evalWithAnswerFn h (tryM c A restU b l r k n j H) = none →
    Lost A j ((((D h c b l r k 0).drop m).take n).map fun p => h (c.ask k 0 0 p.1 p.2)) := by
  intro n
  induction n with
  | zero => intro j m H _ _ _; left; simp
  | succ n ih =>
    intro j m H e hm he
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c l (k - 1) (2 * 0))
      (next_spec h c r (k - 1) (2 * 0 + 1)) m (l.cap + r.cap) H _ e
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    rw [tryM, evalWithAnswerFn_bind] at he
    generalize evalWithAnswerFn h (fillM b (nextM c l (k-1) (2*0))
      (nextM c r (k-1) (2*0+1)) (l.cap+r.cap) H) = y at p2 he
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    rcases p2 with ⟨_, o2, s, f1, f2⟩ | ⟨_, _, _, _, f3⟩
    swap
    · have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
      omega
    dsimp only at o2 f1 he
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, hq'⟩ := List.cons.inj hq
    have hD : (D h c b l r k 0)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b l r k 0).take (m+1))[m]? = (D h c b l r k 0)[m]? :=
        List.getElem?_take_of_lt (Nat.lt_succ_self m)
      have tk : (D h c b l r k 0).take (m+1) =
          (disc (agree b) (E h c l (k-1) (2*0)) (E h c r (k-1) (2*0+1)) s).take (m+1) :=
        take_disc _ _ _ t1 t2
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]
      rfl
    obtain ⟨hm', eD⟩ := List.getElem?_eq_some_iff.1 hD
    rw [List.drop_eq_getElem_cons hm', eD, List.take_succ_cons, List.map_cons]
    have fl : Flt h c b l r k 0 (m + 1) (ta h c b l r k 0 (m + 1)) ⟨l', r', xs', ys', q'⟩ := by
      rw [t3]
      exact ⟨f1.l, f1.r, f1.xs, f1.ys, hq', f1.gx, f1.gy,
        fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, t2⟩
    dsimp only at he
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at he
    split_ifs at he with ha hs
    · cases he
    · exact lost_cons ha (.inl hs)
    · exact lost_cons ha (.inr (ih _ (m+1) _ fl (by omega) he))

theorem full_lost (he : evalWithAnswerFn h (fullU c A (.join b N l r) k) = none) :
    Lost A SKIP_K ((keys h c (.join b N l r) k 0).map h) := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b N l r) k 0
  rw [keys, List.map_map]
  exact try_lost h c A hw hg N SKIP_K 0 _ i0 (by simpa using hg.2.2.2) he

end

open ShrincsGolfCandidate.S2795.BudF (pr_none_le pr_cons_le Good Skip)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)

/-- The count may include refusals after a winner, which only increases
the upper bound. The keys, unlike the physical guard inputs, are distinct. -/
theorem refused_count {α : Type} [Fintype α] [DecidableEq α] (B : Ans → Bool)
    (qs : List α) (hn : qs.Nodup) (j : Nat) :
    48 ^ j * pr (fun g : α → Ans => j ≤ (qs.map g).countP B) ≤
      (1 + pr (fun a => B a = true) * 48) ^ qs.length := by
  induction qs generalizing j with
  | nil =>
    cases j with
    | zero => simp only [List.length_nil, pow_zero, one_mul]; exact pr_le_one _
    | succ j =>
      rw [pr_congr (Q := fun _ => False) (by simp), pr_false, mul_zero]; exact bot_le
  | cons q qs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    cases j with
    | zero =>
      rw [pow_zero, one_mul]
      exact (pr_le_one _).trans (one_le_pow₀ le_self_add)
    | succ j =>
      let S := fun a => B a = true
      let F := fun j (g : α → Ans) => j ≤ (qs.map g).countP B
      have e : pr (fun g : α → Ans => j+1 ≤ ((q::qs).map g).countP B) ≤
          pr (F (j+1)) + pr S * pr (F j) := by
        refine (pr_mono ?_).trans ((pr_or_le _ _).trans (add_le_add le_rfl
          (pr_cons_le q qs h1 S (fun us => j ≤ us.countP B))))
        intro g hg
        rw [List.map_cons, List.countP_cons] at hg
        split at hg
        · exact .inr ⟨by assumption, by omega⟩
        · exact .inl (by unfold F; omega)
      refine (mul_le_mul_right e _).trans ?_
      rw [List.length_cons, pow_succ _ qs.length, mul_add, mul_add _ 1, mul_one]
      refine add_le_add (ih h2 (j+1)) ?_
      rw [show (48 : ℝ≥0∞) ^ (j+1) * (pr S * pr (F j)) =
        48 ^ j * pr (F j) * (pr S * 48) by rw [pow_succ]; ring]
      exact mul_le_mul_left (ih h2 j) _

theorem lost_bound {α : Type} [Fintype α] [DecidableEq α] {l cr : Nat}
    (hl : l < 4) (hc : cr < htCarryT l) (qs : List α) (hn : qs.Nodup) :
    pr (fun g : α → Ans => Lost (accU (skipOK l) l cr) SKIP_K (qs.map g)) ≤
      qE (1 - CapU.hit l) ^ qs.length + CapU.refused l cr qs.length := by
  let A := accU (skipOK l) l cr
  have eg : ∀ a, A a = true ↔ Good (decodeHWotsTarget l cr) (skipOK l) a := by
    intro a; simp only [A, accU, Good]; cases decodeHWotsTarget l cr a <;> simp
  have es : ∀ a, A.bad a = true ↔ Skip (decodeHWotsTarget l cr) (skipOK l) a := by
    intro a; simp only [A, accU, Skip]; cases decodeHWotsTarget l cr a <;> simp
  refine (pr_or_le _ _).trans (add_le_add ?_ ?_)
  · rw [← CapU.pr_not_good hl hc]
    change pr (fun g : α → Ans => ∀ a ∈ qs.map g, ¬ A a = true) ≤ _
    simp only [eg]
    exact pr_none_le _ qs hn
  · unfold CapU.refused
    rw [← pr_congr es, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), mul_comm]
    exact refused_count A.bad qs hn _

theorem paired_lost_bound {α : Type} [Fintype α] [DecidableEq α] {cr : Nat}
    (hc : cr < htCarryT 0) (qs : List α) (hn : qs.Nodup) :
    pr (fun g : α → Ans => Lost (PairedVerify.choose0 cr) SKIP_K (qs.map g)) ≤
      qE (1 - CapU.hit 0) ^ qs.length + CapU.refused 0 cr qs.length := by
  let A := PairedVerify.choose0 cr
  have eg : ∀ a, A a = true ↔ Good (HT0.checked cr) HT0.accepted a :=
    fun a => (HT0.good_word cr a).symm
  have es : ∀ a, A.bad a = true ↔ Skip (HT0.checked cr) HT0.accepted a :=
    fun a => (HT0.skip_word cr a).symm
  refine (pr_or_le _ _).trans (add_le_add ?_ ?_)
  · rw [← HT0.pr_not_good hc]
    change pr (fun g : α → Ans => ∀ a ∈ qs.map g, ¬ A a = true) ≤ _
    simp only [eg]
    exact pr_none_le _ qs hn
  · rw [← HT0.refused_eq hc]
    unfold HT0.refused
    rw [← pr_congr es, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), mul_comm]
    exact refused_count A.bad qs hn _

end
end ShrincsGolfCandidate.S2769.Red.Offer

namespace ShrincsGolfCandidate.S2769.CapU
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Scheme
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.Match (errG)
open BiasedJoin (bound)
open Signer (shp)
open scoped ENNReal
attribute [local instance 10] Classical.propDecidable

def pairedOfferLaw (cr : Nat) (c : Ctx) (t : Tr) (k : Nat) (ch : RCache) : Prop :=
  Pr[fun x => x.1 = none | roRun (fullU c (PairedVerify.choose0 cr) t k) ch] ≤
    ENNReal.ofReal (bound * errG (1 / 2 ^ 126) (shp t)) +
      (qE (1 - hit 0) ^ t.cap + refused 0 cr t.cap)
end ShrincsGolfCandidate.S2769.CapU
