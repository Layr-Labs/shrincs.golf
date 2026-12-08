import ShrincsGolfCandidate.Bgs4.Ext2899.BlindBoundMaxForm

/-!
# EXT-10 · Freshness of the early stream (`EarlyFresh2899.lean`)

EXT-3's `detGame_bad_le` charges an unsigned early hit `k` through `EarlyTailHyp`, a tail bound on
the early-hit count `K` that must hold **for every fixed pair of tapes** `(b, e)`. That form is not a
consequence of EXT-2's `GTree` theorem: with `e` fixed, the early digest `e[k]` tells the adversary
that its query was the honest point (EXT-2's adversary only learns this when it signs). See
`py/o1_leak_counterexample.py`: per tape `E[K] = 9/8`, while EXT-2 gives `E[K] ≤ (2 − p)Q/|G| = 1`.

This file proves the structural facts that let the bound be re-derived from tape-**averaged**
quantities only:

* `run_early_mono`: the early log only grows along a run.
* `run_early_take` (**freshness**): `Pr[k < K]` depends on the early stream only through its first
  `k` entries. The `(k+1)`-th early hit is decided before `e[k]` is read.
* `ev_fK_XkT_le`: on the concatenated tape `t = b ++ e`, the unsigned-early-hit indicator
  `XkT L t k` may be replaced by the coverage density `cov t` of one fresh digest:
  `E_t[Pr[k < K]·[XkT L t k]] ≤ E_t[Pr[k < K]·cov t]`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 0. Small `ProbComp` plumbing -/

theorem probEvent_bind_congr_supp {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (h : ∀ x ∈ support mx, Pr[q | f x] = Pr[q | g x]) :
    Pr[q | mx >>= f] = Pr[q | mx >>= g] := by
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [h x hx]
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

theorem ev_congr_S {α : Type} {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (F : α → ℝ≥0∞) :
    expectedValue mx F = expectedValue my F := by
  simp only [expectedValue_def]
  apply tsum_congr; intro t
  rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]

theorem ev_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (F : α → β → ℝ≥0∞) :
    expectedValue mx (fun x => expectedValue my (fun y => F x y)) =
      expectedValue my (fun y => expectedValue mx (fun x => F x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => tsum_congr fun x => ?_
  ring

theorem ev_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    expectedValue mx (fun _ => c) = c := by
  rw [expectedValue_def, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub]
  simp

theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * F x) = c * expectedValue mx F := by
  rw [show (fun x => c * F x) = (fun x => F x * c) by funext x; ring, expectedValue_mul_const, mul_comm]

theorem ev_map_pure {α β : Type} (mx : ProbComp α) (f : α → β) (F : β → ℝ≥0∞) :
    expectedValue (mx >>= fun x => pure (f x)) F = expectedValue mx (fun x => F (f x)) := by
  rw [expectedValue_bind]; simp only [expectedValue_pure]

/-! ### 1. The early log only grows -/

theorem hqStep_early_mono (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (hqStep P r m s), s.core.early.length ≤ p.2.core.early.length := by
  intro p hp
  unfold hqStep hqPre at hp
  simp only [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hfin⟩ := hp
  obtain ⟨c1, hc1, hpre1⟩ := hpre
  obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, _, _, hearly2, _, _⟩ |
      ⟨x, rfl, _⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    show s.core.early.length ≤ c2.early.length
    rw [hearly2, hearly1]
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, _, rfl⟩ := hfin
    show s.core.early.length ≤ (earlyUpd m x q.1 c1).early.length
    simp only [earlyUpd, List.length_append, List.length_singleton]
    rw [hearly1]; omega

theorem signLookup_early (m : Msg) (c : Core G Msg D) :
    (∀ a c2, signLookup m c = .fin a c2 → c2.early = c.early) ∧
    (∀ x c2, signLookup m c = .fresh x c2 → c2 = c) := by
  unfold signLookup
  cases c.mst m <;> simp

theorem signStep_early_mono (P : Prm G D) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (signStep P m s), s.core.early.length ≤ p.2.core.early.length := by
  intro p hp
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pre, ⟨c1, hc1, rfl⟩, hfin⟩ := hp
  obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  obtain ⟨hfinE, hfreshE⟩ := signLookup_early m c1
  cases hsl : signLookup m c1 with
  | fin a c2 =>
    rw [hsl] at hfin
    simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    show s.core.early.length ≤ c2.early.length
    rw [hfinE a c2 hsl, hearly1]
  | fresh x c2 =>
    rw [hsl] at hfin
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, _, rfl⟩ := hfin
    have h2 := hfreshE x c2 hsl
    subst h2
    show s.core.early.length ≤ (freshUpd m x q.1 c2).early.length
    simp only [freshUpd]; rw [hearly1]

theorem run_early_mono (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      ∀ s' ∈ support (run P adv rem srem s), s.core.early.length ≤ s'.core.early.length := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s s' hs'
    simp only [run, support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; exact le_rfl
  | hq r m k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨p, hp, hs'⟩ := hs'
      exact (hqStep_early_mono P r m s p hp).trans (ih p.1 rem srem p.2 s' hs')
  | sign m k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      cases srem with
      | zero =>
        simp only [run, support_pure, Set.mem_singleton_iff] at hs'
        subst hs'; exact le_rfl
      | succ srem =>
        simp only [run, mem_support_bind_iff] at hs'
        obtain ⟨p, hp, hs'⟩ := hs'
        exact (signStep_early_mono P m s p hp).trans (ih p.1 rem srem p.2 s' hs')
  | other k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨s1, hs1, hs'⟩ := hs'
      unfold otherStep at hs1
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs1
      obtain ⟨b, _, rfl⟩ := hs1
      have h := ih rem srem _ s' hs'
      exact h

/-- Once more than `k` early hits happened, the event `k < K` holds surely. -/
theorem bind_run_event_one (P : Prm G D) {α : Type} (mx : ProbComp α) (a : α → Adv G Msg D)
    (f : α → St G Msg D) (rem srem k : Nat) (h : ∀ x ∈ support mx, k < (f x).core.early.length) :
    Pr[fun s => k < s.core.early.length | mx >>= fun x => run P (a x) rem srem (f x)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun s hs => ?_⟩
  simp only [mem_support_bind_iff] at hs
  obtain ⟨x, hx, hs⟩ := hs
  exact lt_of_lt_of_le (h x hx) (run_early_mono P (a x) rem srem (f x) s hs)

/-! ### 2. Freshness: `Pr[k < K]` reads only the first `k` early digests -/

private theorem take_pos_nil {l : List D} {n : Nat} (hn : 0 < n) (h : ([] : List D).take n = l.take n) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp at h

/-- **Freshness of the early stream.** From a state whose early log has length `j`, the probability of
    `k < K` is the same for two early streams that agree on their first `k − j` entries. -/
theorem run_early_take (P : Prm G D) (k : Nat) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (br er er' : List D),
      er.take (k - c.early.length) = er'.take (k - c.early.length) →
      Pr[fun s => k < s.core.early.length | run P adv rem srem ⟨c, br, er⟩] =
        Pr[fun s => k < s.core.early.length | run P adv rem srem ⟨c, br, er'⟩] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c br er er' _
    simp only [run, probEvent_pure]
  | hq r m kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      simp only [run, hqStep, bind_assoc]
      apply probEvent_bind_congr_supp
      intro pre hpre
      unfold hqPre at hpre
      simp only [mem_support_bind_iff] at hpre
      obtain ⟨c1, hc1, hpre1⟩ := hpre
      obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m c c1 hc1
      rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, _, _, hearly2, _, _⟩ |
          ⟨x, rfl, _⟩
      · simp only [pure_bind]
        apply ih a rem srem c2 br er er'
        rw [hearly2, hearly1]; exact hag
      · simp only [bind_assoc, pure_bind]
        by_cases hjk : c.early.length < k
        · have hpos : 0 < k - c.early.length := by omega
          cases er with
          | nil =>
            have h' : er' = [] := take_pos_nil hpos hag
            subst h'; rfl
          | cons g t =>
            cases er' with
            | nil =>
              exfalso
              obtain ⟨n, hn⟩ : ∃ n, k - c.early.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
              rw [hn] at hag; simp at hag
            | cons g' t' =>
              obtain ⟨n, hn⟩ : ∃ n, k - c.early.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
              rw [hn, List.take_succ_cons, List.take_succ_cons] at hag
              obtain ⟨rfl, htail⟩ := List.cons.inj hag
              simp only [popOr, pure_bind]
              apply ih (some g) rem srem (earlyUpd m x g c1) br t t'
              have hlen : (earlyUpd m x g c1).early.length = c.early.length + 1 := by
                simp only [earlyUpd, List.length_append, List.length_singleton]; rw [hearly1]
              rw [hlen, show k - (c.early.length + 1) = n by omega]
              exact htail
        · have hlt : ∀ (e0 : List D), ∀ p ∈ support (popOr P.dist e0),
              k < (⟨earlyUpd m x p.1 c1, br, p.2⟩ : St G Msg D).core.early.length := by
            intro e0 p _
            show k < (earlyUpd m x p.1 c1).early.length
            simp only [earlyUpd, List.length_append, List.length_singleton]
            rw [hearly1]; omega
          rw [bind_run_event_one P (popOr P.dist er) (fun p => kk (some p.1))
              (fun p => ⟨earlyUpd m x p.1 c1, br, p.2⟩) rem srem k (hlt er),
            bind_run_event_one P (popOr P.dist er') (fun p => kk (some p.1))
              (fun p => ⟨earlyUpd m x p.1 c1, br, p.2⟩) rem srem k (hlt er')]
  | sign m kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      cases srem with
      | zero => simp only [run, probEvent_pure]
      | succ srem =>
        simp only [run, signStep, bind_assoc]
        apply probEvent_bind_congr_supp
        intro pre hpre
        unfold sgPre at hpre
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
        obtain ⟨c1, hc1, rfl⟩ := hpre
        obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m c c1 hc1
        obtain ⟨hfinE, hfreshE⟩ := signLookup_early m c1
        cases hsl : signLookup m c1 with
        | fin a c2 =>
          simp only [pure_bind]
          apply ih a rem srem c2 br er er'
          rw [hfinE a c2 hsl, hearly1]; exact hag
        | fresh x c2 =>
          have h2 := hfreshE x c2 hsl
          subst h2
          simp only [bind_assoc, pure_bind]
          apply probEvent_bind_congr_supp
          intro p _
          apply ih (some (x, p.1)) rem srem (freshUpd m x p.1 c2) p.2 er er'
          show er.take (k - (freshUpd m x p.1 c2).early.length) =
            er'.take (k - (freshUpd m x p.1 c2).early.length)
          simp only [freshUpd]; rw [hearly1]; exact hag
  | other kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      simp only [run, otherStep, bind_assoc, pure_bind]
      apply probEvent_bind_congr_supp
      intro b _
      exact ih rem srem _ br er er' hag

/-! ### 3. Replacing the unsigned-early-hit indicator by the coverage density -/

/-- `Pr[k < K]` from the tapes `(b, e)`. -/
noncomputable def fK (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (b e : List D) : ℝ≥0∞ :=
  Pr[fun s => k < s.core.early.length | run P adv Q L (initSt b e)]

/-- Coverage density of one fresh digest against the list `t`. -/
noncomputable def cov (P : Prm G D) (covered : List D → D → Prop) (t : List D) : ℝ≥0∞ :=
  expectedValue P.dist (fun g => ind (covered t g))

theorem fK_take (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (b e : List D) :
    fK P adv Q L k b e = fK P adv Q L k b (e.take k) := by
  unfold fK initSt
  apply run_early_take P k adv Q L emptyCore b e (e.take k)
  simp [emptyCore, List.take_take]

/-- `fK` on the concatenated tape is a function of its first `L + k` entries. -/
noncomputable def hK (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (w : List D) : ℝ≥0∞ :=
  fK P adv Q L k (w.take L) (w.drop L)

theorem fK_eq_hK (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (t : List D) :
    fK P adv Q L k (t.take L) (t.drop L) = hK P adv Q L k (t.take (L + k)) := by
  unfold hK
  rw [fK_take P adv Q L k (t.take L) (t.drop L),
    fK_take P adv Q L k ((t.take (L + k)).take L) ((t.take (L + k)).drop L)]
  have h1 : (t.take (L + k)).take L = t.take L := by
    rw [List.take_take]; congr 1; omega
  have h2 : ((t.take (L + k)).drop L).take k = (t.drop L).take k := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rw [h1, h2]

theorem take_eraseIdx_self (t : List D) (j : Nat) : (t.eraseIdx j).take j = t.take j := by
  rw [List.eraseIdx_eq_take_drop_succ]
  by_cases h : j ≤ t.length
  · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
  · rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_take, Nat.min_self]

theorem cov_mono (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {l1 l2 : List D} (h : ∀ y ∈ l1, y ∈ l2) : cov P covered l1 ≤ cov P covered l2 := by
  unfold cov
  apply expectedValue_mono; intro g
  by_cases h1 : covered l1 g
  · rw [ind_of h1, ind_of (hmono l1 l2 g h h1)]
  · rw [ind_of_not h1]; exact bot_le

/-- **The unsigned-early-hit charge, averaged.** For `k < N`, on the concatenated tape
    `t ← sampleList (L + N)`:
    `E_t[Pr[k < K | t]·[XkT L t k]] ≤ E_t[Pr[k < K | t]·cov t]`.
    The early digest `t[L + k]` is fresh when the `(k+1)`-th early hit happens (`run_early_take`), so
    it is covered by the rest of the tape with probability `cov` of that rest. -/
theorem ev_fK_XkT_le (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N k : Nat) (hk : k < N) :
    expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) ≤
      expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
  classical
  set j := L + k with hj
  have hjn : j < L + N := by omega
  -- the pick law, read as an equality of expectations
  have hpick : ∀ F : Option D × List D → ℝ≥0∞,
      expectedValue (sampleList P.dist (L + N)) (fun t => F (t[j]?, t.eraseIdx j)) =
        expectedValue P.dist (fun g => expectedValue (sampleList P.dist (L + N - 1))
          (fun u => F (some g, u))) := by
    intro F
    rw [← ev_map_pure (sampleList P.dist (L + N)) (fun t => (t[j]?, t.eraseIdx j)) F,
      ev_congr_S (sampleList_pick_law P.dist j (L + N) hjn) F, expectedValue_bind]
    apply congrArg; funext g
    rw [ev_map_pure]
  -- the common value
  set V := expectedValue (sampleList P.dist (L + N - 1))
      (fun u => hK P adv Q L k (u.take j) * cov P covered u) with hV
  have hL : expectedValue (sampleList P.dist (L + N))
      (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) = V := by
    have h1 : (fun t : List D => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) =
        (fun t => hK P adv Q L k ((t.eraseIdx j).take j) *
          ind (∃ g, t[j]? = some g ∧ covered (t.eraseIdx j) g)) := by
      funext t
      rw [fK_eq_hK, take_eraseIdx_self]
      rfl
    rw [h1, hpick (fun o : Option D × List D =>
      hK P adv Q L k (o.2.take j) * ind (∃ g, o.1 = some g ∧ covered o.2 g))]
    simp only [Option.some.injEq, exists_eq_left']
    rw [ev_swap]
    apply congrArg; funext u
    rw [ev_const_mul]
    rfl
  have hR : V ≤ expectedValue (sampleList P.dist (L + N))
      (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
    calc V = expectedValue P.dist (fun _ => V) := (ev_const _ _).symm
      _ = expectedValue (sampleList P.dist (L + N))
            (fun t => hK P adv Q L k ((t.eraseIdx j).take j) * cov P covered (t.eraseIdx j)) := by
          rw [hpick (fun o => hK P adv Q L k (o.2.take j) * cov P covered o.2)]
      _ ≤ _ := by
          apply expectedValue_mono; intro t
          rw [take_eraseIdx_self, ← fK_eq_hK]
          exact mul_le_mul' le_rfl (cov_mono P covered hmono (fun y hy => (List.eraseIdx_sublist t j).subset hy))
  rw [hL]; exact hR

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
