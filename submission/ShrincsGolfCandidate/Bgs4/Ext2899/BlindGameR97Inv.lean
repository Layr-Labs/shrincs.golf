import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGameR97

/-!
# EXT-3 · Blind-game invariants and the bad-event inclusion (`BlindGameR97Inv.lean`)

`Inv base0 early0 srem s` says: base pops are a prefix of `base0` and the base rest still covers the
signing budget `srem`; the early rest is `early0.drop K`; early-log digests are `early0` entries;
every signed digest is a base pop or the early digest of a signed message; message states and the
early log agree.

`run_inv` propagates `Inv` along every run; `detBad_imp` turns a detached bad event into a
tape-level event when there is no early overflow (`K ≤ N`):
`otherBad ∨ (∃ tag3 answer covered by base0 ++ early0) ∨ (∃ k < K, Xk k)`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Invariants -/

structure CoreInv (c : Core G Msg D) : Prop where
  hsd : ∀ g ∈ c.sd, g ∈ c.basePops ∨
    ∃ k x m, c.early[k]? = some (x, m, g) ∧ c.mst m = .signedEarly x g k
  hmst : ∀ k x m g, c.early[k]? = some (x, m, g) →
    c.mst m = .earlyHit x g k ∨ c.mst m = .signedEarly x g k
  hrev : ∀ m x g k, (c.mst m = .earlyHit x g k ∨ c.mst m = .signedEarly x g k) →
    c.early[k]? = some (x, m, g)

structure Inv (base0 early0 : List D) (srem : Nat) (s : St G Msg D) : Prop where
  core : CoreInv s.core
  hbase : s.core.basePops.reverse ++ s.bRest = base0
  hsrem : srem ≤ s.bRest.length
  hrest : s.eRest = early0.drop s.core.early.length
  hval : ∀ k x m g, s.core.early[k]? = some (x, m, g) → k < early0.length → early0[k]? = some g

theorem coreInv_empty : CoreInv (emptyCore : Core G Msg D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg; cases hg
  · intro k x m g h; simp [emptyCore] at h
  · intro m x g k h; simp [emptyCore] at h

theorem inv_init (base0 early0 : List D) (srem : Nat) (h : srem ≤ base0.length) :
    Inv base0 early0 srem (initSt base0 early0 : St G Msg D) := by
  refine ⟨coreInv_empty, ?_, h, ?_, ?_⟩
  · simp [initSt, emptyCore]
  · simp [initSt, emptyCore]
  · intro k x m g hk; simp [initSt, emptyCore] at hk

/-- Changes that only move untouched messages to `noHon`/`hidden` (and leave `sd`, `basePops`,
    `early` alone) preserve `CoreInv`. -/
theorem coreInv_of_agree {c c1 : Core G Msg D} (h : CoreInv c) (hsd : c1.sd = c.sd)
    (hbp : c1.basePops = c.basePops) (hearly : c1.early = c.early)
    (hagree : ∀ m', c.mst m' ≠ .untouched → c1.mst m' = c.mst m')
    (hnew : ∀ m', c.mst m' = .untouched →
      (c1.mst m' = .untouched ∨ c1.mst m' = .noHon ∨ ∃ x, c1.mst m' = .hidden x)) :
    CoreInv c1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [hsd] at hg
    rcases h.hsd g hg with hb | ⟨k, x, m, he, hm⟩
    · left; rw [hbp]; exact hb
    · right
      refine ⟨k, x, m, by rw [hearly]; exact he, ?_⟩
      rw [hagree m (by rw [hm]; intro h'; cases h')]; exact hm
  · intro k x m g he
    rw [hearly] at he
    have hm := h.hmst k x m g he
    have hne : c.mst m ≠ .untouched := by
      rcases hm with hm | hm <;> rw [hm] <;> intro h' <;> cases h'
    rw [hagree m hne]; exact hm
  · intro m x g k hm
    by_cases hu : c.mst m = .untouched
    · exfalso
      rcases hnew m hu with h1 | h1 | ⟨x', h1⟩ <;> rcases hm with hm | hm <;> rw [h1] at hm <;> cases hm
    · rw [hagree m hu] at hm
      rw [hearly]; exact h.hrev m x g k hm

theorem coreInv_touch (P : Prm G D) (m : Msg) {c : Core G Msg D} (h : CoreInv c) :
    ∀ c1 ∈ support (touch P m c), CoreInv c1 := by
  intro c1 hc1
  obtain ⟨hsd, hbp, _, hearly, _, hoth, hfix, hnew⟩ := touch_support P m c c1 hc1
  by_cases hu : c.mst m = .untouched
  · apply coreInv_of_agree h hsd hbp hearly
    · intro m' hm'
      by_cases he : m' = m
      · subst he; exact absurd hu hm'
      · exact hoth m' he
    · intro m' hm'
      by_cases he : m' = m
      · subst he
        rcases hnew hu with h1 | ⟨x, h1⟩
        · right; left; exact h1
        · right; right; exact ⟨x, h1⟩
      · left; rw [hoth m' he]; exact hm'
  · rw [hfix hu]; exact h

/-- Support of the stream-free lookup: the core only changes in `cache`/`tag3`, and an early
    pre-result comes from a hidden honest point. -/
theorem hqLookup_support (P : Prm G D) (r : G) (m : Msg) (c : Core G Msg D) :
    ∀ pre ∈ support (hqLookup P r m c),
      (∃ a c2, pre = .fin a c2 ∧ c2.sd = c.sd ∧ c2.basePops = c.basePops ∧ c2.early = c.early ∧
        c2.mst = c.mst ∧ c2.otherBad = c.otherBad) ∨
      (∃ x, pre = .early x c ∧ c.mst m = .hidden x) := by
  intro pre hpre
  have hfresh : ∀ pre ∈ support (hqLookup.hqFresh P r m c),
      ∃ a c2, pre = .fin a c2 ∧ c2.sd = c.sd ∧ c2.basePops = c.basePops ∧ c2.early = c.early ∧
        c2.mst = c.mst ∧ c2.otherBad = c.otherBad := by
    intro pre hpre
    unfold hqLookup.hqFresh at hpre
    cases hc : c.cache (r, m) with
    | some a =>
      rw [hc] at hpre
      simp only [support_pure, Set.mem_singleton_iff] at hpre
      exact ⟨a, c, hpre, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      rw [hc] at hpre
      simp only [mem_support_bind_iff] at hpre
      obtain ⟨b, _, hb⟩ := hpre
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hb
        exact ⟨none, _, hb, rfl, rfl, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
        obtain ⟨g, _, hg⟩ := hb
        exact ⟨some g, _, hg, rfl, rfl, rfl, rfl, rfl⟩
  unfold hqLookup at hpre
  cases hm : c.mst m with
  | untouched => rw [hm] at hpre; exact Or.inl (hfresh pre hpre)
  | noHon => rw [hm] at hpre; exact Or.inl (hfresh pre hpre)
  | hidden x =>
    rw [hm] at hpre
    simp only [] at hpre
    split_ifs at hpre with hrx
    · simp only [support_pure, Set.mem_singleton_iff] at hpre
      exact Or.inr ⟨x, hpre, rfl⟩
    · exact Or.inl (hfresh pre hpre)
  | earlyHit x g k =>
    rw [hm] at hpre
    simp only [] at hpre
    split_ifs at hpre
    · simp only [support_pure, Set.mem_singleton_iff] at hpre
      exact Or.inl ⟨some g, c, hpre, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl (hfresh pre hpre)
  | signedFresh x g =>
    rw [hm] at hpre
    simp only [] at hpre
    split_ifs at hpre
    · simp only [support_pure, Set.mem_singleton_iff] at hpre
      exact Or.inl ⟨some g, c, hpre, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl (hfresh pre hpre)
  | signedEarly x g k =>
    rw [hm] at hpre
    simp only [] at hpre
    split_ifs at hpre
    · simp only [support_pure, Set.mem_singleton_iff] at hpre
      exact Or.inl ⟨some g, c, hpre, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl (hfresh pre hpre)

/-! ### 2. Preservation by each step -/

private theorem getElem?_append_singleton_lt {α : Type} {l : List α} {a : α} {k : Nat}
    (hk : k < l.length) : (l ++ [a])[k]? = l[k]? := List.getElem?_append_left hk

private theorem lt_of_getElem?_some {α : Type} {l : List α} {k : Nat} {a : α}
    (h : l[k]? = some a) : k < l.length := by
  by_contra hk
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem coreInv_earlyUpd {c : Core G Msg D} (h : CoreInv c) {m : Msg} {x : G} (hm : c.mst m = .hidden x)
    (g : D) : CoreInv (earlyUpd m x g c) := by
  unfold earlyUpd
  have hnotm : ∀ (k : Nat) (x' : G) (m' : Msg) (g' : D), c.early[k]? = some (x', m', g') → m' ≠ m := by
    intro k x' m' g' he hmm
    subst hmm
    rcases h.hmst k x' m' g' he with h1 | h1 <;> rw [hm] at h1 <;> cases h1
  refine ⟨?_, ?_, ?_⟩
  · intro g' hg'
    rcases h.hsd g' hg' with hb | ⟨k, x', m', he, hm'⟩
    · left; exact hb
    · right
      have hne := hnotm k x' m' g' he
      refine ⟨k, x', m', ?_, ?_⟩
      · simp only []; rw [getElem?_append_singleton_lt (lt_of_getElem?_some he)]; exact he
      · simp only [Function.update_of_ne hne]; exact hm'
  · intro k x' m' g' he
    simp only [] at he ⊢
    by_cases hk : k < c.early.length
    · rw [getElem?_append_singleton_lt hk] at he
      have hne := hnotm k x' m' g' he
      simp only [Function.update_of_ne hne]
      exact h.hmst k x' m' g' he
    · have hkeq : k = c.early.length := by
        have := lt_of_getElem?_some he
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst hkeq
      rw [List.getElem?_append_right (le_refl _)] at he
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      left; simp
  · intro m' x' g' k hm'
    simp only [] at hm' ⊢
    by_cases hmm : m' = m
    · subst hmm
      simp only [Function.update_self] at hm'
      rcases hm' with hm' | hm' <;> cases hm'
      rw [List.getElem?_append_right (le_refl _)]
      simp
    · simp only [Function.update_of_ne hmm] at hm'
      have he := h.hrev m' x' g' k hm'
      rw [getElem?_append_singleton_lt (lt_of_getElem?_some he)]
      exact he

theorem coreInv_freshUpd {c : Core G Msg D} (h : CoreInv c) {m : Msg} {x : G} (hm : c.mst m = .hidden x)
    (g : D) : CoreInv (freshUpd m x g c) := by
  unfold freshUpd
  have hnotm : ∀ (k : Nat) (x' : G) (m' : Msg) (g' : D), c.early[k]? = some (x', m', g') → m' ≠ m := by
    intro k x' m' g' he hmm
    subst hmm
    rcases h.hmst k x' m' g' he with h1 | h1 <;> rw [hm] at h1 <;> cases h1
  refine ⟨?_, ?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · left; exact List.mem_cons_self
    · rcases h.hsd g' hg' with hb | ⟨k, x', m', he, hm'⟩
      · left; exact List.mem_cons_of_mem _ hb
      · right
        refine ⟨k, x', m', he, ?_⟩
        simp only [Function.update_of_ne (hnotm k x' m' g' he)]; exact hm'
  · intro k x' m' g' he
    simp only [Function.update_of_ne (hnotm k x' m' g' he)]
    exact h.hmst k x' m' g' he
  · intro m' x' g' k hm'
    by_cases hmm : m' = m
    · subst hmm
      simp only [Function.update_self] at hm'
      rcases hm' with hm' | hm' <;> cases hm'
    · simp only [Function.update_of_ne hmm] at hm'
      exact h.hrev m' x' g' k hm'

theorem coreInv_signLookup {c : Core G Msg D} (h : CoreInv c) (m : Msg) :
    CoreInv (signLookup m c).core ∧
      ∀ x c2, signLookup m c = .fresh x c2 → c2 = c ∧ c.mst m = .hidden x := by
  unfold signLookup
  cases hm : c.mst m with
  | untouched => exact ⟨h, fun _ _ h' => by cases h'⟩
  | noHon => exact ⟨h, fun _ _ h' => by cases h'⟩
  | hidden x =>
    refine ⟨h, fun x' c2 h' => ?_⟩
    cases h'; exact ⟨rfl, rfl⟩
  | signedFresh x g => exact ⟨h, fun _ _ h' => by cases h'⟩
  | signedEarly x g k => exact ⟨h, fun _ _ h' => by cases h'⟩
  | earlyHit x g k =>
    refine ⟨?_, fun _ _ h' => by cases h'⟩
    simp only [SgPre.core]
    have hek := h.hrev m x g k (Or.inl hm)
    refine ⟨?_, ?_, ?_⟩
    · intro g' hg'
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · right; exact ⟨k, x, m, hek, by simp⟩
      · rcases h.hsd g' hg' with hb | ⟨j, x', m', he, hm'⟩
        · left; exact hb
        · right
          refine ⟨j, x', m', he, ?_⟩
          have hne : m' ≠ m := by
            intro hmm; subst hmm; rw [hm] at hm'; cases hm'
          simp only [Function.update_of_ne hne]; exact hm'
    · intro j x' m' g' he
      by_cases hmm : m' = m
      · subst hmm
        rcases h.hmst j x' m' g' he with h1 | h1 <;> rw [hm] at h1 <;> cases h1
        right; simp
      · simp only [Function.update_of_ne hmm]
        exact h.hmst j x' m' g' he
    · intro m' x' g' j hm'
      by_cases hmm : m' = m
      · subst hmm
        simp only [Function.update_self] at hm'
        rcases hm' with hm' | hm' <;> cases hm'
        exact hek
      · simp only [Function.update_of_ne hmm] at hm'
        exact h.hrev m' x' g' j hm'

/-- `hqStep` preserves `Inv` (for any signing budget). -/
theorem inv_hqStep (P : Prm G D) (r : G) (m : Msg) {base0 early0 : List D} {srem : Nat}
    {s : St G Msg D} (h : Inv base0 early0 srem s) :
    ∀ p ∈ support (hqStep P r m s), Inv base0 early0 srem p.2 := by
  intro p hp
  unfold hqStep hqPre at hp
  simp only [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hfin⟩ := hp
  obtain ⟨c1, hc1, hpre1⟩ := hpre
  have hI1 : CoreInv c1 := coreInv_touch P m h.core c1 hc1
  obtain ⟨hsd1, hbp1, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, hsd2, hbp2, hearly2, hmst2, _⟩ |
      ⟨x, rfl, hmx⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    refine ⟨?_, ?_, h.hsrem, ?_, ?_⟩
    · exact coreInv_of_agree hI1 hsd2 hbp2 hearly2 (fun m' _ => by rw [hmst2])
        (fun m' _ => by rw [hmst2]; left; assumption)
    · simp only []; rw [hbp2, hbp1]; exact h.hbase
    · simp only []; rw [hearly2, hearly1]; exact h.hrest
    · intro k x m' g he; simp only [] at he; rw [hearly2, hearly1] at he; exact h.hval k x m' g he
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, hq, rfl⟩ := hfin
    refine ⟨coreInv_earlyUpd hI1 hmx q.1, ?_, h.hsrem, ?_, ?_⟩
    · simp only [earlyUpd]; rw [hbp1]; exact h.hbase
    · -- the early rest advances by one
      simp only [earlyUpd, List.length_append, List.length_singleton]
      rw [hearly1]
      have hr := h.hrest
      cases he : s.eRest with
      | nil =>
        rw [he] at hq
        simp only [popOr, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
        obtain ⟨g, _, rfl⟩ := hq
        rw [he] at hr
        simp only []
        rw [← List.drop_drop, ← hr]; rfl
      | cons g0 rest =>
        rw [he] at hq
        simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
        subst hq
        rw [he] at hr
        simp only []
        rw [← List.drop_drop, ← hr]; rfl
    · intro k x' m' g' he hk
      simp only [earlyUpd] at he
      by_cases hkl : k < c1.early.length
      · rw [getElem?_append_singleton_lt hkl, hearly1] at he
        exact h.hval k x' m' g' he hk
      · have hkeq : k = c1.early.length := by
          have := lt_of_getElem?_some he
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hkeq
        rw [List.getElem?_append_right (le_refl _)] at he
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨_, _, rfl⟩ := he
        have hr := h.hrest
        have hlen1 : c1.early.length = s.core.early.length := by rw [hearly1]
        cases he' : s.eRest with
        | nil =>
          rw [he', eq_comm, List.drop_eq_nil_iff] at hr
          omega
        | cons g0 rest =>
          rw [he'] at hq
          simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
          subst hq
          rw [he'] at hr
          have := congrArg List.head? hr
          simp only [List.head?_cons, List.head?_drop] at this
          rw [hlen1]
          exact this.symm

/-- `signStep` preserves `Inv`, spending one unit of the signing budget. -/
theorem inv_signStep (P : Prm G D) (m : Msg) {base0 early0 : List D} {srem : Nat}
    {s : St G Msg D} (h : Inv base0 early0 (srem + 1) s) :
    ∀ p ∈ support (signStep P m s), Inv base0 early0 srem p.2 := by
  intro p hp
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pre, ⟨c1, hc1, rfl⟩, hfin⟩ := hp
  have hI1 : CoreInv c1 := coreInv_touch P m h.core c1 hc1
  obtain ⟨hsd1, hbp1, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  obtain ⟨hIs, hfresh⟩ := coreInv_signLookup hI1 m
  cases hsl : signLookup m c1 with
  | fin a c2 =>
    rw [hsl] at hfin hIs
    simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    -- `fin` results only change `mst`/`sd`
    have hpart : c2.basePops = c1.basePops ∧ c2.early = c1.early := by
      unfold signLookup at hsl
      cases hm : c1.mst m <;> rw [hm] at hsl <;> cases hsl <;> exact ⟨rfl, rfl⟩
    refine ⟨hIs, ?_, by have := h.hsrem; simp only []; omega, ?_, ?_⟩
    · simp only []; rw [hpart.1, hbp1]; exact h.hbase
    · simp only []; rw [hpart.2, hearly1]; exact h.hrest
    · intro k x m' g he; simp only [] at he; rw [hpart.2, hearly1] at he; exact h.hval k x m' g he
  | fresh x c2 =>
    rw [hsl] at hfin
    obtain ⟨rfl, hmx⟩ := hfresh x c2 hsl
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, hq, rfl⟩ := hfin
    have hlen := h.hsrem
    cases hb : s.bRest with
    | nil => rw [hb] at hlen; simp at hlen
    | cons g0 rest =>
      rw [hb] at hq hlen
      simp only [popOr, support_pure, Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨coreInv_freshUpd hI1 hmx g0, ?_, ?_, ?_, ?_⟩
      · simp only [freshUpd, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hbp1, ← hb]; exact h.hbase
      · simp only [List.length_cons] at hlen; simp only []; omega
      · simp only [freshUpd]; rw [hearly1]; exact h.hrest
      · intro k x' m' g he; simp only [freshUpd] at he; rw [hearly1] at he; exact h.hval k x' m' g he

theorem inv_otherStep (P : Prm G D) {base0 early0 : List D} {srem : Nat} {s : St G Msg D}
    (h : Inv base0 early0 srem s) : ∀ s' ∈ support (otherStep P s), Inv base0 early0 srem s' := by
  intro s' hs'
  unfold otherStep at hs'
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs'
  obtain ⟨b, _, rfl⟩ := hs'
  exact ⟨⟨h.core.hsd, h.core.hmst, h.core.hrev⟩, h.hbase, h.hsrem, h.hrest, h.hval⟩

/-- `Inv` holds (for some remaining signing budget) at every reachable end state. -/
theorem run_inv (P : Prm G D) (base0 early0 : List D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D), Inv base0 early0 srem s →
      ∀ s' ∈ support (run P adv rem srem s), ∃ srem', Inv base0 early0 srem' s' := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s h s' hs'
    simp only [run, support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; exact ⟨srem, h⟩
  | hq r m k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨p, hp, hs'⟩ := hs'
      exact ih p.1 rem srem p.2 (inv_hqStep P r m h p hp) s' hs'
  | sign m k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      cases srem with
      | zero =>
        simp only [run, support_pure, Set.mem_singleton_iff] at hs'
        subst hs'; exact ⟨0, h⟩
      | succ srem =>
        simp only [run, mem_support_bind_iff] at hs'
        obtain ⟨p, hp, hs'⟩ := hs'
        exact ih p.1 rem srem p.2 (inv_signStep P m h p hp) s' hs'
  | other k ih =>
    intro rem srem s h s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact ⟨srem, h⟩
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨s1, hs1, hs'⟩ := hs'
      exact ih rem srem s1 (inv_otherStep P h s1 hs1) s' hs'

/-! ### 3. The bad-event inclusion -/

/-- The tape-level price of an early hit of a message that is never signed: its digest
    `early0[k]` is covered by the rest of the cap set. Depends on the tapes only. -/
def Xk (covered : List D → D → Prop) (base0 early0 : List D) (k : Nat) : Prop :=
  ∃ g, early0[k]? = some g ∧ covered ((base0 ++ early0).eraseIdx (base0.length + k)) g

private theorem mem_eraseIdx_of_getElem? {α : Type} {l : List α} {i j : Nat} {a : α}
    (hi : l[i]? = some a) (hne : i ≠ j) : a ∈ l.eraseIdx j :=
  List.mem_eraseIdx_iff_getElem?.mpr ⟨i, hne, hi⟩

/-- **Inclusion.** Without early overflow, a detached bad event is an `other` hit, a tag3 answer
    covered by the cap set `base0 ++ early0`, or an unsigned early hit with `Xk`. -/
theorem detBad_imp (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {base0 early0 : List D} {srem : Nat} {s : St G Msg D} (hI : Inv base0 early0 srem s)
    (hK : s.core.early.length ≤ early0.length) (hbad : detBad covered s.core) :
    s.core.otherBad = true ∨ (∃ e ∈ s.core.tag3, covered (base0 ++ early0) e.2.2) ∨
      ∃ k, k < s.core.early.length ∧ Xk covered base0 early0 k := by
  have hbase_mem : ∀ y ∈ s.core.basePops, ∃ i, (base0 ++ early0)[i]? = some y ∧ i < base0.length := by
    intro y hy
    have hy' : y ∈ base0 := by
      rw [← hI.hbase]; exact List.mem_append_left _ (List.mem_reverse.mpr hy)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy'
    have hil : i < base0.length := lt_of_getElem?_some hi
    exact ⟨i, by rw [List.getElem?_append_left hil]; exact hi, hil⟩
  have hearly_mem : ∀ j x m g, s.core.early[j]? = some (x, m, g) →
      (base0 ++ early0)[base0.length + j]? = some g := by
    intro j x m g he
    have hj : j < early0.length := lt_of_lt_of_le (lt_of_getElem?_some he) hK
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hI.hval j x m g he hj
  have hsd_cap : ∀ y ∈ s.core.sd, y ∈ base0 ++ early0 := by
    intro y hy
    rcases hI.core.hsd y hy with hb | ⟨j, x, m, he, _⟩
    · obtain ⟨i, hi, _⟩ := hbase_mem y hb
      exact List.mem_of_getElem? hi
    · exact List.mem_of_getElem? (hearly_mem j x m y he)
  rcases hbad with hob | ⟨e, he, hnh, hcov⟩
  · left; exact hob
  · unfold advSeen at he
    rcases List.mem_append.mp he with ht | hel
    · right; left; exact ⟨e, ht, hmono _ _ _ hsd_cap hcov⟩
    · right; right
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hel
      obtain ⟨x, m, g⟩ := e
      simp only [] at hnh hcov
      have hmk := hI.core.hmst k x m g hk
      have hearlyK : s.core.mst m = .earlyHit x g k := by
        rcases hmk with h1 | h1
        · exact h1
        · exact absurd ⟨k, Or.inl h1⟩ hnh
      refine ⟨k, lt_of_getElem?_some hk, g, ?_, ?_⟩
      · exact hI.hval k x m g hk (lt_of_lt_of_le (lt_of_getElem?_some hk) hK)
      · apply hmono _ _ _ _ hcov
        intro y hy
        rcases hI.core.hsd y hy with hb | ⟨j, x', m', he', hm'⟩
        · obtain ⟨i, hi, hil⟩ := hbase_mem y hb
          exact mem_eraseIdx_of_getElem? hi (by omega)
        · have hjk : j ≠ k := by
            intro hjk; subst hjk
            rw [hk] at he'
            simp only [Option.some.injEq, Prod.mk.injEq] at he'
            obtain ⟨rfl, rfl, rfl⟩ := he'
            rw [hearlyK] at hm'; cases hm'
          exact mem_eraseIdx_of_getElem? (hearly_mem j x' m' y he') (by omega)

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
