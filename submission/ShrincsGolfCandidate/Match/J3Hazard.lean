import ShrincsGolfCandidate.Match.J3Game

namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open scoped ENNReal

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- At most one tag is prepended. In particular an early pop cannot create a tag. -/
theorem hq_tags (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D)
    (p : Option D × St G Msg D) (hp : p ∈ support (hqStep P r m s)) :
    p.2.core.otherBad = s.core.otherBad ∧
    (p.2.core.tag3 = s.core.tag3 ∨ ∃ g, p.2.core.tag3 = (r,m,g) :: s.core.tag3) := by
  let shape (c : Core G Msg D) := c.otherBad = s.core.otherBad ∧
    (c.tag3 = s.core.tag3 ∨ ∃ g, c.tag3 = (r,m,g) :: s.core.tag3)
  change shape p.2.core
  unfold hqStep hqPre at hp
  obtain ⟨pre,hpre,hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  obtain ⟨c,hc,hl⟩ := (mem_support_bind_iff _ _ _).1 hpre
  obtain ⟨_,_,ht,_,hb,_⟩ := touch_support P m s.core c hc
  have same : shape c := ⟨hb,.inl ht⟩
  have fresh (x) (hx : x ∈ support (hqLookup.hqFresh P r m c)) : shape x.core := by
    unfold hqLookup.hqFresh at hx
    split at hx
    · simp only [support_pure,Set.mem_singleton_iff] at hx
      subst x; exact same
    · obtain ⟨b,_,h⟩ := (mem_support_bind_iff _ _ _).1 hx
      cases b with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,support_pure,Set.mem_singleton_iff] at h
        subst x; exact same
      | true =>
        simp only [↓reduceIte,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
        obtain ⟨g,_,rfl⟩ := h
        exact ⟨hb,.inr ⟨g,congrArg _ ht⟩⟩
  have hshape : shape pre.core := by
    unfold hqLookup at hl
    cases hm : c.mst m <;> rw [hm] at hl <;> dsimp only at hl <;>
      first | exact fresh pre hl | split at hl
    all_goals first | exact fresh pre hl |
      (simp only [support_pure,Set.mem_singleton_iff] at hl; subst pre; exact same)
  cases pre with
  | fin a c' =>
    simp only [support_pure,Set.mem_singleton_iff] at hp
    subst p; exact hshape
  | early x c' =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
    obtain ⟨v,_,rfl⟩ := hp; exact hshape

def NewTag (covered : List D → D → Prop) (C : List D) (s s' : St G Msg D) : Prop :=
  ∃ e, s'.core.tag3 = e :: s.core.tag3 ∧ covered C e.2.2

open Classical in
noncomputable def tagFlag (covered : List D → D → Prop) (C : List D) (s s' : St G Msg D) :=
  decide (NewTag covered C s s')

/-- Conditional on the entire current state and fixed cap, the fresh covered-tag hazard. -/
theorem hq_hazard (P : Prm G D) (covered : List D → D → Prop) (C : List D)
    (r : G) (m : Msg) (s : St G Msg D) :
    Pr[fun p => tagFlag covered C s p.2 = true | hqStep P r m s] ≤ Ycov P covered C := by
  classical
  let V : Core G Msg D → ℝ≥0∞ := phi covered C
  have finite : V s.core ≠ ⊤ := by
    unfold V phi
    apply ENNReal.add_ne_top.mpr
    refine ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _), ?_⟩
    induction s.core.tag3 with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,ENNReal.add_ne_top]
      exact ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _),ih⟩
  apply ENNReal.le_of_add_le_add_left finite
  rw [← ev_const (hqStep P r m s) (V s.core), SpikeJ.pr_eq_ev, ← expectedValue_add, ev_const]
  refine (expectedValue_mono_of_support (h := fun p => V p.2.core) ?_).trans (hqStep_phi_le covered C P r m s)
  intro p hp
  obtain ⟨hb,ht | ⟨g,ht⟩⟩ := hq_tags P r m s p hp
  · have hn : ¬ NewTag covered C s p.2 := by
      rintro ⟨e,he,_⟩
      rw [ht] at he; have := congrArg List.length he; simp at this
    simp [V,phi,tagFlag,hn,hb,ht]
  · have iff : NewTag covered C s p.2 ↔ covered C g := by
      constructor
      · rintro ⟨e,he,cov⟩; rw [ht] at he; cases List.cons.inj he |>.1; exact cov
      · exact fun h => ⟨_,ht,h⟩
    change phi covered C s.core + (if tagFlag covered C s p.2 then 1 else 0) ≤ phi covered C p.2.core
    simp only [phi,hb,ht,List.map_cons,List.sum_cons,tagFlag,decide_eq_true_eq,iff]
    have h : (if covered C g then (1 : ℝ≥0∞) else 0) = ind (covered C g) := rfl
    rw [h, ← add_assoc, add_right_comm, add_assoc]

end ShrincsGolfCandidate.J3
