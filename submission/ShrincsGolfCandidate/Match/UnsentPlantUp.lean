-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Unsent4

/-! The first-read keys of distinct trees are disjoint, including guard
reads and offers. Physical reads within one tree may repeat. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red.Unsent4

/-- Different leaves have different trees below. -/
theorem sub_injA {w w' : WotsLeaf} (h : w.sub = w'.sub) : w = w' := by
  unfold WotsLeaf.sub at h
  obtain ⟨⟨l, hl⟩, t, f⟩ := w
  obtain ⟨⟨l', hl'⟩, t', f'⟩ := w'
  dsimp only at h
  obtain ⟨rfl, hb⟩ : l = l' ∧ WotsLeaf.below ⟨⟨l, hl⟩, t, f⟩ = WotsLeaf.below ⟨⟨l', hl'⟩, t', f'⟩ := by
    by_cases h0 : l = 0 <;> by_cases h0' : l' = 0
    · rw [dif_pos h0, dif_pos h0'] at h
      injection h with e
      exact ⟨h0.trans h0'.symm, Fin.mk.inj e⟩
    · rw [dif_pos h0, dif_neg h0'] at h; cases h
    · rw [dif_neg h0, dif_pos h0'] at h; cases h
    · rw [dif_neg h0, dif_neg h0'] at h
      injection h with e1 e2
      obtain rfl : l = l' := by have := Fin.mk.inj e1; omega
      exact ⟨rfl, Fin.mk.inj (eq_of_heq e2)⟩
  have b1 := lt_of_lt_of_le f.isLt (htN_le_pow l hl)
  have b2 := lt_of_lt_of_le f'.isLt (htN_le_pow l hl)
  unfold WotsLeaf.below at hb
  dsimp only at hb b1 b2
  have e3 := congrArg (· % 2 ^ htHeight l) hb
  have e4 := congrArg (· / 2 ^ htHeight l) hb
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at e3
  simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2, Nat.zero_add] at e4
  rw [Fin.ext e3, Fin.ext e4]
/-- Specialization to higher layers. -/
theorem sub_inj {w w' : WotsLeaf} (_h0 : w.l.val ≠ 0) (_h0' : w'.l.val ≠ 0) (h : w.sub = w'.sub) : w = w' := sub_injA h

theorem up_some {t : STree} {w : WotsLeaf} (h : t.up = some w) : w.sub = t := by
  unfold STree.up at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  exact hx.choose_spec
theorem sub_up (w : WotsLeaf) : w.sub.up = some w := by
  have hx : ∃ w' : WotsLeaf, w'.sub = w.sub := ⟨w, rfl⟩
  unfold STree.up
  rw [dif_pos hx, sub_injA hx.choose_spec]
/-- Specialization to higher layers. -/
theorem up_sub {w : WotsLeaf} (_h0 : w.l.val ≠ 0) : w.sub.up = some w := sub_up w
/-- The top tree takes its first pair, as before. -/
theorem up_top : topTree.up = none := by
  by_contra h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  have h1 := up_some hw
  unfold WotsLeaf.sub topTree at h1
  by_cases h0 : w.l.val = 0
  · rw [dif_pos h0] at h1; cases h1
  rw [dif_neg h0] at h1
  injection h1 with e1 e2
  have e := congrArg Fin.val e1
  change w.l.val - 1 = 3 at e
  have := w.l.isLt
  omega
/-- The parent of the few-time top is its layer-zero leaf. -/
theorem up_fts (pos : PosN) : (STree.fts pos).up = some (ftsLeaf pos) := by
  rw [← ftsLeaf_sub]; exact sub_up _

open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries)
open ShrincsGolfCandidate.S2795.Wire (queryTag)
open ShrincsGolfCandidate.S2769.BudU (TQ FQ not_TQ_FQ)

theorem inside_inj {t t' : STree} {q : Query} (h : Inside t q) (h' : Inside t' q) : t = t' := by
  cases t with
  | fts p =>
    cases t' with
    | fts p' => exact congrArg STree.fts (Fin.ext (h.2.symm.trans h'.2))
    | ht l tree => exact False.elim (not_TQ_FQ l.isLt h' h)
  | ht l tree =>
    cases t' with
    | fts p => exact False.elim (not_TQ_FQ l.isLt h h')
    | ht l' tree' =>
      have el : l = l' := by
        apply Fin.ext
        rcases h.1 with h | h <;> rcases h'.1 with h' | h' <;> omega
      subst l'
      exact congrArg (STree.ht l) (Fin.ext (h.2.symm.trans h'.2))

theorem belongs_inj {t t' : STree} {q : Query} (h : Belongs t q) (h' : Belongs t' q) : t = t' := by
  rcases h with h | ⟨w,a,b,hu,rfl⟩
  · rcases h' with h' | ⟨u,x,y,_,rfl⟩
    · exact inside_inj h h'
    · exact absurd ((msg_tag u x y).symm.trans (tag h)) (by decide)
  · rcases h' with h' | ⟨u,x,y,hv,e⟩
    · exact absurd ((msg_tag w a b).symm.trans (tag h')) (by decide)
    obtain rfl := (msgQ_inj e).1
    exact (up_some hu).symm.trans (up_some hv)

namespace Memo

theorem domain {α : Type} {P : Query → Prop} (fixed : Fixed) (f : Nat → Raw)
    {p : OracleComp HashSpec α} (hp : OnlyQueries P p)
    (ks : List Query) (hc : ∀ q ∈ ks, P q) : ∀ q ∈ (run fixed f p ks).keys, P q := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact hc
  | query_bind q g ih =>
    change P q ∧ ∀ u, OnlyQueries P (g u) at hp
    erw [query]
    refine ih _ (hp.2 _) _ ?_
    intro r hr
    unfold insert at hr
    split at hr
    · exact hc _ hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hc _ hr
    · obtain rfl := List.mem_singleton.1 hr; exact hp.1

theorem on_domain {α : Type} {P : Query → Prop} {fixed fixed' : Fixed} {f : Nat → Raw}
    {p : OracleComp HashSpec α} (hp : OnlyQueries P p) (e : ∀ q, P q → fixed q = fixed' q)
    (ks : List Query) : run fixed f p ks = run fixed' f p ks := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q g ih =>
    change P q ∧ ∀ u, OnlyQueries P (g u) at hp
    erw [query, query]
    dsimp only [answer, insert]
    rw [e q hp.1, ih _ (hp.2 _)]

end Memo

section
variable {v v' : CircuitVals} {f f' : TimeN → BitVec 256} {t t' : STree}

theorem callsOf_some {w : WotsLeaf} (h : t.up = some w) :
    callsOf v f t = callsU (skipOK w.l.val) v (stream f) w := by
  unfold callsOf treeRun treeProg; rw [h]; rfl

theorem callsOf_none (h : t.up = none) : callsOf v f t = srchCalls v f t := by
  unfold callsOf treeRun treeProg; rw [h]; rfl

theorem pairA_some {w : WotsLeaf} (h : t.up = some w) :
    pairA v f t = pairU (skipOK w.l.val) v (stream f) w := by
  unfold pairA treeRun treeProg; rw [h]; rfl

theorem pairA_none (h : t.up = none) : pairA v f t = pairOf v f t := by
  unfold pairA treeRun treeProg; rw [h]; rfl

theorem callsOf_ok {q : Query} (h : q ∈ callsOf v f t) : Belongs t q :=
  Memo.domain (fixedLeaf v) (stream f) (program v t) [] (by simp) _ h

theorem callsOf_tree {q : Query} (h : q ∈ callsOf v f t) (h' : q ∈ callsOf v' f' t') : t = t' :=
  belongs_inj (callsOf_ok h) (callsOf_ok h')

end
end ShrincsGolfCandidate.S2769.Red
