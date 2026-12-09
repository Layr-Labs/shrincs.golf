import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.Match.Machine.SrBatch

/-! # Tree search, second phase: the lazy phase leaves different index pairs, on every path

`Pd` is the part of the start state of the second phase that `LazyAt` and `Even` do not say. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2795.Machine.Base

/-- In every node the entries and the waiting pairs have different index pairs, all found before the half-step that comes next. -/
def Pd : Tr → PSt → Prop
  | .tip _, .tip _ => True
  | .join _ n tl tr, .join es l r s q => MoreI n l.es.length r.es.length es s q ∧ Pd tl l ∧ Pd tr r
  | _, _ => False

theorem pd_init : ∀ t, Pd t (PSt.init t)
  | .tip _ => trivial
  | .join _ n l r => ⟨MoreI.init n _ _, pd_init l, pd_init r⟩

/-- A child that makes one more entry keeps `Pd` and does not shrink. -/
def NxD (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Pd t st → PathInv (fun y => Pd t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

/-- `Pd` of a half-built node with the entries `es`. -/
structure HD (tl tr : Tr) (n : Nat) (es : List PEnt) (h : HalfP) : Prop where
  m : MoreI n h.l.es.length h.r.es.length es h.s h.q
  l : Pd tl h.l
  r : Pd tr h.r

theorem fill_pd {b n : Nat} {tl tr : Tr} {es : List PEnt} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxD tl nl) (hr : NxD tr nr) : ∀ (f : Nat) (h : HalfP), HD tl tr n es h →
    PathInv (fun y => HD tl tr n es y.2) (fillP b nl nr f h)
  | 0, _, w => w
  | f + 1, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono hy.2 le_rfl
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, hy.1, w.r⟩
      · exact ⟨m, hy.1, w.r⟩
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono le_rfl hy.2
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, w.l, hy.1⟩
      · exact ⟨m, w.l, hy.1⟩

theorem next_pd (c : Ctx) : ∀ (t : Tr) (k i : Nat), NxD t (nextP c t k i)
  | .tip r, k, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · exact PathInv.bind (P := fun _ => True) (fun _ => trivial) fun e _ => ⟨trivial, by simp [PSt.es]⟩
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_pd (next_pd c tl _ _) (next_pd c tr _ _) _ ⟨l, r, s, q⟩ ⟨w.1, w.2.1, w.2.2⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      split
      · rename_i p q' hq
        refine PathInv.bind (P := fun e : PEnt => ixs e = p) (fun a => rfl) fun e he => ?_
        exact ⟨⟨(hq ▸ hy.m).ask h he, hy.l, hy.r⟩, by simp [PSt.es]⟩
      · exact ⟨⟨hy.m, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-- **The first phase from empty lists, at the root.** -/
theorem top_pd (c : Ctx) (β n f : Nat) (tl tr : Tr) (k kl kr : Nat) :
    PathInv (fun y => Pd (.join β n tl tr) (.join [] y.2.l y.2.r y.2.s y.2.q)) (fillP β (nextP c tl k kl) (nextP c tr k kr) f ⟨PSt.init tl, PSt.init tr, 0, []⟩) :=
  PathInv.mono (fill_pd (n := n) (es := []) (next_pd c tl k kl) (next_pd c tr k kr) f _ ⟨MoreI.init _ _ _, pd_init tl, pd_init tr⟩) fun _ h => ⟨h.m, h.l, h.r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
