import ShrincsGolfCandidate.Match.J3Game

namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open SpikeJ (play ev_play_node ev_play_stop)
open scoped ENNReal

variable {G Msg D Qry : Type} [DecidableEq Qry]

def Fresh : Finset Qry → AdvY G Msg D Qry → Prop
  | _, .done => True
  | S, .hq _ _ k => ∀ a, Fresh S (k a)
  | S, .sign _ k => ∀ a, Fresh S (k a)
  | S, .other k => Fresh S k
  | S, .call q _ _ k => q ∉ S ∧ ∀ y, Fresh (insert q S) (k y)

def Inside (domain : Finset Qry) : AdvY G Msg D Qry → Prop
  | .done => True
  | .hq _ _ k => ∀ a, Inside domain (k a)
  | .sign _ k => ∀ a, Inside domain (k a)
  | .other k => Inside domain k
  | .call q _ _ k => q ∈ domain ∧ ∀ y, Inside domain (k y)

variable [DecidableEq G] [DecidableEq Msg]
variable (P : Prm G D) (flag : St G Msg D → St G Msg D → Bool)

noncomputable abbrev eagerTree (t : Qry → BitVec 256) := tree P flag (fun q => pure (t q))

theorem eager_congr (A : AdvY G Msg D Qry) : ∀ S, Fresh S A →
    ∀ t t' : Qry → BitVec 256, (∀ x ∉ S, t x = t' x) →
    ∀ l s, eagerTree P flag t A l s = eagerTree P flag t' A l s := by
  induction A with
  | done => intros; rfl
  | hq r m k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree]; congr 1; funext p
    exact ih _ S (h _) t t' eq l p.2
  | sign m k ih =>
    intro S h t t' eq l s
    cases l with
    | zero => rfl
    | succ l =>
      simp only [eagerTree, tree]; congr 1; funext p
      exact ih _ S (h _) t t' eq l p.2
  | other k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree]; congr 1; funext s'
    exact ih S h t t' eq l s'
  | call q hit g k ih =>
    intro S h t t' eq l s
    simp only [eagerTree, tree, eq q h.1]; congr 1; funext p
    exact ih _ _ (h.2 _) t t' (fun x hx => eq x fun hs => hx (Finset.mem_insert_of_mem hs)) l p.2

/-- The extension is unrestricted off the footprint. -/
theorem eager_lazy (domain : Finset Qry) [SampleableType (domain → BitVec 256)]
    (ext : (domain → BitVec 256) → Qry → BitVec 256)
    (hin : ∀ t (q : domain), ext t q = t q)
    (hout : ∀ t t' q, q ∉ domain → ext t q = ext t' q)
    (A : AdvY G Msg D Qry) : ∀ S, Fresh S A → Inside domain A →
    ∀ l s n (F : Bool × ℝ≥0∞ → ℝ≥0∞),
      expectedValue ($ᵗ (domain → BitVec 256)) (fun t =>
        expectedValue (play (eagerTree P flag (ext t) A l s) n) F) =
      expectedValue (play (lazyTree P flag A l s) n) F := by
  induction A with
  | done =>
    intros; simp only [eagerTree, lazyTree, tree, play, expectedValue_pure, ev_const]
  | hq r m k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      simp only [eagerTree, lazyTree, tree, ev_play_node]
      rw [ev_swap]; congr 1; funext p
      exact ih _ S (hf _) (hd _) l p.2 n _
  | sign m k ih =>
    intro S hf hd l s n F
    cases l with
    | zero => simp only [eagerTree, lazyTree, tree, play, expectedValue_pure, ev_const]
    | succ l =>
      cases n with
      | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
      | succ n =>
        simp only [eagerTree, lazyTree, tree, ev_play_node]
        rw [ev_swap]; congr 1; funext p
        exact ih _ S (hf _) (hd _) l p.2 n _
  | other k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      simp only [eagerTree, lazyTree, tree, ev_play_node]
      rw [ev_swap]; congr 1; funext s'
      exact ih S hf hd l s' n _
  | call q hit g k ih =>
    intro S hf hd l s n F
    cases n with
    | zero => simp only [ev_play_stop _ 0 (.inr rfl), ev_const]
    | succ n =>
      let point : domain := ⟨q, hd.1⟩
      simp only [eagerTree, lazyTree, tree, ev_play_node, callStep, expectedValue_bind, expectedValue_pure]
      let V := fun y (t : domain → BitVec 256) => expectedValue (otherStep P s) fun s' =>
        expectedValue (play (eagerTree P flag (ext t) (k y) l s') n) fun r => F (hit y || r.1, g + r.2)
      change expectedValue _ (fun t => V (ext t q) t) = _
      have atPoint : ∀ t, ext t q = t point := fun t => hin t point
      simp only [atPoint]
      have absorb := ev_congr_S (S2795.Budgets.absorb point
        (fun t => (pure (V (t point) t) : ProbComp ℝ≥0∞))) id
      simp only [expectedValue_bind, expectedValue_pure, id, Function.update_self] at absorb
      rw [← absorb]
      congr 1; funext y
      have forget : ∀ t, V y (Function.update t point y) = V y t := by
        intro t; unfold V; congr 1; funext s'
        rw [eager_congr P flag (k y) _ (hf.2 y) (ext (Function.update t point y)) (ext t) ?_ l s']
        intro x hx
        by_cases dx : x ∈ domain
        · have atX : ∀ u, ext u x = u ⟨x, dx⟩ := fun u => hin u ⟨x, dx⟩
          rw [atX, atX]
          exact Function.update_of_ne (fun eq => hx (Finset.mem_insert.2 (.inl (congrArg Subtype.val eq)))) _ _
        · exact hout _ _ x dx
      simp only [forget, V]
      rw [ev_swap]; congr 1; funext s'
      exact ih y _ (hf.2 y) (hd.2 y) l s' n _

end ShrincsGolfCandidate.J3
