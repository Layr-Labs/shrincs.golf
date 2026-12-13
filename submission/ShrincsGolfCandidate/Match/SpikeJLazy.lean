import ShrincsGolfCandidate.Match.SpikeJGame
import ShrincsGolfCandidate.S2795.Infra

/-!
# Step-J spike, part 2: the answer table, eager = lazy (`SpikeJLazy.lean`)

A player `LAdv` with two kinds of steps: `call q hit g k` asks the answer table at the point `q`; `node` is any other
step with its own law (a digest draw from the tape, a coin, a known answer). `eager t` answers the calls from a fixed
table `t` (as the projection does today, with `t ← tableDraw D` drawn in the environment); `lazy` draws each answer
uniformly at the call. If the player never asks the same point twice on a path (`Fresh`: repeated points must be
answered from the player's own memo as `node (pure y)`), then the table average of the eager game IS the lazy game
(`eager_lazy`). Then Lemma S applies to the eager average (`eager_lemmaS`).
-/

namespace ShrincsGolfCandidate.SpikeJ

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

variable {Qry : Type} [Fintype Qry] [DecidableEq Qry] [SampleableType (Qry → BitVec 256)]

/-- Players with table calls. -/
inductive LAdv (Qry : Type) : Type 1 where
  | done : LAdv Qry
  | call (q : Qry) (hit : BitVec 256 → Bool) (g : ℝ≥0∞) (k : BitVec 256 → LAdv Qry) : LAdv Qry
  | node {β : Type} (μ : ProbComp β) (hit : β → Bool) (g : ℝ≥0∞) (k : β → LAdv Qry) : LAdv Qry

/-- Calls answered by the table `t`. -/
def eager (t : Qry → BitVec 256) : LAdv Qry → SAdv
  | .done => .done
  | .call q hit g k => .node (pure (t q)) hit g fun y => eager t (k y)
  | .node μ hit g k => .node μ hit g fun b => eager t (k b)

/-- Calls answered by a fresh uniform draw. -/
noncomputable def lazy : LAdv Qry → SAdv
  | .done => .done
  | .call _ hit g k => .node ($ᵗ BitVec 256) hit g fun y => lazy (k y)
  | .node μ hit g k => .node μ hit g fun b => lazy (k b)

/-- No point is asked twice on a path, nor any point of `S`. -/
def Fresh : Finset Qry → LAdv Qry → Prop
  | _, .done => True
  | S, .call q _ _ k => q ∉ S ∧ ∀ y, Fresh (insert q S) (k y)
  | S, .node _ _ _ k => ∀ b, Fresh S (k b)

/-- The eager tree reads the table only at its call points. -/
theorem eager_congr : ∀ (A : LAdv Qry) (S : Finset Qry), Fresh S A → ∀ t t' : Qry → BitVec 256, (∀ x, x ∉ S → t x = t' x) →
    eager t A = eager t' A := by
  intro A
  induction A with
  | done => intros; rfl
  | call q hit g k ih =>
    intro S hA t t' h
    simp only [eager]
    rw [h q hA.1]
    congr 1; funext y
    exact ih y (insert q S) (hA.2 y) t t' fun x hx => h x fun hs => hx (Finset.mem_insert_of_mem hs)
  | node μ hit g k ih =>
    intro S hA t t' h
    simp only [eager]
    congr 1; funext b
    exact ih b S (hA b) t t' h

/-- **Eager = lazy.** -/
theorem eager_lazy : ∀ (A : LAdv Qry) (S : Finset Qry), Fresh S A → ∀ (n : ℕ) (F : Bool × ℝ≥0∞ → ℝ≥0∞),
    expectedValue ($ᵗ (Qry → BitVec 256)) (fun t => expectedValue (play (eager t A) n) F) = expectedValue (play (lazy A) n) F := by
  intro A
  induction A with
  | done =>
    intro S _ n F
    simp only [eager, lazy]
    rw [ev_play_stop _ n (.inl rfl)]
    exact Bgs4.Ext2899.R97.ev_const _ _
  | call q hit g k ih =>
    intro S hA n F
    cases n with
    | zero =>
      simp only [eager, lazy]
      simp only [ev_play_stop _ 0 (.inr rfl)]
      exact Bgs4.Ext2899.R97.ev_const _ _
    | succ n =>
      simp only [eager, lazy, ev_play_node, expectedValue_pure]
      -- Φ u t: the rest of the game after the answer `u`, on the table `t`
      set Φ : BitVec 256 → (Qry → BitVec 256) → ℝ≥0∞ := fun u t =>
        expectedValue (play (eager t (k u)) n) fun r => F (hit u || r.1, g + r.2) with hΦ
      change expectedValue ($ᵗ (Qry → BitVec 256)) (fun t => Φ (t q) t) = _
      have hab := Bgs4.Ext2899.R97.ev_congr_S
        (S2795.Budgets.absorb (D := Qry) q (fun t => (pure (Φ (t q) t) : ProbComp ℝ≥0∞))) id
      simp only [expectedValue_bind, expectedValue_pure, id, Function.update_self] at hab
      rw [← hab]
      congr 1; funext u
      have e : ∀ t : Qry → BitVec 256, Φ u (Function.update t q u) = Φ u t := fun t => by
        simp only [hΦ]
        rw [eager_congr (k u) (insert q S) (hA.2 u) (Function.update t q u) t fun x hx => ?_]
        exact Function.update_of_ne (fun e => hx (by rw [e]; exact Finset.mem_insert_self q S)) _ _
      simp only [e]
      exact ih u (insert q S) (hA.2 u) n _
  | node μ hit g k ih =>
    intro S hA n F
    cases n with
    | zero =>
      simp only [eager, lazy]
      simp only [ev_play_stop _ 0 (.inr rfl)]
      exact Bgs4.Ext2899.R97.ev_const _ _
    | succ n =>
      simp only [eager, lazy, ev_play_node]
      rw [Bgs4.Ext2899.R97.ev_swap]
      congr 1; funext b
      exact ih b S (hA b) n _

/-- **Lemma S on the eager projection**, through the lazy game. -/
theorem eager_lemmaS (gs h : ℝ≥0∞) (hgs : gs ≠ ⊤) (hh : h ≠ ⊤) (A : LAdv Qry) (hF : Fresh ∅ A) (hG : Good gs h (lazy A)) (n : ℕ) :
    expectedValue ($ᵗ (Qry → BitVec 256)) (fun t => expectedValue (play (eager t A) n) J) + (1 - h) ^ n ≤ gs * n + 1 := by
  rw [eager_lazy A ∅ hF n J]; exact lemmaS gs h hgs hh _ hG n

theorem eager_unionS (M : ℝ≥0∞) (A : LAdv Qry) (hF : Fresh ∅ A) (hG : GoodU M (lazy A)) (n : ℕ) :
    expectedValue ($ᵗ (Qry → BitVec 256)) (fun t => expectedValue (play (eager t A) n) J) ≤ M * n := by
  rw [eager_lazy A ∅ hF n J]; exact unionS M _ hG n

end ShrincsGolfCandidate.SpikeJ
