-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899

/-!
# Step-J spike, part 1: the joint hazard game and Lemma S (`SpikeJGame.lean`)

A game in which every step draws an answer `b` from its own law `μ` (a lazily sampled non-digest answer, a fresh
digest draw, or a pure guess), wins when `hit b`, and pays a guess price `g` into a linear account. The player picks
every step from the whole past and may go on after a win. `J = 1[win] + Σ g`.

* `lemmaS`: with `g ≤ g*`, `Pr[hit] ≤ o`, `g + o ≤ g* + h` at every step, `E[J] + (1 - h)^n ≤ g*·n + 1`.
* `unionS`: with `g + Pr[hit] ≤ M` at every step, `E[J] ≤ M·n`.
-/

namespace ShrincsGolfCandidate.SpikeJ

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

/-- A player: each node draws `b ← μ`, wins on `hit b`, pays `g`, and continues with `k b`. -/
inductive SAdv : Type 1 where
  | done : SAdv
  | node {β : Type} (μ : ProbComp β) (hit : β → Bool) (g : ℝ≥0∞) (k : β → SAdv) : SAdv

/-- The run with `n` steps left: whether it won, and the guess prices paid. -/
noncomputable def play : SAdv → ℕ → ProbComp (Bool × ℝ≥0∞)
  | .done, _ => pure (false, 0)
  | .node _ _ _ _, 0 => pure (false, 0)
  | .node μ hit g k, n + 1 => μ >>= fun b => play (k b) n >>= fun r => pure (hit b || r.1, g + r.2)

/-- `J = 1[win] + Σ g`. -/
noncomputable def J (r : Bool × ℝ≥0∞) : ℝ≥0∞ := (if r.1 then 1 else 0) + r.2

/-- The step conditions of Lemma S at every node. -/
def Good (gs h : ℝ≥0∞) : SAdv → Prop
  | .done => True
  | .node μ hit g k => g ≤ gs ∧ (∃ o, Pr[fun b => hit b = true | μ] ≤ o ∧ g + o ≤ gs + h) ∧ ∀ b, Good gs h (k b)

/-- The step condition of the union bound at every node. -/
def GoodU (M : ℝ≥0∞) : SAdv → Prop
  | .done => True
  | .node μ hit g k => g + Pr[fun b => hit b = true | μ] ≤ M ∧ ∀ b, GoodU M (k b)

section
variable {β : Type}

theorem ev_le_const (mx : ProbComp β) {f : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) : expectedValue mx f ≤ c :=
  (expectedValue_mono _ h).trans (Bgs4.Ext2899.R97.ev_const mx c).le

theorem pr_eq_ev (mx : ProbComp β) (hit : β → Bool) :
    Pr[fun b => hit b = true | mx] = expectedValue mx fun b => if hit b then 1 else 0 := by
  rw [← expectedValue_ite_one]

theorem ind_or (a c : Bool) : (if (a || c) then (1 : ℝ≥0∞) else 0) ≤ (if a then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases c <;> simp

/-- No failure: the two halves add up to one. -/
theorem pr_split (mx : ProbComp β) (hit : β → Bool) :
    (expectedValue mx fun b => if hit b then 0 else 1) + Pr[fun b => hit b = true | mx] = 1 := by
  rw [pr_eq_ev, ← expectedValue_add]
  rw [show (fun b => (if hit b then (0 : ℝ≥0∞) else 1) + if hit b then 1 else 0) = fun _ => (1 : ℝ≥0∞) from
    funext fun b => by cases hit b <;> simp]
  exact Bgs4.Ext2899.R97.ev_const mx 1
end

theorem ev_play_node {β : Type} (μ : ProbComp β) (hit : β → Bool) (g : ℝ≥0∞) (k : β → SAdv) (n : ℕ) (F : Bool × ℝ≥0∞ → ℝ≥0∞) :
    expectedValue (play (.node μ hit g k) (n + 1)) F =
      expectedValue μ fun b => expectedValue (play (k b) n) fun r => F (hit b || r.1, g + r.2) := by
  rw [play, expectedValue_bind]
  congr 1; funext b
  rw [expectedValue_bind]
  simp only [expectedValue_pure]

theorem ev_play_stop (A : SAdv) (n : ℕ) (h : A = .done ∨ n = 0) (F : Bool × ℝ≥0∞ → ℝ≥0∞) :
    expectedValue (play A n) F = F (false, 0) := by
  rcases h with rfl | rfl
  · rw [play, expectedValue_pure]
  · cases A <;> rw [play, expectedValue_pure]

/-- **Won state**: the prices still to come are at most `g*·n`. -/
theorem price_le (gs h : ℝ≥0∞) : ∀ (A : SAdv), Good gs h A → ∀ n : ℕ, expectedValue (play A n) (fun r => r.2) ≤ gs * n := by
  intro A
  induction A with
  | done => intro _ n; rw [ev_play_stop _ n (.inl rfl)]; exact bot_le
  | node μ hit g k ih =>
    intro hA n
    cases n with
    | zero => rw [ev_play_stop _ 0 (.inr rfl)]; exact bot_le
    | succ n =>
      rw [ev_play_node]
      refine ev_le_const _ fun b => ?_
      rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
      calc g + expectedValue (play (k b) n) (fun r => r.2) ≤ gs + gs * n := add_le_add hA.1 (ih b (hA.2.2 b) n)
        _ = gs * ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- The one-step inequality of Lemma S: `g + s·(1 − h) ≤ g* + q·s` for `s ≤ 1`, `q ≥ 1 − o`. -/
theorem key_step {g gs h o q s : ℝ≥0∞} (hg : g ≤ gs) (hgo : g + o ≤ gs + h) (hq : 1 ≤ q + o) (hh : h ≠ ⊤) (hs : s ≤ 1) :
    g + s * (1 - h) ≤ gs + q * s := by
  have hq' : 1 - o ≤ q := tsub_le_iff_right.2 hq
  rcases le_total o h with ho | ho
  · have : 1 - h ≤ q := (tsub_le_tsub_left ho 1).trans hq'
    calc g + s * (1 - h) ≤ gs + s * q := add_le_add hg (by gcongr)
      _ = gs + q * s := by rw [mul_comm]
  · have e1 : 1 - h ≤ q + (o - h) := (tsub_le_tsub_add_tsub (b := o)).trans (add_le_add hq' le_rfl)
    have e2 : g + (o - h) ≤ gs := by
      refine ENNReal.le_of_add_le_add_right hh ?_
      rw [add_assoc, tsub_add_cancel_of_le ho]; exact hgo
    calc g + s * (1 - h) ≤ g + (s * q + s * (o - h)) := add_le_add le_rfl ((by gcongr : s * (1 - h) ≤ s * (q + (o - h))).trans (by rw [mul_add]))
      _ ≤ g + (q * s + (o - h)) := add_le_add le_rfl (add_le_add (by rw [mul_comm]) (mul_le_of_le_one_left (by simp) hs))
      _ = (g + (o - h)) + q * s := by ring
      _ ≤ gs + q * s := add_le_add e2 le_rfl

/-- **Lemma S.** `E[1[win] + Σ g] + (1 − h)^n ≤ g*·n + 1`, i.e. `E[J] ≤ g*·n + 1 − (1 − h)^n`. -/
theorem lemmaS (gs h : ℝ≥0∞) (hgs : gs ≠ ⊤) (hh : h ≠ ⊤) :
    ∀ (A : SAdv), Good gs h A → ∀ n : ℕ, expectedValue (play A n) J + (1 - h) ^ n ≤ gs * n + 1 := by
  have hs1 : ∀ n : ℕ, (1 - h) ^ n ≤ 1 := fun n => pow_le_one₀ (by simp) tsub_le_self
  intro A
  induction A with
  | done =>
    intro _ n; rw [ev_play_stop _ n (.inl rfl)]
    simp only [J, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    exact (hs1 n).trans le_add_self
  | node μ hit g k ih =>
    intro hA n
    obtain ⟨hg, ⟨o, ho, hgo⟩, hk⟩ := hA
    cases n with
    | zero =>
      rw [ev_play_stop _ 0 (.inr rfl)]
      simp [J]
    | succ n =>
      set s := (1 - h) ^ n
      set q := expectedValue μ fun b => if hit b then (0 : ℝ≥0∞) else 1
      have hq : 1 ≤ q + o := by rw [← pr_split μ hit]; exact add_le_add le_rfl ho
      -- per answer: value + (survival if no hit) ≤ g + g*·n + 1
      have hb : ∀ b, expectedValue (play (k b) n) (fun r => J (hit b || r.1, g + r.2)) + (if hit b then 0 else 1) * s ≤
          g + (gs * n + 1) := by
        intro b
        cases hb : hit b with
        | true =>
          have e : (fun r : Bool × ℝ≥0∞ => J (true || r.1, g + r.2)) = fun r => (1 + g) + r.2 := by
            funext r; simp only [J, Bool.true_or, ↓reduceIte]; ring
          simp only [e, ↓reduceIte, zero_mul, add_zero]
          rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
          calc 1 + g + expectedValue (play (k b) n) (fun r => r.2) ≤ 1 + g + gs * n := add_le_add le_rfl (price_le gs h (k b) (hk b) n)
            _ = g + (gs * n + 1) := by ring
        | false =>
          have e : (fun r : Bool × ℝ≥0∞ => J (false || r.1, g + r.2)) = fun r => J r + g := by
            funext r; simp only [J, Bool.false_or]; ring
          simp only [e, Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
          calc expectedValue (play (k b) n) J + g + s = (expectedValue (play (k b) n) J + s) + g := by ring
            _ ≤ (gs * n + 1) + g := add_le_add (ih b (hk b) n) le_rfl
            _ = g + (gs * n + 1) := by ring
      have hA1 : expectedValue (play (.node μ hit g k) (n + 1)) J + q * s ≤ g + (gs * n + 1) := by
        rw [ev_play_node, ← expectedValue_mul_const, ← expectedValue_add]
        exact ev_le_const _ hb
      have hK := key_step hg hgo hq hh (hs1 n)
      have hgt : g ≠ ⊤ := ne_top_of_le_ne_top hgs hg
      rw [pow_succ]
      refine ENNReal.le_of_add_le_add_right hgt ?_
      calc expectedValue (play (.node μ hit g k) (n + 1)) J + s * (1 - h) + g
          = expectedValue (play (.node μ hit g k) (n + 1)) J + (g + s * (1 - h)) := by ring
        _ ≤ expectedValue (play (.node μ hit g k) (n + 1)) J + (gs + q * s) := add_le_add le_rfl hK
        _ = (expectedValue (play (.node μ hit g k) (n + 1)) J + q * s) + gs := by ring
        _ ≤ g + (gs * n + 1) + gs := add_le_add hA1 le_rfl
        _ = gs * ((n + 1 : ℕ) : ℝ≥0∞) + 1 + g := by push_cast; ring

/-- **Union form.** `E[J] ≤ M·n` when `g + Pr[hit] ≤ M` at every step. -/
theorem unionS (M : ℝ≥0∞) : ∀ (A : SAdv), GoodU M A → ∀ n : ℕ, expectedValue (play A n) J ≤ M * n := by
  intro A
  induction A with
  | done => intro _ n; rw [ev_play_stop _ n (.inl rfl)]; simp [J]
  | node μ hit g k ih =>
    intro hA n
    cases n with
    | zero => rw [ev_play_stop _ 0 (.inr rfl)]; simp [J]
    | succ n =>
      rw [ev_play_node]
      have hb : ∀ b, expectedValue (play (k b) n) (fun r => J (hit b || r.1, g + r.2)) ≤ ((if hit b then 1 else 0) + g) + M * n := by
        intro b
        have hp : ∀ r : Bool × ℝ≥0∞, J (hit b || r.1, g + r.2) ≤ ((if hit b then 1 else 0) + g) + J r := by
          intro r; unfold J
          calc (if (hit b || r.1) then (1 : ℝ≥0∞) else 0) + (g + r.2)
              ≤ ((if hit b then 1 else 0) + (if r.1 then 1 else 0)) + (g + r.2) := add_le_add (ind_or _ _) le_rfl
            _ = _ := by ring
        calc _ ≤ expectedValue (play (k b) n) (fun r => ((if hit b then 1 else 0) + g) + J r) := expectedValue_mono _ hp
          _ = ((if hit b then 1 else 0) + g) + expectedValue (play (k b) n) J := by rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
          _ ≤ _ := add_le_add le_rfl (ih b (hA.2 b) n)
      calc _ ≤ expectedValue μ (fun b => ((if hit b then 1 else 0) + g) + M * n) := expectedValue_mono _ hb
        _ = Pr[fun b => hit b = true | μ] + g + M * n := by
          rw [expectedValue_add, expectedValue_add, Bgs4.Ext2899.R97.ev_const, Bgs4.Ext2899.R97.ev_const, pr_eq_ev]
        _ ≤ M + M * n := by rw [add_comm (Pr[_ | μ]) g]; exact add_le_add hA.1 le_rfl
        _ = M * ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

end ShrincsGolfCandidate.SpikeJ
