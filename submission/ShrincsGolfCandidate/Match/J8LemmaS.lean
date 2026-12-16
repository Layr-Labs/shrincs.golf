-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SpikeJGame

/-!
# Task J8: Weighted Lemma S on `SpikeJ.SAdv` (`J8LemmaS.lean`)

Generalizes `SpikeJ.lemmaS` to carry a multiplicative state weight `M : ℝ≥0∞` (`M ≤ 1`)
along every path of a `SpikeJ.SAdv`:

  `E[1[win] + Σ g] + M * (1 - h)^n ≤ gs * n + 1`

This allows multi-step events (such as doubled-leaf `RepHit`, where a first call deposits
credit `1 - α` and a matching second call consumes it against hit probability `≤ 2 α`) to
sit cleanly inside the per-query survival hazard `1 - (1 - h)^n` instead of paying `mRep`
linearly on every query.

Also provides the four elementary one-step arithmetic lemmas (`step_zero`, `step_tiny_weight`,
`step_scaled`, `step_consume`) used by `J8RepWeight`.
-/

namespace ShrincsGolfCandidate.J8

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.SpikeJ (SAdv play J ev_play_node ev_play_stop ev_le_const key_step)
open scoped ENNReal

/-- Weighted step-condition invariant on `SpikeJ.SAdv`: carries a weight `M ≤ 1` along
each path such that every step pays `g ≤ gs` and preserves the weighted survival bound. -/
def GoodW (gs h : ℝ≥0∞) : ℝ≥0∞ → SAdv → Prop
  | M, .done => M ≤ 1
  | M, .node μ hit g k =>
      M ≤ 1 ∧ g ≤ gs ∧
      ∃ M' : _ → ℝ≥0∞,
        (∀ b, M' b ≤ 1) ∧
        (∀ s : ℝ≥0∞, s ≤ 1 →
          g + s * (M * (1 - h)) ≤ gs + s * expectedValue μ (fun b => if hit b then 0 else M' b)) ∧
        ∀ b, GoodW gs h (M' b) (k b)

/-- Won state: future prices in a `GoodW` player are at most `gs * n`. -/
theorem price_leW (gs h : ℝ≥0∞) :
    ∀ (A : SAdv) (M : ℝ≥0∞), GoodW gs h M A → ∀ n : ℕ,
      expectedValue (play A n) (fun r => r.2) ≤ gs * n := by
  intro A
  induction A with
  | done => intro M _ n; rw [ev_play_stop _ n (.inl rfl)]; exact bot_le
  | node μ hit g k ih =>
    intro M hA n
    obtain ⟨_, hg, M', _, _, hk⟩ := hA
    cases n with
    | zero => rw [ev_play_stop _ 0 (.inr rfl)]; exact bot_le
    | succ n =>
      rw [ev_play_node]
      refine ev_le_const _ fun b => ?_
      rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
      calc g + expectedValue (play (k b) n) (fun r => r.2)
          ≤ gs + gs * n := add_le_add hg (ih b (M' b) (hk b) n)
        _ = gs * ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- **Weighted Lemma S**: `E[1[win] + Σ g] + M * (1 - h)^n ≤ gs * n + 1`. -/
theorem lemmaSW (gs h : ℝ≥0∞) (hgs : gs ≠ ⊤) :
    ∀ (A : SAdv) (M : ℝ≥0∞), GoodW gs h M A → ∀ n : ℕ,
      expectedValue (play A n) J + M * (1 - h) ^ n ≤ gs * n + 1 := by
  have hs1 : ∀ n : ℕ, (1 - h) ^ n ≤ 1 := fun n => pow_le_one₀ (by simp) tsub_le_self
  intro A
  induction A with
  | done =>
    intro M hM n
    rw [ev_play_stop _ n (.inl rfl)]
    simp only [J, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    exact ((mul_le_mul' hM (hs1 n)).trans (by simp)).trans le_add_self
  | node μ hit g k ih =>
    intro M hA n
    obtain ⟨hM, hg, M', _, hstep, hk⟩ := hA
    cases n with
    | zero =>
      rw [ev_play_stop _ 0 (.inr rfl)]
      simp only [J, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, pow_zero, mul_one,
        Nat.cast_zero, mul_zero]
      exact hM
    | succ n =>
      set s := (1 - h) ^ n
      have hb : ∀ b, expectedValue (play (k b) n) (fun r => J (hit b || r.1, g + r.2)) +
          (if hit b then (0 : ℝ≥0∞) else M' b) * s ≤ g + (gs * n + 1) := by
        intro b
        cases hhb : hit b with
        | true =>
          have e : (fun r : Bool × ℝ≥0∞ => J (true || r.1, g + r.2)) = fun r => (1 + g) + r.2 := by
            funext r; simp only [J, Bool.true_or, ↓reduceIte]; ring
          simp only [e, ↓reduceIte, zero_mul, add_zero]
          rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
          calc 1 + g + expectedValue (play (k b) n) (fun r => r.2)
              ≤ 1 + g + gs * n := add_le_add le_rfl (price_leW gs h (k b) (M' b) (hk b) n)
            _ = g + (gs * n + 1) := by ring
        | false =>
          have e : (fun r : Bool × ℝ≥0∞ => J (false || r.1, g + r.2)) = fun r => J r + g := by
            funext r; simp only [J, Bool.false_or]; ring
          simp only [e, Bool.false_eq_true, ↓reduceIte]
          rw [expectedValue_add, Bgs4.Ext2899.R97.ev_const]
          calc expectedValue (play (k b) n) J + g + M' b * s
              = (expectedValue (play (k b) n) J + M' b * s) + g := by ring
            _ ≤ (gs * n + 1) + g := add_le_add (ih b (M' b) (hk b) n) le_rfl
            _ = g + (gs * n + 1) := by ring
      have hA1 : expectedValue (play (.node μ hit g k) (n + 1)) J +
          s * expectedValue μ (fun b => if hit b then 0 else M' b) ≤ g + (gs * n + 1) := by
        rw [ev_play_node, mul_comm s, ← expectedValue_mul_const, ← expectedValue_add]
        exact ev_le_const _ hb
      have hK := hstep s (hs1 n)
      have hgt : g ≠ ⊤ := ne_top_of_le_ne_top hgs hg
      rw [pow_succ]
      refine ENNReal.le_of_add_le_add_right hgt ?_
      calc expectedValue (play (.node μ hit g k) (n + 1)) J + M * (s * (1 - h)) + g
          = expectedValue (play (.node μ hit g k) (n + 1)) J + (g + s * (M * (1 - h))) := by ring
        _ ≤ expectedValue (play (.node μ hit g k) (n + 1)) J +
              (gs + s * expectedValue μ (fun b => if hit b then 0 else M' b)) :=
            add_le_add le_rfl hK
        _ = (expectedValue (play (.node μ hit g k) (n + 1)) J +
              s * expectedValue μ (fun b => if hit b then 0 else M' b)) + gs := by ring
        _ ≤ g + (gs * n + 1) + gs := add_le_add hA1 le_rfl
        _ = gs * ((n + 1 : ℕ) : ℝ≥0∞) + 1 + g := by push_cast; ring

/-- Survival form of `lemmaSW` at root weight `M = 1`. -/
theorem lemmaSW_one (gs h : ℝ≥0∞) (hgs : gs ≠ ⊤) (A : SAdv) (hG : GoodW gs h 1 A) (n : ℕ) :
    expectedValue (play A n) J ≤ gs * n + (1 - (1 - h) ^ n) := by
  have hbound := lemmaSW gs h hgs A 1 hG n
  rw [one_mul] at hbound
  have h1 : (1 - h) ^ n ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  have hfin : (1 - h) ^ n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc expectedValue (play A n) J + (1 - h) ^ n
      ≤ gs * n + 1 := hbound
    _ = gs * n + ((1 - (1 - h) ^ n) + (1 - h) ^ n) := by rw [tsub_add_cancel_of_le h1]
    _ = gs * n + (1 - (1 - h) ^ n) + (1 - h) ^ n := by rw [add_assoc]

/-! ### One-step arithmetic helpers for `GoodW` -/

/-- Step helper when `M = 0` (already struck): any `g ≤ gs` suffices. -/
theorem step_zero {g gs h E s : ℝ≥0∞} (hg : g ≤ gs) :
    g + s * (0 * (1 - h)) ≤ gs + s * E := by
  simp only [zero_mul, mul_zero, add_zero]
  exact hg.trans le_self_add

/-- Step helper when `M` is tiny enough that `g + M ≤ gs` (used when `hitMid` is large). -/
theorem step_tiny_weight {g gs h M E s : ℝ≥0∞} (hs : s ≤ 1) (hM : g + M ≤ gs) :
    g + s * (M * (1 - h)) ≤ gs + s * E := by
  have h1 : s * (M * (1 - h)) ≤ M := by
    calc s * (M * (1 - h)) ≤ 1 * (M * 1) :=
          mul_le_mul' hs (mul_le_mul' le_rfl tsub_le_self)
      _ = M := by simp
  exact (add_le_add le_rfl h1).trans (hM.trans le_self_add)

/-- Scaled `SpikeJ.key_step`: whenever `M ≤ E + o * M`, `g ≤ gs`, `g + o ≤ gs + h`, and `M, s ≤ 1`,
we have `g + s * (M * (1 - h)) ≤ gs + s * E`. Covers ordinary queries, `hq` queries,
non-pending doubled-leaf second calls, and low-`hitMid` doubled-leaf first calls. -/
theorem step_scaled {g gs h o M E s : ℝ≥0∞} (hM : M ≤ 1) (hs : s ≤ 1) (hh : h ≠ ⊤)
    (hg : g ≤ gs) (hgo : g + o ≤ gs + h) (hE : M ≤ E + o * M) :
    g + s * (M * (1 - h)) ≤ gs + s * E := by
  rcases eq_or_ne M 0 with rfl | hM0
  · exact step_zero hg
  have hMt : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM
  set q := E / M
  have hqM : q * M = E := ENNReal.div_mul_cancel hM0 hMt
  have hq : 1 ≤ q + o := by
    calc (1 : ℝ≥0∞) = M / M := (ENNReal.div_self hM0 hMt).symm
      _ ≤ (E + o * M) / M := ENNReal.div_le_div_right hE M
      _ = ((q + o) * M) / M := by rw [add_mul, hqM]
      _ = q + o := ENNReal.mul_div_cancel_right hM0 hMt
  have hsM : s * M ≤ 1 := (mul_le_mul' hs hM).trans (by simp)
  have hk := key_step hg hgo hq hh hsM
  calc g + s * (M * (1 - h))
      = g + (s * M) * (1 - h) := by ring
    _ ≤ gs + q * (s * M) := hk
    _ = gs + s * (q * M) := by ring
    _ = gs + s * E := by rw [hqM]

/-- Consumption step helper (pending doubled-leaf second call): when `M = (1 - α) * M'`,
`M' ≤ 1`, `Pr[¬ hit] = q` satisfies `1 ≤ q + 2 * α` and `q * M' ≤ E`, and
`g + α ≤ gs + (1 - α) * h`, then `g + s * (((1 - α) * M') * (1 - h)) ≤ gs + s * E`. -/
theorem step_consume {g gs h α M' q E s : ℝ≥0∞} (hα : α ≤ 1) (hM' : M' ≤ 1) (hs : s ≤ 1)
    (hg : g ≤ gs) (hga : g + α ≤ gs + (1 - α) * h) (hq : 1 ≤ q + 2 * α) (hE : q * M' ≤ E) :
    g + s * (((1 - α) * M') * (1 - h)) ≤ gs + s * E := by
  set s' := s * M'
  have hs' : s' ≤ 1 := (mul_le_mul' hs hM').trans (by simp)
  suffices hmain : g + s' * ((1 - α) * (1 - h)) ≤ gs + s' * q by
    calc g + s * (((1 - α) * M') * (1 - h))
        = g + s' * ((1 - α) * (1 - h)) := by simp only [s']; ring
      _ ≤ gs + s' * q := hmain
      _ = gs + s * (q * M') := by simp only [s']; ring
      _ ≤ gs + s * E := add_le_add le_rfl (mul_le_mul' le_rfl hE)
  rcases le_total 1 h with hh1 | hh1
  · rw [tsub_eq_zero_of_le hh1, mul_zero, mul_zero, add_zero]
    exact hg.trans le_self_add
  rcases le_total ((1 - α) * (1 - h)) q with hle | hle
  · exact add_le_add hg (mul_le_mul' le_rfl hle)
  · set d := (1 - α) * (1 - h) - q
    have hd_add : q + d = (1 - α) * (1 - h) := add_tsub_cancel_of_le hle
    have hαt : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hα
    have h1α : 1 - α ≤ q + α := by
      refine ENNReal.le_of_add_le_add_right hαt ?_
      rw [tsub_add_cancel_of_le hα]
      calc (1 : ℝ≥0∞) ≤ q + 2 * α := hq
        _ = q + α + α := by rw [two_mul, add_assoc]
    have hsum : (1 - α) * (1 - h) + (1 - α) * h = 1 - α := by
      rw [← mul_add, tsub_add_cancel_of_le hh1, mul_one]
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hle.trans ((mul_le_mul' tsub_le_self tsub_le_self).trans (by simp)))
    have hht : (1 - α) * h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((mul_le_mul' tsub_le_self hh1).trans (by simp))
    have hgd : g + d ≤ gs := by
      refine ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.2 ⟨hqt, hht⟩) ?_
      calc g + d + (q + (1 - α) * h)
          = g + (q + d) + (1 - α) * h := by ring
        _ = g + ((1 - α) * (1 - h) + (1 - α) * h) := by rw [hd_add, add_assoc]
        _ = g + (1 - α) := by rw [hsum]
        _ ≤ g + (q + α) := add_le_add le_rfl h1α
        _ = (g + α) + q := by ring
        _ ≤ (gs + (1 - α) * h) + q := add_le_add hga le_rfl
        _ = gs + (q + (1 - α) * h) := by ring
    calc g + s' * ((1 - α) * (1 - h))
        = g + s' * (q + d) := by rw [hd_add]
      _ = g + (s' * q + s' * d) := by rw [mul_add]
      _ ≤ g + (s' * q + d) := add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hs'))
      _ = (g + d) + s' * q := by ring
      _ ≤ gs + s' * q := add_le_add hgd le_rfl

/-- Derives the consumption budget `g + α ≤ gs + (1 - α) * h` from `g + α + α * c ≤ c`
and `c ≤ gs + h`, valid for arbitrary `h : ℝ≥0∞` (even `h > c`). -/
theorem consume_room_of_cE {g gs h α c : ℝ≥0∞} (hα : α ≤ 1) (hc_fin : c ≠ ⊤)
    (hroom : g + α + α * c ≤ c) (hch : c ≤ gs + h) :
    g + α ≤ gs + (1 - α) * h := by
  have h1 : (1 - α) * c ≤ gs + (1 - α) * h := by
    calc (1 - α) * c ≤ (1 - α) * (gs + h) := mul_le_mul' le_rfl hch
      _ = (1 - α) * gs + (1 - α) * h := mul_add _ _ _
      _ ≤ gs + (1 - α) * h := add_le_add (mul_le_of_le_one_left' tsub_le_self) le_rfl
  have h2 : (1 - α) * c + α * c = c := by
    rw [← add_mul, tsub_add_cancel_of_le hα, one_mul]
  have hαc_fin : α * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hα) hc_fin
  refine ENNReal.le_of_add_le_add_right hαc_fin ?_
  calc g + α + α * c ≤ c := hroom
    _ = (1 - α) * c + α * c := h2.symm
    _ ≤ gs + (1 - α) * h + α * c := add_le_add h1 le_rfl

end ShrincsGolfCandidate.J8
