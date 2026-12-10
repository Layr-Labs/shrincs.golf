import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyChernoff2899

/-!
# EXT-10 · O1: the early-hit tail, re-derived from tape-averaged quantities (`EarlyTailBridge2899.lean`)

## Why EXT-3's `EarlyTailHyp` cannot be the interface

`R97.EarlyTailHyp P adv Q L N π` asks for `Pr[k < K | run (initSt b e)] ≤ π k` for **every fixed** pair
of tapes `(b, e)`. With `e` fixed, the digest of an early hit is `e[k]`. A fresh accepted answer instead
carries an independent `dist` draw, so the adversary learns at once whether a query was the honest
point. EXT-2's `GTree` adversary learns this only when it signs, which closes the message. So the per-tape
statement is about a stronger adversary, and EXT-2's theorem does not imply it. Exact counterexample
(`py/o1_leak_counterexample.py`): `G = ℤ/2`, `p = 1`, `D = Bool`, `Q = 2`, `e = [1, 1]`.
Per tape, `E[K] = 9/8`, while EXT-2 bounds every `GTree` adversary by `E[K] ≤ (2 − p)Q/|G| = 1`.
Averaged over `e`, the same adversary gets exactly `1`. No `π` with `Σ π ≤ (2 − p)Q/|G|`, such as the
Poisson((2 − p)Q/|G|) tail, can satisfy `EarlyTailHyp` for it.

## What replaces it

EXT-3 needs the per-tape tail in two places:
* `Bv` (`K > N`): only the **averaged** probability is needed. The stream law `detGame_eq_blind` turns it
  into `Pr[N < K | detGame]`.
* `Cv` (an unsigned early digest `e[k]` covered by the rest of the cap set): `run_early_take` shows that
  `{k < K}` does not read `e[k]`. So the indicator can be replaced by the coverage density `cov` of the
  tape (`ev_fK_XkT_le`). Then `Σ_{k<N} Pr[k<K]·cov ≤ E[K·cov] ≤ s·E[K²] + s⁻¹·E[cov²]` (AM–GM,
  `mul_le_amgm`). `E[K²]` is again an average over the detached game.

Both averaged quantities follow from **one** hypothesis on the detached game (`detGame`, both streams
empty, every digest a fresh draw):
`DetFMHyp P adv Q L q := ∀ j, E_detGame[C(K, j)] ≤ C(Q, j)·q^j`. This is exactly EXT-2's
`AdaptiveEarlyHitBound` interface, with `q = (2 − p)/|G|` (`n = 1`, `L = univ`). In `detGame` the digests
are independent of the honest points, so it is the setting of EXT-2's mixture argument. What remains to
transport `adaptiveEarlyHitBound_game` here is the lazy-to-eager projection of `R97.run` onto a `GTree`
(report §O1).

The second-moment hypothesis `Cov2Hyp` (`E[cov²]` at load `L + N`) is the same kind of certificate as
RHO-B's `ρ` (`Var(C) ≤ ρ·μ̂²`), evaluated at the capped load, like `MaxFormHyp`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Plumbing (EXT-3's private helpers, re-proved) -/

theorem probEvent_bind_eq_ev' {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (q : β → Prop) : Pr[q | mx >>= my] = expectedValue mx (fun x => Pr[q | my x]) := by
  rw [probEvent_bind_eq_tsum]; rfl

theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p
  · rw [ind_of h, if_pos h]
  · rw [ind_of_not h, if_neg h]

theorem probEvent_eq_ev_ind {α : Type} (mx : ProbComp α) (q : α → Prop) :
    Pr[q | mx] = expectedValue mx (fun x => ind (q x)) := by
  classical
  rw [← expectedValue_ite_one]
  exact congrArg _ (funext fun x => (ind_eq_ite (q x)).symm)

theorem probEvent_le_ev_ind' {α : Type} (mx : ProbComp α) (q : α → Prop) (f : α → ℝ≥0∞)
    (h : ∀ x ∈ support mx, q x → 1 ≤ f x) : Pr[q | mx] ≤ expectedValue mx f := by
  rw [probEvent_eq_ev_ind]
  apply expectedValue_mono_of_support
  intro x hx
  by_cases hq : q x
  · rw [ind_of hq]; exact h x hx hq
  · rw [ind_of_not hq]; exact bot_le

theorem one_le_sum_of_mem' {α : Type} {l : List α} {f : α → ℝ≥0∞} {a : α}
    (ha : a ∈ l) (h1 : 1 ≤ f a) : 1 ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1.trans le_self_add
    · exact (ih ha).trans le_add_self

theorem expectedValue_finset_sum' {α : Type} (mx : ProbComp α) (s : Finset Nat)
    (f : Nat → α → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, expectedValue mx (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold expectedValue; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expectedValue_add, ih]

theorem probEvent_exists_range_le' {α : Type} (mx : ProbComp α) (q : Nat → α → Prop) :
    ∀ N, Pr[fun x => ∃ k, k < N ∧ q k x | mx] ≤ ∑ k ∈ Finset.range N, Pr[q k | mx] := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero]
    rw [probEvent_eq_zero_iff]; intro x _ ⟨k, hk, _⟩; omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    calc Pr[fun x => ∃ k, k < N + 1 ∧ q k x | mx]
        ≤ Pr[fun x => (∃ k, k < N ∧ q k x) ∨ q N x | mx] := by
          apply probEvent_mono; intro x _ ⟨k, hk, hq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Or.inl ⟨k, hk, hq⟩
          · exact Or.inr hq
      _ ≤ _ := (probEvent_or_le _ _ _).trans (add_le_add ih le_rfl)

/-- `E_b E_e [F (b ++ e)] = E_t [F t]` (EXT-3's `hcat`). -/
theorem ev_cat (P : Prm G D) (L N : Nat) (F : List D → ℝ≥0∞) :
    expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F (b ++ e))) =
      expectedValue (sampleList P.dist (L + N)) F := by
  have h1 : expectedValue (sampleList P.dist L >>= fun b => sampleList P.dist N >>= fun e => pure (b ++ e)) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F (b ++ e))) := by
    simp only [expectedValue_bind, expectedValue_pure]
  rw [← h1]
  exact ev_congr_S (sampleList_append P.dist L N) F

/-- Two-variable functions of the tapes, read on the concatenation. -/
theorem ev_cat2 (P : Prm G D) (L N : Nat) (F : List D → List D → ℝ≥0∞) :
    expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      expectedValue (sampleList P.dist (L + N)) (fun t => F (t.take L) (t.drop L)) := by
  rw [← ev_cat P L N (fun t => F (t.take L) (t.drop L))]
  apply expectedValue_congr_of_support; intro b hb
  apply expectedValue_congr_of_support; intro e _
  have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
  rw [List.take_left' hbl, List.drop_left' hbl]

/-- AM–GM in `ℝ≥0∞` without square roots: `x·y ≤ s·x² + s⁻¹·y²`. -/
theorem mul_le_amgm (x y s : ℝ≥0∞) (hs0 : s ≠ 0) (hst : s ≠ ⊤) : x * y ≤ s * x ^ 2 + s⁻¹ * y ^ 2 := by
  rcases le_total y (s * x) with h | h
  · calc x * y ≤ x * (s * x) := mul_le_mul' le_rfl h
      _ = s * x ^ 2 := by ring
      _ ≤ _ := le_self_add
  · have hx : x ≤ s⁻¹ * y := by
      calc x = s⁻¹ * (s * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hs0 hst, one_mul]
        _ ≤ s⁻¹ * y := mul_le_mul' le_rfl h
    calc x * y ≤ s⁻¹ * y * y := mul_le_mul' hx le_rfl
      _ = s⁻¹ * y ^ 2 := by ring
      _ ≤ _ := le_add_self

theorem sum_ind_lt_eq (N K : ℕ) : ∑ k ∈ Finset.range N, ind (k < K) = ((min N K : ℕ) : ℝ≥0∞) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : N < K
    · rw [ind_of h, Nat.min_eq_left (by omega : N ≤ K), Nat.min_eq_left (by omega : N + 1 ≤ K)]
      push_cast; ring
    · rw [ind_of_not h, add_zero, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- `Σ_{k<N} Pr[k < K] ≤ E[K]`. -/
theorem sum_fK_le (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) (b e : List D) :
    ∑ k ∈ Finset.range N, fK P adv Q L k b e ≤
      expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) := by
  unfold fK
  simp_rw [probEvent_eq_ev_ind]
  rw [← expectedValue_finset_sum']
  apply expectedValue_mono; intro s
  rw [sum_ind_lt_eq]
  exact_mod_cast Nat.min_le_right _ _

/-! ### 2. The restructured main bound -/

/-- **`detGame_bad_le_avg`.** Same per-query max-form budget as EXT-3's `detGame_bad_le`, but every
    early-hit quantity is an average over the detached game. No per-tape tail is used:
    `Pr[detBad] ≤ Q·E_t[max(c, Ycov t)] + Pr[N < K] + θ·E[K²] + θ⁻¹·E_t[cov(t)²]` for every `0 < θ < ∞`. -/
theorem detGame_bad_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    Pr[detBad covered | detGame P adv Q L] ≤
      (Q : ℝ≥0∞) * expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  classical
  have hJ := detGame_eq_blind P adv Q L N
  -- every detGame quantity is an average over the tapes of a run quantity
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := by
    intro q
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b
    rw [expectedValue_bind]
    apply congrArg; funext e
    rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s
    rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := by
    intro F
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b
    rw [expectedValue_bind]
    apply congrArg; funext e
    rw [expectedValue_bind]
    apply congrArg; funext s
    rw [expectedValue_pure]
  rw [hPr (detBad covered), hPr (fun c => N < c.early.length), hEv]
  -- the per-tape decomposition
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) +
      Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => detBad covered s.core | run P adv Q L (initSt b e)] ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    let A : St G Msg D → Prop := fun s =>
      s.core.otherBad = true ∨ ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s => ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), detBad covered s.core →
        (A s ∨ Bv s) ∨ Cv s := by
      intro s hs hbad
      obtain ⟨srem', hI⟩ := run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
      by_cases hK : s.core.early.length ≤ e.length
      · rcases detBad_imp covered hmono hI hK hbad with h1 | h1 | ⟨k, hk, hX⟩
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h1))
        · refine Or.inr ⟨k, by omega, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
      · exact Or.inl (Or.inr (by simp only [Bv]; omega))
    calc Pr[fun s => detBad covered s.core | run P adv Q L (initSt b e)]
        ≤ Pr[fun s => (A s ∨ Bv s) ∨ Cv s | run P adv Q L (initSt b e)] := probEvent_mono hincl
      _ ≤ (Pr[A | run P adv Q L (initSt b e)] + Pr[Bv | run P adv Q L (initSt b e)]) +
            Pr[Cv | run P adv Q L (initSt b e)] :=
          (probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)
      _ ≤ F b e := by
          apply add_le_add (add_le_add ?_ le_rfl) ?_
          · calc Pr[A | run P adv Q L (initSt b e)]
                ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => phi covered (b ++ e) s.core) := by
                  apply probEvent_le_ev_ind'
                  intro s _ hA
                  unfold phi
                  rcases hA with h1 | ⟨e', he', hc⟩
                  · rw [ind_of h1]; exact le_self_add
                  · exact (one_le_sum_of_mem' (f := fun x : G × Msg × D => ind (covered (b ++ e) x.2.2)) he'
                      (by simp only [ind_of hc, le_refl])).trans le_add_self
              _ ≤ phi covered (b ++ e) (initSt b e : St G Msg D).core +
                    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) :=
                  run_phi_le covered (b ++ e) P cc hoth adv Q L (initSt b e)
              _ = (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) := by
                  simp [phi, initSt, emptyCore, ind_of_not]
          · calc Pr[Cv | run P adv Q L (initSt b e)]
                ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
                    run P adv Q L (initSt b e)] :=
                  probEvent_exists_range_le' _
                    (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
              _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
                  apply Finset.sum_le_sum; intro k _
                  by_cases hX : XkT covered L (b ++ e) k
                  · rw [ind_of hX, mul_one]
                    exact probEvent_mono fun s _ h => h.1
                  · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
                    intro s _ h; exact hX h.2
  -- average the per-tape bound
  have hstep : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => detBad covered s.core | run P adv Q L (initSt b e)])) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) := by
    apply expectedValue_mono_of_support; intro b hb
    exact expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  -- split the three terms
  have hsplit : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      (Q : ℝ≥0∞) * expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) +
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (sampleList P.dist N) (fun e => F b e) =
        expectedValue (sampleList P.dist N) (fun e => (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e))) +
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (sampleList P.dist N) (fun e =>
          ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)) := by
      intro b
      rw [← expectedValue_add, ← expectedValue_add]
    simp_rw [e1]
    rw [expectedValue_add, expectedValue_add]
    congr 1
    congr 1
    · rw [ev_cat P L N (fun t => (Q : ℝ≥0∞) * max cc (Ycov P covered t)), ev_const_mul]
    · simp_rw [expectedValue_finset_sum']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e * ind (XkT covered L (b ++ e) k))]
      apply expectedValue_congr_of_support; intro t _
      rw [List.take_append_drop]
  rw [hsplit]
  -- the unsigned early-hit term
  have hC : ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) ≤
      θ * expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2))) +
      θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2) := by
    calc ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k))
        ≤ ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
          apply Finset.sum_le_sum; intro k hk
          exact ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
      _ = expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
            (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
          rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
            ← expectedValue_finset_sum']
          apply expectedValue_congr_of_support; intro t _
          rw [Finset.sum_mul, List.take_append_drop]
      _ ≤ expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
            θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
              θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
          apply expectedValue_mono; intro b
          apply expectedValue_mono; intro e
          calc (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)
              ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) *
                  cov P covered (b ++ e) := mul_le_mul' (sum_fK_le P adv Q L N b e) le_rfl
            _ = expectedValue (run P adv Q L (initSt b e))
                  (fun s => (s.core.early.length : ℝ≥0∞) * cov P covered (b ++ e)) :=
                (expectedValue_mul_const _ _ _).symm
            _ ≤ expectedValue (run P adv Q L (initSt b e))
                  (fun s => θ * (s.core.early.length : ℝ≥0∞) ^ 2 + θ⁻¹ * cov P covered (b ++ e) ^ 2) :=
                expectedValue_mono _ fun x => mul_le_amgm _ _ θ hθ0 hθt
            _ = _ := by rw [expectedValue_add, ev_const_mul, ev_const]
      _ = _ := by
          rw [show (fun b => expectedValue (sampleList P.dist N) (fun e =>
                θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                  θ⁻¹ * cov P covered (b ++ e) ^ 2)) =
              (fun b => θ * expectedValue (sampleList P.dist N) (fun e =>
                expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2)) +
                θ⁻¹ * expectedValue (sampleList P.dist N) (fun e => cov P covered (b ++ e) ^ 2)) by
              funext b; rw [expectedValue_add, ev_const_mul, ev_const_mul]]
          rw [expectedValue_add, ev_const_mul, ev_const_mul,
            ev_cat P L N (fun t => cov P covered t ^ 2)]
  exact add_le_add le_rfl hC

/-! ### 3. Interfaces and the final theorem -/

/-- **The O1 interface.** EXT-2's `AdaptiveEarlyHitBound` for the early-hit count of the detached game
    (both streams empty, every digest fresh): `E[C(K, j)] ≤ C(Q, j)·q^j` for every `j`. -/
def DetFMHyp (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) (q : ℝ≥0∞) : Prop :=
  FMHyp (detGame P adv Q L) (fun c => c.early.length) Q q

/-- Second moment of the coverage density of one fresh digest at the capped load `L + N`
    (`cov = Ycov / p`). This is RHO's certificate shape, `E[C²] = Var(C) + μ̂²`. -/
def Cov2Hyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (m₂ : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2) ≤ m₂

/-- **`ideal_secure_maxform_r97_avg`** (abstract per-point `H_msg` game, cap `N = 2^31 + 2^20`).
    Assumes EXT-1's `MaxFormHyp`, the detached-game factorial moments `DetFMHyp` at rate `q` with
    `Q·q ≤ 2^31`, and the coverage second moment `Cov2Hyp`. Then for every `0 < θ < ∞`:
    `Pr[detBad] ≤ Q·B + e^-255 + s·(Q·q + (Q·q)²) + θ⁻¹·m₂`. -/
theorem ideal_secure_maxform_r97_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L : Nat) {cc B q m₂ : ℝ≥0∞}
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (hMF : MaxFormHyp P covered L (2 ^ 34 + 2 ^ 22) cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34)
    (hC2 : Cov2Hyp P covered L (2 ^ 34 + 2 ^ 22) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    Pr[detBad covered | detGame P adv Q L] ≤
      (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) := by
  refine (detGame_bad_le_avg P covered hmono adv Q L (2 ^ 34 + 2 ^ 22) cc hoth θ hθ0 hθt).trans ?_
  refine add_le_add (add_le_add (mul_le_mul' le_rfl hMF) (tail_cap_le hFM hq hQq))
    (add_le_add (mul_le_mul' le_rfl (ev_sq_le_of_FM hFM)) (mul_le_mul' le_rfl hC2))

/-- Final arithmetic glue (O5): once the right-hand side is at most `Q / 2^bits`. -/
theorem ideal_secure_maxform_r97_avg_target (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L bits : Nat) {cc B q m₂ : ℝ≥0∞}
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (hMF : MaxFormHyp P covered L (2 ^ 34 + 2 ^ 22) cc B)
    (hFM : DetFMHyp P adv Q L q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34)
    (hC2 : Cov2Hyp P covered L (2 ^ 34 + 2 ^ 22) m₂)
    (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (harith : (Q : ℝ≥0∞) * B + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + θ⁻¹ * m₂) ≤ (Q : ℝ≥0∞) / 2 ^ bits) :
    Pr[detBad covered | detGame P adv Q L] ≤ (Q : ℝ≥0∞) / 2 ^ bits :=
  (ideal_secure_maxform_r97_avg P covered hmono adv Q L hoth hMF hFM hq hQq hC2 θ hθ0 hθt).trans harith

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
