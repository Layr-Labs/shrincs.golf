-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p
  · rw [ind_of h, if_pos h]
  · rw [ind_of_not h, if_neg h]

theorem probEvent_eq_ev_ind {α : Type} (mx : ProbComp α) (q : α → Prop) :
    Pr[q | mx] = expectedValue mx (fun x => ind (q x)) := by
  classical
  rw [← expectedValue_ite_one]
  exact congrArg _ (funext fun x => (ind_eq_ite (q x)).symm)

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

/-! ### 2. The restructured main bound -/

/-! ### 3. Interfaces and the final theorem -/

/-- **The O1 interface.** EXT-2's `AdaptiveEarlyHitBound` for the early-hit count of the detached game
    (both streams empty, every digest fresh): `E[C(K, j)] ≤ C(Q, j)·q^j` for every `j`. -/
def DetFMHyp (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) (q : ℝ≥0∞) : Prop :=
  FMHyp (detGame P adv Q L) (fun c => c.early.length) Q q

/-- Second moment of the coverage density of one fresh digest at the capped load `L + N`
    (`cov = Ycov / p`). This is RHO's certificate shape, `E[C²] = Var(C) + μ̂²`. -/
def Cov2Hyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (m₂ : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2) ≤ m₂

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
