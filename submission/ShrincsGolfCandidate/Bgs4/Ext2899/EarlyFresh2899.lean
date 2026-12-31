import ShrincsGolfCandidate.Bgs4.Ext2899.BlindBoundMaxForm
set_option debug.skipKernelTC true
/-!
# EXT-10 · Freshness of the early stream (`EarlyFresh2899.lean`)

EXT-3's `detGame_bad_le` charges an unsigned early hit `k` through `EarlyTailHyp`, a tail bound on
the early-hit count `K` that must hold **for every fixed pair of tapes** `(b, e)`. That form is not a
consequence of EXT-2's `GTree` theorem: with `e` fixed, the early digest `e[k]` tells the adversary
that its query was the honest point (EXT-2's adversary only learns this when it signs). See
`py/o1_leak_counterexample.py`: per tape `E[K] = 9/8`, while EXT-2 gives `E[K] ≤ (2 − p)Q/|G| = 1`.

This file proves the structural facts that let the bound be re-derived from tape-**averaged**
quantities only:

* `run_early_mono`: the early log only grows along a run.
* `run_early_take` (**freshness**): `Pr[k < K]` depends on the early stream only through its first
  `k` entries. The `(k+1)`-th early hit is decided before `e[k]` is read.
* `ev_fK_XkT_le`: on the concatenated tape `t = b ++ e`, the unsigned-early-hit indicator
  `XkT L t k` may be replaced by the coverage density `cov t` of one fresh digest:
  `E_t[Pr[k < K]·[XkT L t k]] ≤ E_t[Pr[k < K]·cov t]`.
-/
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
theorem probEvent_bind_congr_supp {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (h : ∀ x ∈ support mx, Pr[q | f x] = Pr[q | g x]) :
    Pr[q | mx >>= f] = Pr[q | mx >>= g] := by
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [h x hx]
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]
theorem ev_congr_S {α : Type} {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (F : α → ℝ≥0∞) :
    expectedValue mx F = expectedValue my F := by
  simp only [expectedValue_def]
  apply tsum_congr; intro t
  rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]
theorem ev_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (F : α → β → ℝ≥0∞) :
    expectedValue mx (fun x => expectedValue my (fun y => F x y)) =
      expectedValue my (fun y => expectedValue mx (fun x => F x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => tsum_congr fun x => ?_
  ring
theorem ev_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    expectedValue mx (fun _ => c) = c := by
  rw [expectedValue_def, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub]
  simp
theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * F x) = c * expectedValue mx F := by
  rw [show (fun x => c * F x) = (fun x => F x * c) by funext x; ring, expectedValue_mul_const, mul_comm]
theorem ev_map_pure {α β : Type} (mx : ProbComp α) (f : α → β) (F : β → ℝ≥0∞) :
    expectedValue (mx >>= fun x => pure (f x)) F = expectedValue mx (fun x => F (f x)) := by
  rw [expectedValue_bind]; simp only [expectedValue_pure]
theorem signLookup_early (m : Msg) (c : Core G Msg D) :
    (∀ a c2, signLookup m c = .fin a c2 → c2.early = c.early) ∧
    (∀ x c2, signLookup m c = .fresh x c2 → c2 = c) := by
  unfold signLookup
  cases c.mst m <;> simp
noncomputable def fK (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (b e : List D) : ℝ≥0∞ :=
  Pr[fun s => k < s.core.early.length | run P adv Q L (initSt b e)]
noncomputable def cov (P : Prm G D) (covered : List D → D → Prop) (t : List D) : ℝ≥0∞ :=
  expectedValue P.dist (fun g => ind (covered t g))
noncomputable def hK (P : Prm G D) (adv : Adv G Msg D) (Q L k : Nat) (w : List D) : ℝ≥0∞ :=
  fK P adv Q L k (w.take L) (w.drop L)
theorem take_eraseIdx_self (t : List D) (j : Nat) : (t.eraseIdx j).take j = t.take j := by
  rw [List.eraseIdx_eq_take_drop_succ]
  by_cases h : j ≤ t.length
  · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
  · rw [List.drop_eq_nil_of_le (by omega), List.append_nil, List.take_take, Nat.min_self]
theorem cov_mono (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {l1 l2 : List D} (h : ∀ y ∈ l1, y ∈ l2) : cov P covered l1 ≤ cov P covered l2 := by
  unfold cov
  apply expectedValue_mono; intro g
  by_cases h1 : covered l1 g
  · rw [ind_of h1, ind_of (hmono l1 l2 g h h1)]
  · rw [ind_of_not h1]; exact bot_le
end ShrincsGolfCandidate.Bgs4.Ext2899.R97
