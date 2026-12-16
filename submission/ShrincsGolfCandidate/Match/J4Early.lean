-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J3Bill

/-! Early exceptions for an arbitrary distribution satisfying the key and failure laws. -/
namespace ShrincsGolfCandidate.J4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Budgets (extend tableDraw)
open J3 (EarlyException)
open scoped BigOperators ENNReal

section GenericEarly

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- For any R97 adversary `adv`, the tape-averaged probability of `EarlyException` in `run`
is bounded by the detached-game overflow tail plus the AM-GM early-hit / coverage-second-moment
terms, for every `0 < θ < ∞`. -/
theorem earlyException_run_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  classical
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := fun F => by
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext s; rw [expectedValue_pure]
  rw [hPr (fun c => N < c.early.length), hEv]
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)] ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s => ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), EarlyException covered b e s.core → Bv s ∨ Cv s := by
      intro s _ hex
      rcases hex with hov | ⟨k, hk, hX⟩
      · exact .inl (by rwa [hel] at hov)
      · by_cases hK : s.core.early.length ≤ N
        · refine .inr ⟨k, lt_of_lt_of_le hk hK, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
        · exact .inl (Nat.lt_of_not_le hK)
    calc Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)]
        ≤ Pr[fun s => Bv s ∨ Cv s | run P adv Q L (initSt b e)] := probEvent_mono hincl
      _ ≤ Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)] :=
            probEvent_or_le _ _ _
      _ ≤ F b e := by
            refine add_le_add le_rfl ?_
            calc Pr[Cv | run P adv Q L (initSt b e)]
                ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
                    run P adv Q L (initSt b e)] :=
                  probEvent_exists_range_le' _
                    (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
              _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
                  apply Finset.sum_le_sum; intro k _
                  by_cases hX : XkT covered L (b ++ e) k
                  · rw [ind_of hX, mul_one]; exact probEvent_mono fun s _ h => h.1
                  · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
                    intro s _ h; exact hX h.2
  have hstep : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) :=
    expectedValue_mono_of_support fun b hb => expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  have hsplit : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (sampleList P.dist N) (fun e => F b e) =
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (sampleList P.dist N) (fun e =>
          ∑ k ∈ Finset.range N, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)) := fun b =>
      expectedValue_add ..
    simp_rw [e1]
    rw [expectedValue_add]
    congr 1
    simp_rw [expectedValue_finset_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e * ind (XkT covered L (b ++ e) k))]
    apply expectedValue_congr_of_support; intro t _
    rw [List.take_append_drop]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k))
      ≤ ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) :=
        Finset.sum_le_sum fun k hk => ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
    _ = expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
        rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
          ← expectedValue_finset_sum']
        apply expectedValue_congr_of_support; intro t _
        rw [Finset.sum_mul, List.take_append_drop]
    _ ≤ expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
            θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
        refine expectedValue_mono _ fun b => expectedValue_mono _ fun e => ?_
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

/-- Same bound expressed directly on `runO` (forgetting the `other`-step counter via `runO_fst`). -/
theorem earlyException_le_avg (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (runO P adv Q L (initSt b e)) (fun p => ind (EarlyException covered b e p.1.core)))) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => cov P covered t ^ 2)) := by
  have eq : ∀ b e, expectedValue (runO P adv Q L (initSt b e)) (fun p => ind (EarlyException covered b e p.1.core)) =
      Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)] := fun b e => by
    rw [probEvent_eq_ev_ind, ← runO_fst P adv Q L (initSt b e), expectedValue_bind]
    simp only [expectedValue_pure]
  simp_rw [eq]
  exact earlyException_run_le_avg P covered hmono adv Q L N θ hθ0 hθt

end GenericEarly
end ShrincsGolfCandidate.J4
