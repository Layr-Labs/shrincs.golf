-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentCapPat

/-! The two leaf cutoffs depend only on the position codec and the failure law.
Keep their arithmetic shared with the independent signing proof. -/
namespace ShrincsGolfCandidate.KeyW.Tail

export ShrincsGolfCandidate.S2769.CapU.RowTail (tail_with_cap tail_stirling_ratio tail_num one_add_pow_le_two sum_snd prob_le card_le sum_snd2 fibre_le
  exists_layer nLeaf bw pR pR_nonneg layer t0 t3s t3w sum_strong sum_weak loss_strong loss_weak pos_lt leaf sum_lw1 sum_lw3 lw_le slot_le ext_pos
  sum_slot upper g1 g2 g3 slot_le1 fibre leaves pR_eq tail_le core)

end ShrincsGolfCandidate.KeyW.Tail

namespace ShrincsGolfCandidate.KeyW.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2769
open scoped ENNReal

open Classical in
/-- The usable positions keep enough weight. The failure law, usable positions
and rational embedding are expanded here to avoid importing the window tables. -/
theorem alive_tail {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat))
    (h : ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤
      ∏ x ∈ F, ENNReal.ofReal ((1 / 2 ^ Match2769.B x.1.val + (Match2769.q x.1.val / 10 ^ 7) ^ 14 : ℚ) : ℝ)) :
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, Tail.leaf l p ∉ fails e) < Match2769.Zm | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 24 : ℚ) : ℝ) ∧
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, Tail.leaf l p ∉ fails e) < Match2769.Zw | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) :=
  Tail.core σ fails h

end ShrincsGolfCandidate.KeyW.Security
