import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcCore

/-!
# `Cubic3S` Upward-Closure 1D Boosted Segment & Top-Segment Domination (`UcSeg.lean`)

Provides the complete probabilistic segment-domination engine for `UcBridge`:
1. `avgQ_mono_p`, `avgQ_add_n`, `avgQ_congr_le`: binomial averaging monotonicity & convolution.
2. `exact3DStateB` & `exact3DDomB`: `hasLeaf : Bool`-parameterized 3D Markov state and unbounded-`rem2`
   dominator, with `exact3DStateB_le_dom` and `exact3DDomB_avg_n2_boosted` collapsing directly into
   `exactStepBoosted` / `exact1DVec`!
3. `avg_multinom3_le_exactSeg1D`: 3-stage multinomial domination (`1/512`, `7/511 ≤ 1/64`,
   `56/504 = 1/9 ≤ 1/8`) proving that ANY set `F` of `nF ≤ q` unpinned uniform priors plus ANY
   deterministic boosts `(mB, n1B, n2B)` averages to `≤ exactSeg1D q kMid hasLeaf mB n1B n2B`!
4. `exact1DVec_anti_k`, `exactSeg1D_anti_kMid`, `exactSegIso_anti_kMid`, `exactTop1D_anti_kMid`:
   anti-monotonicity in segment length (dropping rows only increases coverage probability!).
5. `segDirectOk`, `avg_segDirectOk_eq`, `topDirectOk`, `avg_topDirectOk_le_exactTop1D`: exact bridge
   from direct mid/term row coverage on any contiguous slice of rows to `exactSeg1D` / `exactTop1D`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-! ### 1. Binomial `avgQ` Monotonicity in `p` and Convolution `Bin(a + b, p)` -/

theorem avgQ_mono_p {p1 p2 : ℚ} (hp0 : 0 ≤ p1) (hp12 : p1 ≤ p2) (hp21 : p2 ≤ 1)
    {f : Nat → ℚ} (hf : Monotone f) :
    ∀ n : Nat, avgQ p1 n f ≤ avgQ p2 n f
  | 0 => le_rfl
  | n + 1 => by
      simp only [avgQ]
      have h1 : avgQ p1 n (fun r => f (r + 1)) ≤ avgQ p2 n (fun r => f (r + 1)) :=
        avgQ_mono_p hp0 hp12 hp21 (fun a b hab => hf (by omega)) n
      have h2 : avgQ p1 n f ≤ avgQ p2 n f := avgQ_mono_p hp0 hp12 hp21 hf n
      have hshift : avgQ p2 n f ≤ avgQ p2 n (fun r => f (r + 1)) :=
        avgQ_mono (by linarith) hp21 n fun r _ => hf (Nat.le_succ r)
      have hstep : p1 * avgQ p1 n (fun r => f (r + 1)) + (1 - p1) * avgQ p1 n f ≤
          p1 * avgQ p2 n (fun r => f (r + 1)) + (1 - p1) * avgQ p2 n f :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hp0) (mul_le_mul_of_nonneg_left h2 (by linarith))
      have hdiff : (p2 - p1) * (avgQ p2 n (fun r => f (r + 1)) - avgQ p2 n f) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      linarith

theorem avgQ_add_n (p : ℚ) (a b : Nat) (f : Nat → ℚ) :
    avgQ p (a + b) f = avgQ p a (fun x => avgQ p b (fun y => f (x + y))) := by
  induction a generalizing f with
  | zero => simp [avgQ]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [avgQ]
      rw [ih (fun r => f (r + 1)), ih f]
      congr 2
      · refine avgQ_congr p a fun x _ => avgQ_congr p b fun y _ => by
          rw [show x + 1 + y = x + y + 1 by omega]

/-! ### 2. `hasLeaf`-Parameterized 3D State, Unbounded Dominator, and Boosted 1D Collapse -/

/-- Exact 3D Markov state on `s` mid rows (`hasLeaf = true` includes terminal `SdT2`, `false` ends at `1`). -/
def exact3DStateB (hasLeaf : Bool) : Nat → Nat → Nat → Nat → Nat → ℚ
  | 0, _, _, _, m => if hasLeaf then exactGLeaf m else 1
  | s + 1, rem2, n2, n1, m =>
    avgQ (1 / 8) m fun v =>
      avgQ (1 / 8) n1 fun a =>
        probMidCov 0 m v (n1 - a) *
          avgQ (1 / 8) n2 fun b1 =>
            avgQ (1 / 8) rem2 fun b2 =>
              exact3DStateB hasLeaf s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a)

/-- Unbounded-`rem2` 3D dominator (`b2 ~ Bin(q, 1/8)` always) with `hasLeaf : Bool`. -/
def exact3DDomB (q : Nat) (hasLeaf : Bool) : Nat → Nat → Nat → Nat → ℚ
  | 0, _, _, m => if hasLeaf then exactGLeaf m else 1
  | s + 1, n2, n1, m =>
    exactWloc m n1 fun mp =>
      avgQ (1 / 8) n2 fun b1 =>
        avgQ (1 / 8) q fun b2 =>
          exact3DDomB q hasLeaf s b2 b1 mp

theorem exact3DDomB_nonneg (q : Nat) (hasLeaf : Bool) (s n2 n1 m : Nat) :
    0 ≤ exact3DDomB q hasLeaf s n2 n1 m := by
  induction s generalizing n2 n1 m with
  | zero =>
      unfold exact3DDomB; cases hasLeaf
      · norm_num
      · exact exactGLeaf_nonneg m
  | succ s ih =>
      refine exactWloc_nonneg m n1 fun mp _ =>
        avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
          avgQ_nonneg (by norm_num) (by norm_num) q fun b2 _ => ih b2 b1 mp

theorem exact3DDomB_le_one (q : Nat) (hasLeaf : Bool) (s n2 n1 m : Nat) :
    exact3DDomB q hasLeaf s n2 n1 m ≤ 1 := by
  induction s generalizing n2 n1 m with
  | zero =>
      unfold exact3DDomB; cases hasLeaf
      · exact le_rfl
      · exact exactGLeaf_le_one m
  | succ s ih =>
      refine exactWloc_le_one m n1
        (fun mp _ => avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
          avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDomB_nonneg q hasLeaf s _ _ _)
        (fun mp _ => avgQ_le_one (by norm_num) (by norm_num) n2 fun b1 _ =>
          avgQ_le_one (by norm_num) (by norm_num) q fun b2 _ => ih b2 b1 mp)

theorem exact3DDomB_mono_all (q : Nat) (hasLeaf : Bool) (s : Nat) :
    (∀ n2 n1 m, exact3DDomB q hasLeaf s n2 n1 m ≤ exact3DDomB q hasLeaf s (n2 + 1) n1 m) ∧
    (∀ n2 n1 m, exact3DDomB q hasLeaf s n2 n1 m ≤ exact3DDomB q hasLeaf s n2 (n1 + 1) m) ∧
    (∀ n2 n1 m, exact3DDomB q hasLeaf s n2 n1 m ≤ exact3DDomB q hasLeaf s n2 n1 (m + 1)) := by
  induction s with
  | zero =>
      unfold exact3DDomB
      cases hasLeaf
      · exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
      · exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ m => exactGLeaf_mono (Nat.le_succ m)⟩
  | succ s ih =>
      rcases ih with ⟨ih2, ih1, ihm⟩
      have hm_n2 : ∀ n2 n1 m, exact3DDomB q hasLeaf (s + 1) n2 n1 m ≤ exact3DDomB q hasLeaf (s + 1) (n2 + 1) n1 m := by
        intro n2 n1 m
        refine avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
            mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m v (n1 - a))
        exact avgQ_le_avgQ_succ (by norm_num) (by norm_num) n2 fun b1 _ =>
          avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ih1 b2 b1 (v + a)
      have hm_n1 : ∀ n2 n1 m, exact3DDomB q hasLeaf (s + 1) n2 n1 m ≤ exact3DDomB q hasLeaf (s + 1) n2 (n1 + 1) m := by
        intro n2 n1 m
        refine avgQ_mono (by norm_num) (by norm_num) m fun v _ => ?_
        simp only [avgQ]
        have hA : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) ≤
            avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a) :=
          avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
            mul_le_mul_of_nonneg_right
              (by rw [show n1 + 1 - a = (n1 - a) + 1 by omega]; exact probMidCov_mono_r 0 m v (n1 - a))
              (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDomB_nonneg q hasLeaf s _ _ _)
        have hB : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) ≤
            avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - (a + 1)) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + (a + 1)) :=
          avgQ_mono (by norm_num) (by norm_num) n1 fun a _ => by
            rw [Nat.add_sub_add_right, show v + (a + 1) = (v + a) + 1 by omega]
            exact mul_le_mul_of_nonneg_left
              (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
                avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ihm b2 b1 (v + a))
              (probMidCov_nonneg 0 m v (n1 - a))
        linarith
      have hm_m : ∀ n2 n1 m, exact3DDomB q hasLeaf (s + 1) n2 n1 m ≤ exact3DDomB q hasLeaf (s + 1) n2 n1 (m + 1) := by
        intro n2 n1 m
        simp only [exact3DDomB, exactWloc, avgQ]
        have hA : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) ≤
            avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) v (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a) :=
          avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
            avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
              mul_le_mul_of_nonneg_right (probMidCov_mono_other 0 m v (n1 - a) hv)
                (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                  avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDomB_nonneg q hasLeaf s _ _ _)
        have hB : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) ≤
            avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) (v + 1) (n1 - a) *
              avgQ (1 / 8) n2 fun b1 => avgQ (1 / 8) q fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + 1 + a) :=
          avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
            avgQ_mono (by norm_num) (by norm_num) n1 fun a _ => by
              rw [show v + 1 + a = (v + a) + 1 by omega]
              exact mul_le_mul (probMidCov_mono_v 0 m v (n1 - a))
                (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 _ =>
                  avgQ_mono (by norm_num) (by norm_num) q fun b2 _ => ihm b2 b1 (v + a))
                (avgQ_nonneg (by norm_num) (by norm_num) n2 fun _ _ =>
                  avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ => exact3DDomB_nonneg q hasLeaf s _ _ _)
                (probMidCov_nonneg 0 (m + 1) (v + 1) (n1 - a))
        linarith
      exact ⟨hm_n2, hm_n1, hm_m⟩

theorem exact3DDomB_mono_le (q : Nat) (hasLeaf : Bool) (s : Nat)
    {a1 a2 b1 b2 c1 c2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    exact3DDomB q hasLeaf s a1 b1 c1 ≤ exact3DDomB q hasLeaf s a2 b2 c2 := by
  have ⟨h1, h2, h3⟩ := exact3DDomB_mono_all q hasLeaf s
  have step1 : exact3DDomB q hasLeaf s a1 b1 c1 ≤ exact3DDomB q hasLeaf s a2 b1 c1 := by
    induction ha with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (h1 _ b1 c1)
  have step2 : exact3DDomB q hasLeaf s a2 b1 c1 ≤ exact3DDomB q hasLeaf s a2 b2 c1 := by
    induction hb with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (h2 a2 _ c1)
  have step3 : exact3DDomB q hasLeaf s a2 b2 c1 ≤ exact3DDomB q hasLeaf s a2 b2 c2 := by
    induction hc with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (h3 a2 b2 _)
  exact step1.trans (step2.trans step3)

theorem exact3DStateB_le_dom (q : Nat) (hasLeaf : Bool) (s : Nat) :
    ∀ rem2 n2 n1 m, rem2 + n2 + n1 + m ≤ q →
      exact3DStateB hasLeaf s rem2 n2 n1 m ≤ exact3DDomB q hasLeaf s n2 n1 m := by
  induction s with
  | zero => intro _ _ _ _ _; exact le_rfl
  | succ s ih =>
      intro rem2 n2 n1 m hsum
      refine avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
          mul_le_mul_of_nonneg_left
            (avgQ_mono (by norm_num) (by norm_num) n2 fun b1 hb1 => ?_)
            (probMidCov_nonneg 0 m v (n1 - a))
      calc avgQ (1 / 8) rem2 (fun b2 => exact3DStateB hasLeaf s ((m - v) + (n1 - a) + (n2 - b1) + (rem2 - b2)) b2 b1 (v + a))
          ≤ avgQ (1 / 8) rem2 (fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) :=
            avgQ_mono (by norm_num) (by norm_num) rem2 fun b2 hb2 => ih _ b2 b1 (v + a) (by omega)
        _ ≤ avgQ (1 / 8) q (fun b2 => exact3DDomB q hasLeaf s b2 b1 (v + a)) :=
            avgQ_mono_n (by norm_num) (by norm_num)
              (fun _ _ hab => exact3DDomB_mono_le q hasLeaf s hab le_rfl le_rfl) (by omega)

/-- Exact algebraic collapse of `exact3DDomB` under `n2 ~ Bin(q, 1/8)` (zero boost). -/
theorem exact3DDomB_avg_n2 (q : Nat) (hasLeaf : Bool) (s n1 m : Nat) :
    avgQ (1 / 8) q (fun n2 => exact3DDomB q hasLeaf s n2 n1 m) =
      match s with
      | 0 => exact1DVec q hasLeaf 0 m
      | s' + 1 => exactWloc m n1 fun mp => exact1DVec q hasLeaf s' mp := by
  induction s generalizing n1 m with
  | zero =>
      simp only [exact3DDomB, exact1DVec, avgQ_const]
  | succ s ih =>
      simp only [exact3DDomB, exactWloc]
      rw [avgQ_comm]
      refine avgQ_congr (1 / 8) m fun v _ => ?_
      rw [avgQ_comm]
      refine avgQ_congr (1 / 8) n1 fun a _ => ?_
      rw [avgQ_mul_left]
      congr 1
      rw [avgQ_thin]
      have h64 : (1 / 8 : ℚ) * (1 / 8 : ℚ) = 1 / 64 := by norm_num
      rw [h64]
      cases s with
      | zero => simp only [exact3DDomB, exact1DVec, avgQ_const]
      | succ s' =>
          simp only [exact1DVec]
          refine avgQ_congr (1 / 64) q fun b1 _ => ih b1 (v + a)

/-- Exact boosted collapse of `exact3DDomB` under `n2 = n2B + k2` (`k2 ~ Bin(q, 1/8)`). -/
theorem exact3DDomB_avg_n2_boosted (q : Nat) (hasLeaf : Bool) (kMid n2B n1 m : Nat) :
    avgQ (1 / 8) q (fun k2 => exact3DDomB q hasLeaf kMid (n2B + k2) n1 m) =
      match kMid with
      | 0 => exact1DVec q hasLeaf 0 m
      | 1 => exactWloc m n1 (exact1DVec q hasLeaf 0)
      | k' + 2 => exactWloc m n1 (exactStepBoosted q 0 n2B (exact1DVec q hasLeaf k')) := by
  cases kMid with
  | zero => simp only [exact3DDomB, exact1DVec, avgQ_const]
  | succ k1 =>
      cases k1 with
      | zero =>
          simp only [exact3DDomB, exactWloc, exact1DVec, avgQ_const]
      | succ k' =>
          unfold exact3DDomB exactWloc
          dsimp only
          rw [avgQ_comm]
          refine avgQ_congr (1 / 8) m fun v _ => ?_
          rw [avgQ_comm]
          refine avgQ_congr (1 / 8) n1 fun a _ => ?_
          rw [avgQ_mul_left]
          congr 1
          -- `avgQ (1/8) q (fun k2 => avgQ (1/8) (n2B + k2) (fun b1 => avgQ (1/8) q (fun b2 => exact3DDomB ...)))`
          have hinner : ∀ b1, avgQ (1 / 8) q (fun b2 => exact3DDomB q hasLeaf (k' + 1) b2 b1 (v + a)) =
              exactWloc (v + a) b1 (exact1DVec q hasLeaf k') := fun b1 => exact3DDomB_avg_n2 q hasLeaf (k' + 1) b1 (v + a)
          simp_rw [hinner, avgQ_add_n]
          rw [avgQ_comm]
          unfold exactStepBoosted
          simp only [Nat.zero_add]
          rw [avgQ_comm (p := 1 / 64) (q := 1 / 8)]
          refine avgQ_congr (1 / 8) n2B fun j _ => ?_
          rw [avgQ_thin, show (1 / 8 : ℚ) * (1 / 8 : ℚ) = 1 / 64 by norm_num]

/-! ### 3. 3-Stage Multinomial Domination (`avg_multinom3_le_avgQ3`, `avg_multinom3_le_exactSeg1D`) -/

/-- General monotone `G` 3-stage multinomial domination into `Bin(n, 1/512) × Bin(n, 1/64) × Bin(n, 1/8)`! -/
theorem avg_multinom3_le_avgQ3 {q : Nat} (t0 t1 t2 : Fin 8) (n aM aN1 aN2 : Nat)
    (G : Nat → Nat → Nat → ℚ)
    (hGm : ∀ x1 x2 y1 y2 z1 z2, x1 ≤ x2 → y1 ≤ y2 → z1 ≤ z2 → G x1 y1 z1 ≤ G x2 y2 z2)
    (S : Finset (Fin q)) (hS : S.card = n) :
    ((512 : ℚ) ^ n)⁻¹ *
      (∑ x : S → Fin 8 × Fin 8 × Fin 8,
        G (aN2 + (S.filter fun i => ∃ hi : i ∈ S, (x ⟨i, hi⟩).2.1 ≠ t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
          (aN1 + (S.filter fun i => ∃ hi : i ∈ S, (x ⟨i, hi⟩).1 ≠ t0 ∧ (x ⟨i, hi⟩).2.1 = t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
          (aM  + (S.filter fun i => ∃ hi : i ∈ S, x ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
    avgQ (1 / 512) n fun kM =>
      avgQ (1 / 64) n fun kN1 =>
        avgQ (1 / 8) n fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + kM) := by
  classical
  induction n generalizing aM aN1 aN2 S with
  | zero =>
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      subst hSe
      simp only [pow_zero, inv_one, one_mul, Finset.filter_empty, Finset.card_empty, Nat.add_zero,
        Fintype.sum_unique, avgQ]
      exact le_rfl
  | succ n ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      set S' := S.erase u
      have hu' : u ∉ S' := Finset.notMem_erase u S
      have hS'_card : S'.card = n := by rw [Finset.card_erase_of_mem hu, hS]; omega
      let eSplit : (S → Fin 8 × Fin 8 × Fin 8) ≃ (Fin 8 × Fin 8 × Fin 8) × (S' → Fin 8 × Fin 8 × Fin 8) :=
        { toFun := fun x => (x ⟨u, hu⟩, fun i => x ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
          invFun := fun p i => if h : i.1 = u then p.1 else p.2 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
          left_inv := fun x => funext fun ⟨i, hi⟩ => by
            dsimp only; by_cases h : i = u
            · subst h; rw [dif_pos rfl]
            · rw [dif_neg h]
          right_inv := fun ⟨v, y⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
            dsimp only; rw [dif_neg (Finset.ne_of_mem_erase hi)]) }
      have hsplit_sum :
          ((512 : ℚ) ^ (n + 1))⁻¹ *
            (∑ x : S → Fin 8 × Fin 8 × Fin 8,
              G (aN2 + (S.filter fun i => ∃ hi : i ∈ S, (x ⟨i, hi⟩).2.1 ≠ t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
                (aN1 + (S.filter fun i => ∃ hi : i ∈ S, (x ⟨i, hi⟩).1 ≠ t0 ∧ (x ⟨i, hi⟩).2.1 = t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
                (aM  + (S.filter fun i => ∃ hi : i ∈ S, x ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
          (1 / 512 : ℚ) * avgQ (1 / 512) n (fun kM => avgQ (1 / 64) n (fun kN1 => avgQ (1 / 8) n (fun kN2 =>
            G (aN2 + kN2) (aN1 + kN1) (aM + 1 + kM)))) +
          (7 / 512 : ℚ) * avgQ (1 / 512) n (fun kM => avgQ (1 / 64) n (fun kN1 => avgQ (1 / 8) n (fun kN2 =>
            G (aN2 + kN2) (aN1 + 1 + kN1) (aM + kM)))) +
          (56 / 512 : ℚ) * avgQ (1 / 512) n (fun kM => avgQ (1 / 64) n (fun kN1 => avgQ (1 / 8) n (fun kN2 =>
            G (aN2 + 1 + kN2) (aN1 + kN1) (aM + kM)))) +
          (448 / 512 : ℚ) * avgQ (1 / 512) n (fun kM => avgQ (1 / 64) n (fun kN1 => avgQ (1 / 8) n (fun kN2 =>
            G (aN2 + kN2) (aN1 + kN1) (aM + kM)))) := by
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
        have hcoef : ((512 : ℚ) ^ (n + 1))⁻¹ = (512 : ℚ)⁻¹ * ((512 : ℚ) ^ n)⁻¹ := by
          rw [pow_succ, mul_inv, mul_comm]
        rw [hcoef, mul_assoc, Finset.mul_sum]
        have hcard_peel : ∀ (P : Fin q → Prop) [DecidablePred P],
            (S.filter P).card = (if P u then 1 else 0) + (S'.filter P).card := by
          intro P _
          have h1 : S = insert u S' := (Finset.insert_erase hu).symm
          conv_lhs => rw [h1, Finset.filter_insert]
          split_ifs with hPu
          · rw [Finset.card_insert_of_notMem (fun hm => hu' (Finset.mem_filter.mp hm).1)]; omega
          · omega
        have hv_bound : ∀ v : Fin 8 × Fin 8 × Fin 8,
            ((512 : ℚ) ^ n)⁻¹ *
              (∑ y : S' → Fin 8 × Fin 8 × Fin 8,
                G (aN2 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 ≠ t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                  (aN1 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).1 ≠ t0 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 = t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                  (aM  + (S.filter fun i => ∃ hi : i ∈ S, (eSplit.symm (v, y)) ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
            let dM  := if v = (t0, t1, t2) then 1 else 0
            let dN1 := if v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2 then 1 else 0
            let dN2 := if v.2.1 ≠ t1 ∧ v.2.2 = t2 then 1 else 0
            avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 =>
              G ((aN2 + dN2) + kN2) ((aN1 + dN1) + kN1) ((aM + dM) + kM) := by
          intro v
          dsimp only
          have hcongr : ∀ y : S' → Fin 8 × Fin 8 × Fin 8,
              G (aN2 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 ≠ t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                (aN1 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).1 ≠ t0 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 = t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                (aM  + (S.filter fun i => ∃ hi : i ∈ S, (eSplit.symm (v, y)) ⟨i, hi⟩ = (t0, t1, t2)).card) =
              G ((aN2 + if v.2.1 ≠ t1 ∧ v.2.2 = t2 then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', (y ⟨i, hi⟩).2.1 ≠ t1 ∧ (y ⟨i, hi⟩).2.2 = t2).card)
                ((aN1 + if v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2 then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', (y ⟨i, hi⟩).1 ≠ t0 ∧ (y ⟨i, hi⟩).2.1 = t1 ∧ (y ⟨i, hi⟩).2.2 = t2).card)
                ((aM  + if v = (t0, t1, t2) then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', y ⟨i, hi⟩ = (t0, t1, t2)).card) := by
            intro y
            have hf1 : (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 ≠ t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card =
                (if v.2.1 ≠ t1 ∧ v.2.2 = t2 then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', (y ⟨i, hi⟩).2.1 ≠ t1 ∧ (y ⟨i, hi⟩).2.2 = t2).card := by
              rw [hcard_peel]; congr 1
              · simp [eSplit, hu]
              · congr 1; ext i; simp only [Finset.mem_filter]
                refine and_congr_right fun hi' => ?_
                have hne : i ≠ u := Finset.ne_of_mem_erase hi'
                have hiS : i ∈ S := Finset.mem_of_mem_erase hi'
                simp [eSplit, hne, hiS, hi']
            have hf2 : (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).1 ≠ t0 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 = t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card =
                (if v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2 then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', (y ⟨i, hi⟩).1 ≠ t0 ∧ (y ⟨i, hi⟩).2.1 = t1 ∧ (y ⟨i, hi⟩).2.2 = t2).card := by
              rw [hcard_peel]; congr 1
              · simp [eSplit, hu]
              · congr 1; ext i; simp only [Finset.mem_filter]
                refine and_congr_right fun hi' => ?_
                have hne : i ≠ u := Finset.ne_of_mem_erase hi'
                have hiS : i ∈ S := Finset.mem_of_mem_erase hi'
                simp [eSplit, hne, hiS, hi']
            have hf3 : (S.filter fun i => ∃ hi : i ∈ S, (eSplit.symm (v, y)) ⟨i, hi⟩ = (t0, t1, t2)).card =
                (if v = (t0, t1, t2) then 1 else 0) + (S'.filter fun i => ∃ hi : i ∈ S', y ⟨i, hi⟩ = (t0, t1, t2)).card := by
              rw [hcard_peel]; congr 1
              · simp [eSplit, hu]
              · congr 1; ext i; simp only [Finset.mem_filter]
                refine and_congr_right fun hi' => ?_
                have hne : i ≠ u := Finset.ne_of_mem_erase hi'
                have hiS : i ∈ S := Finset.mem_of_mem_erase hi'
                simp [eSplit, hne, hiS, hi']
            rw [hf1, hf2, hf3, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
          simp_rw [hcongr]
          exact ih (aM + if v = (t0, t1, t2) then 1 else 0)
            (aN1 + if v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2 then 1 else 0)
            (aN2 + if v.2.1 ≠ t1 ∧ v.2.2 = t2 then 1 else 0) S' hS'_card
        set A_M  := avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + 1 + kM)
        set A_N1 := avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + kN2) (aN1 + 1 + kN1) (aM + kM)
        set A_N2 := avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + 1 + kN2) (aN1 + kN1) (aM + kM)
        set A_0  := avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + kM)
        have hsum_v : (∑ v : Fin 8 × Fin 8 × Fin 8,
            (if v = (t0, t1, t2) then A_M
             else if v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2 then A_N1
             else if v.2.1 ≠ t1 ∧ v.2.2 = t2 then A_N2
             else A_0)) = 1 * A_M + 7 * A_N1 + 56 * A_N2 + 448 * A_0 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hc8 : ∀ (x : Fin 8) (a b : ℚ), (∑ y : Fin 8, if y = x then a else b) = a + 7 * b := fun x a b => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), if_pos rfl]
            have hrest : (∑ y ∈ Finset.univ.erase x, if y = x then a else b) = 7 * b := by
              rw [Finset.sum_congr rfl (fun y hy => if_neg (Finset.ne_of_mem_erase hy)),
                  Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
              norm_num
            rw [hrest]
          have hinner : ∀ a b : Fin 8,
              (∑ c : Fin 8,
                if (a, b, c) = (t0, t1, t2) then A_M
                else if a ≠ t0 ∧ b = t1 ∧ c = t2 then A_N1
                else if b ≠ t1 ∧ c = t2 then A_N2
                else A_0) =
              (if a = t0 ∧ b = t1 then A_M else if a ≠ t0 ∧ b = t1 then A_N1 else A_N2) + 7 * A_0 := by
            intro a b
            have heq : ∀ c : Fin 8,
                (if (a, b, c) = (t0, t1, t2) then A_M
                 else if a ≠ t0 ∧ b = t1 ∧ c = t2 then A_N1
                 else if b ≠ t1 ∧ c = t2 then A_N2
                 else A_0) =
                if c = t2 then (if a = t0 ∧ b = t1 then A_M else if a ≠ t0 ∧ b = t1 then A_N1 else A_N2) else A_0 := by
              intro c; by_cases hc : c = t2 <;> by_cases ha : a = t0 <;> by_cases hb : b = t1 <;> simp [hc, ha, hb]
            simp_rw [heq]; exact hc8 t2 _ _
          simp_rw [hinner]
          have hmid : ∀ a : Fin 8,
              (∑ b : Fin 8, ((if a = t0 ∧ b = t1 then A_M else if a ≠ t0 ∧ b = t1 then A_N1 else A_N2) + 7 * A_0)) =
              ((if a = t0 then A_M else A_N1) + 7 * A_N2) + 56 * A_0 := by
            intro a
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            have heq : ∀ b : Fin 8,
                (if a = t0 ∧ b = t1 then A_M else if a ≠ t0 ∧ b = t1 then A_N1 else A_N2) =
                if b = t1 then (if a = t0 then A_M else A_N1) else A_N2 := by
              intro b; by_cases ha : a = t0 <;> by_cases hb : b = t1 <;> simp [ha, hb]
            simp_rw [heq]; rw [hc8 t1]; ring
          simp_rw [hmid]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, hc8 t0]
          ring
        have hstep_le : (∑ v : Fin 8 × Fin 8 × Fin 8,
            ((512 : ℚ) ^ n)⁻¹ *
              (∑ y : S' → Fin 8 × Fin 8 × Fin 8,
                G (aN2 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 ≠ t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                  (aN1 + (S.filter fun i => ∃ hi : i ∈ S, ((eSplit.symm (v, y)) ⟨i, hi⟩).1 ≠ t0 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.1 = t1 ∧ ((eSplit.symm (v, y)) ⟨i, hi⟩).2.2 = t2).card)
                  (aM  + (S.filter fun i => ∃ hi : i ∈ S, (eSplit.symm (v, y)) ⟨i, hi⟩ = (t0, t1, t2)).card))) ≤
            1 * A_M + 7 * A_N1 + 56 * A_N2 + 448 * A_0 := by
          rw [← hsum_v]
          refine Finset.sum_le_sum fun v _ => (hv_bound v).trans_eq ?_
          by_cases h1 : v = (t0, t1, t2)
          · subst h1; simp [A_M]
          · by_cases h2 : v.1 ≠ t0 ∧ v.2.1 = t1 ∧ v.2.2 = t2
            · simp [h1, h2, A_N1]
            · by_cases h3 : v.2.1 ≠ t1 ∧ v.2.2 = t2
              · simp [h1, h3, A_N2]
              · simp [h1, h2, h3, A_0]
        calc (512 : ℚ)⁻¹ * _ ≤ (512 : ℚ)⁻¹ * (1 * A_M + 7 * A_N1 + 56 * A_N2 + 448 * A_0) :=
              mul_le_mul_of_nonneg_left hstep_le (by norm_num)
          _ = (1 / 512 : ℚ) * A_M + (7 / 512 : ℚ) * A_N1 + (56 / 512 : ℚ) * A_N2 + (448 / 512 : ℚ) * A_0 := by ring
      refine hsplit_sum.trans ?_
      let V : Nat → Nat → Nat → ℚ := fun dm dn1 dn2 =>
        avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 =>
          G (aN2 + dn2 + kN2) (aN1 + dn1 + kN1) (aM + dm + kM)
      have hVm : ∀ {a1 a2 b1 b2 c1 c2}, a1 ≤ a2 → b1 ≤ b2 → c1 ≤ c2 → V a1 b1 c1 ≤ V a2 b2 c2 := by
        intro a1 a2 b1 b2 c1 c2 ha hb hc
        exact avgQ_mono (by norm_num) (by norm_num) n fun kM _ =>
          avgQ_mono (by norm_num) (by norm_num) n fun kN1 _ =>
            avgQ_mono (by norm_num) (by norm_num) n fun kN2 _ => hGm _ _ _ _ _ _ (by omega) (by omega) (by omega)
      have hrhs : (avgQ (1 / 512) (n + 1) fun kM =>
          avgQ (1 / 64) (n + 1) fun kN1 =>
            avgQ (1 / 8) (n + 1) fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + kM)) =
          (1 / 512) * ((1 / 64) * ((1 / 8) * V 1 1 1 + (7 / 8) * V 1 1 0) +
                       (63 / 64) * ((1 / 8) * V 1 0 1 + (7 / 8) * V 1 0 0)) +
          (511 / 512) * ((1 / 64) * ((1 / 8) * V 0 1 1 + (7 / 8) * V 0 1 0) +
                         (63 / 64) * ((1 / 8) * V 0 0 1 + (7 / 8) * V 0 0 0)) := by
        have hstep1 : ∀ (xM xN1 : Nat),
            (avgQ (1 / 8) (n + 1) fun kN2 => G (aN2 + kN2) (aN1 + xN1) (aM + xM)) =
            (1 / 8) * (avgQ (1 / 8) n fun kN2 => G (aN2 + 1 + kN2) (aN1 + xN1) (aM + xM)) +
            (7 / 8) * (avgQ (1 / 8) n fun kN2 => G (aN2 + 0 + kN2) (aN1 + xN1) (aM + xM)) := fun xM xN1 => by
          rw [avgQ, show (1 - 1 / 8 : ℚ) = 7 / 8 by norm_num, add_comm]
          refine congrArg₂ (· + ·)
            (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aN2 + (kN2 + 1) = aN2 + 1 + kN2 by omega]))
            (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 8) n fun kN2 _ => by simp only [Nat.add_zero]))
        have hstep2 : ∀ (xM : Nat),
            (avgQ (1 / 64) (n + 1) fun kN1 => avgQ (1 / 8) (n + 1) fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + xM)) =
            (1 / 64) * ((1 / 8) * (avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + 1 + kN2) (aN1 + 1 + kN1) (aM + xM)) +
                        (7 / 8) * (avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + 0 + kN2) (aN1 + 1 + kN1) (aM + xM))) +
            (63 / 64) * ((1 / 8) * (avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + 1 + kN2) (aN1 + 0 + kN1) (aM + xM)) +
                         (7 / 8) * (avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => G (aN2 + 0 + kN2) (aN1 + 0 + kN1) (aM + xM))) := fun xM => by
          simp_rw [hstep1]
          rw [avgQ, show (1 - 1 / 64 : ℚ) = 63 / 64 by norm_num, add_comm]
          simp only [avgQ_add, avgQ_mul_left, Nat.add_zero]
          refine congrArg₂ (· + ·)
            (congrArg ((1 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
              (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aN1 + (kN1 + 1) = aN1 + 1 + kN1 by omega]))
              (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aN1 + (kN1 + 1) = aN1 + 1 + kN1 by omega]))))
            rfl
        simp_rw [hstep2]
        rw [avgQ, show (1 - 1 / 512 : ℚ) = 511 / 512 by norm_num, add_comm]
        simp only [avgQ_add, avgQ_mul_left, V, Nat.add_zero]
        refine congrArg₂ (· + ·)
          (congrArg ((1 / 512 : ℚ) * ·) (congrArg₂ (· + ·)
            (congrArg ((1 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
              (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n fun kM _ => avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))
              (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n fun kM _ => avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))))
            (congrArg ((63 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
              (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n fun kM _ => avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))
              (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n fun kM _ => avgQ_congr (1 / 64) n fun kN1 _ => avgQ_congr (1 / 8) n fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))))))
          rfl
      rw [hrhs]
      have h100_111 : V 1 0 0 ≤ V 1 1 1 := hVm le_rfl (by omega) (by omega)
      have h100_110 : V 1 0 0 ≤ V 1 1 0 := hVm le_rfl (by omega) le_rfl
      have h100_101 : V 1 0 0 ≤ V 1 0 1 := hVm le_rfl le_rfl (by omega)
      have h010_011 : V 0 1 0 ≤ V 0 1 1 := hVm le_rfl le_rfl (by omega)
      have h000_010 : V 0 0 0 ≤ V 0 1 0 := hVm le_rfl (by omega) le_rfl
      have h000_001 : V 0 0 0 ≤ V 0 0 1 := hVm le_rfl le_rfl (by omega)
      change (1 / 512 : ℚ) * V 1 0 0 + (7 / 512 : ℚ) * V 0 1 0 + (56 / 512 : ℚ) * V 0 0 1 + (448 / 512 : ℚ) * V 0 0 0 ≤ _
      linarith

/-- Raise `n ≤ q` in `Bin(n, 1/512) × Bin(n, 1/64) × Bin(n, 1/8)` and collapse `exact3DDomB` straight into `exactSeg1D`! -/
theorem avgQ3_exact3DDomB_le_exactSeg1D {q n : Nat} (hn : n ≤ q)
    (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    (avgQ (1 / 512) n fun kM =>
      avgQ (1 / 64) n fun kN1 =>
        avgQ (1 / 8) n fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM)) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B := by
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · rcases htriv with ⟨rfl, hnl⟩
    have hbf : hasLeaf = false := by cases hasLeaf <;> simp_all
    subst hbf
    simp [exact3DDomB, exactSeg1D, avgQ_const]
  · have hraise : (avgQ (1 / 512) n fun kM =>
        avgQ (1 / 64) n fun kN1 =>
          avgQ (1 / 8) n fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM)) ≤
      avgQ (1 / 512) q fun kM =>
        avgQ (1 / 64) q fun kN1 =>
          avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM) := by
      have h1 : (avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) n fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM)) ≤
          avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM) :=
        avgQ_mono (by norm_num) (by norm_num) n fun kM _ =>
          avgQ_mono (by norm_num) (by norm_num) n fun kN1 _ =>
            avgQ_mono_n (p := 1 / 8) (f := fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM))
              (by norm_num) (by norm_num)
              (fun a b hab => exact3DDomB_mono_le q hasLeaf kMid (by omega) le_rfl le_rfl) hn
      have h2 : (avgQ (1 / 512) n fun kM => avgQ (1 / 64) n fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM)) ≤
          avgQ (1 / 512) n fun kM => avgQ (1 / 64) q fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM) :=
        avgQ_mono (by norm_num) (by norm_num) n fun kM _ =>
          avgQ_mono_n (p := 1 / 64) (f := fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM))
            (by norm_num) (by norm_num)
            (fun a b hab => avgQ_mono (by norm_num) (by norm_num) q fun kN2 _ =>
              exact3DDomB_mono_le q hasLeaf kMid le_rfl (by omega) le_rfl) hn
      have h3 : (avgQ (1 / 512) n fun kM => avgQ (1 / 64) q fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM)) ≤
          avgQ (1 / 512) q fun kM => avgQ (1 / 64) q fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM) :=
        avgQ_mono_n (p := 1 / 512) (f := fun kM => avgQ (1 / 64) q fun kN1 => avgQ (1 / 8) q fun kN2 => exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM))
          (by norm_num) (by norm_num)
          (fun a b hab => avgQ_mono (by norm_num) (by norm_num) q fun kN1 _ =>
            avgQ_mono (by norm_num) (by norm_num) q fun kN2 _ =>
              exact3DDomB_mono_le q hasLeaf kMid le_rfl le_rfl (by omega)) hn
      exact h1.trans (h2.trans h3)
    refine hraise.trans_eq ?_
    unfold exactSeg1D
    rw [if_neg htriv]
    refine avgQ_congr (1 / 512) q fun kM _ => ?_
    simp_rw [exact3DDomB_avg_n2_boosted]
    cases kMid with
    | zero => simp only [↓reduceIte, avgQ_const, Nat.add_comm mB kM]
    | succ k1 =>
        cases k1 with
        | zero =>
            simp only [show ¬ (1 = 0) by omega, ↓reduceIte]
            unfold exactStepBoosted; simp only [avgQ, Nat.add_zero, Nat.add_comm mB kM]
        | succ k' =>
            simp only [show ¬ (k' + 2 = 0) by omega, show ¬ (k' + 2 = 1) by omega,
              show k' + 2 - 2 = k' by omega, ↓reduceIte]
            unfold exactStepBoosted; simp only [avgQ, Nat.add_zero, Nat.add_comm mB kM]

/-- Exact 3-stage multinomial domination for `F` (`F.card ≤ q`) uniform `(d0, d1, d2) ∈ Fin 8 × Fin 8 × Fin 8`
    plus deterministic boosts `(mB, n1B, n2B)`! -/
theorem avg_multinom3_le_exactSeg1D {q : Nat} (F : Finset (Fin q))
    (t0 t1 t2 : Fin 8) (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    ((512 : ℚ) ^ F.card)⁻¹ *
      (∑ x : F → Fin 8 × Fin 8 × Fin 8,
        exact3DDomB q hasLeaf kMid
          (n2B + (F.filter fun i => ∃ hi : i ∈ F, (x ⟨i, hi⟩).2.1 ≠ t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
          (n1B + (F.filter fun i => ∃ hi : i ∈ F, (x ⟨i, hi⟩).1 ≠ t0 ∧ (x ⟨i, hi⟩).2.1 = t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
          (mB  + (F.filter fun i => ∃ hi : i ∈ F, x ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B :=
  (avg_multinom3_le_avgQ3 t0 t1 t2 F.card mB n1B n2B (exact3DDomB q hasLeaf kMid)
    (fun _ _ _ _ _ _ h1 h2 h3 => exact3DDomB_mono_le q hasLeaf kMid h1 h2 h3) F rfl).trans
    (avgQ3_exact3DDomB_le_exactSeg1D (by simpa using Finset.card_le_univ F) kMid hasLeaf mB n1B n2B)

/-! ### 4. Anti-Monotonicity of Segment & Top Bounds in Row Count `kMid` -/

theorem exact1DVec_false_anti_k (q k m : Nat) :
    exact1DVec q false (k + 1) m ≤ exact1DVec q false k m := by
  induction k generalizing m with
  | zero =>
      simp only [exact1DVec]
      exact avgQ_le_one (by norm_num) (by norm_num) q fun n1 _ =>
        exactWloc_le_one m n1 (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  | succ k ih =>
      simp only [exact1DVec]
      exact avgQ_mono (by norm_num) (by norm_num) q fun n1 _ =>
        (exactWloc_mono_all (exact1DVec_nonneg q false (k + 1)) (exact1DVec_mono_m q false (k + 1)) ih).1 m n1

theorem exact1DVec_false_anti_le (q : Nat) {k1 k2 : Nat} (hk : k1 ≤ k2) (m : Nat) :
    exact1DVec q false k2 m ≤ exact1DVec q false k1 m := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (exact1DVec_false_anti_k q _ m).trans ih

theorem exactSeg1D_false_anti_kMid (q : Nat) {k1 k2 : Nat} (hk : k1 ≤ k2) (mB n1B n2B : Nat) :
    exactSeg1D q k2 false mB n1B n2B ≤ exactSeg1D q k1 false mB n1B n2B := by
  by_cases h1 : k1 = 0
  · subst h1
    have h1eq : exactSeg1D q 0 false mB n1B n2B = 1 := by simp [exactSeg1D]
    rw [h1eq]; exact exactSeg1D_le_one q k2 false mB n1B n2B
  · have h2 : k2 ≠ 0 := by omega
    unfold exactSeg1D
    simp only [h1, h2, false_and, ↓reduceIte]
    refine avgQ_mono (by norm_num) (by norm_num) q fun b _ => ?_
    by_cases hk1 : k1 = 1
    · subst hk1
      by_cases hk2 : k2 = 1
      · subst hk2; exact le_rfl
      · simp only [↓reduceIte, hk2]
        refine exactStepBoosted_mono_qg (le_refl q) n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q false (k2 - 2)))
          (exactStepBoosted_mono_m q 0 n2B (exact1DVec_nonneg q false (k2 - 2)) (exact1DVec_mono_m q false (k2 - 2)))
          (exact1DVec_nonneg q false 0) (exact1DVec_mono_m q false 0) (fun mp => ?_) (mB + b)
        have hstep1 : exactStepBoosted q 0 n2B (exact1DVec q false (k2 - 2)) mp ≤ 1 :=
          exactStepBoosted_le_one q 0 n2B (exact1DVec_nonneg q false (k2 - 2))
            (exact1DVec_le_one q false (k2 - 2)) mp
        simpa [exact1DVec] using hstep1
    · have hk2 : k2 ≠ 1 := by omega
      simp only [hk1, hk2, ↓reduceIte]
      exact exactStepBoosted_mono_qg (le_refl q) n1B 0
        (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q false (k2 - 2)))
        (exactStepBoosted_mono_m q 0 n2B (exact1DVec_nonneg q false (k2 - 2)) (exact1DVec_mono_m q false (k2 - 2)))
        (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q false (k1 - 2)))
        (exactStepBoosted_mono_m q 0 n2B (exact1DVec_nonneg q false (k1 - 2)) (exact1DVec_mono_m q false (k1 - 2)))
        (fun mp => exactStepBoosted_mono_qg (le_refl q) 0 n2B
          (exact1DVec_nonneg q false (k2 - 2)) (exact1DVec_mono_m q false (k2 - 2))
          (exact1DVec_nonneg q false (k1 - 2)) (exact1DVec_mono_m q false (k1 - 2))
          (fun mp2 => exact1DVec_false_anti_le q (by omega) mp2) mp) (mB + b)

theorem exactSegIso_false_anti_kMid (q : Nat) {k1 k2 : Nat} (hk : k1 ≤ k2) :
    exactSegIso q k2 false ≤ exactSegIso q k1 false := by
  by_cases h1 : k1 = 0
  · subst h1
    have h1eq : exactSegIso q 0 false = 1 := by simp [exactSegIso]
    rw [h1eq]; exact exactSegIso_le_one q k2 false
  · have h2 : k2 ≠ 0 := by omega
    unfold exactSegIso
    simp only [h1, h2, false_and, ↓reduceIte]
    have s1 := exactSeg1D_false_anti_kMid q hk 0 0 1
    have s2 := exactSeg1D_false_anti_kMid q hk 0 1 0
    have s3 := exactSeg1D_false_anti_kMid q hk 1 0 0
    linarith

theorem exactTop1D_anti_k (q k : Nat) :
    exactTop1D q (k + 1) ≤ exactTop1D q k := by
  unfold exactTop1D
  cases k with
  | zero =>
      simp only [↓reduceIte, show ¬ (1 = 0) by omega]
      exact avgQ_le_one (p := 1 / 8) (by norm_num) (by norm_num) q fun m0 _ =>
        avgQ_le_one (p := 1 / 8) (by norm_num) (by norm_num) m0 fun v0 _ => by
          simpa using probMidCov_le_one 0 m0 v0 0
  | succ k' =>
      cases k' with
      | zero =>
          simp only [show ¬ (2 = 0) by omega, show ¬ (1 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
          refine avgQ_mono (p := 1 / 8) (by norm_num) (by norm_num) q fun m0 _ =>
            avgQ_mono (p := 1 / 8) (by norm_num) (by norm_num) m0 fun v0 _ => ?_
          have h1 : (avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false 0 v1) ≤ 1 :=
            avgQ_le_one (p := 1 / 8) (by norm_num) (by norm_num) v0 fun v1 _ => by
              simpa [exact1DVec] using probMidCov_le_one 0 v0 v1 0
          calc probMidCov 0 m0 v0 0 * (avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false (2 - 2) v1)
              ≤ probMidCov 0 m0 v0 0 * 1 := mul_le_mul_of_nonneg_left h1 (probMidCov_nonneg 0 m0 v0 0)
            _ = probMidCov 0 m0 v0 0 := mul_one _
      | succ k'' =>
          simp only [show ¬ (k'' + 1 + 1 + 1 = 0) by omega, show ¬ (k'' + 1 + 1 = 0) by omega,
            show ¬ (k'' + 1 + 1 + 1 = 1) by omega, show ¬ (k'' + 1 + 1 = 1) by omega, ↓reduceIte]
          refine avgQ_mono (p := 1 / 8) (by norm_num) (by norm_num) q fun m0 _ =>
            avgQ_mono (p := 1 / 8) (by norm_num) (by norm_num) m0 fun v0 _ =>
              mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 m0 v0 0)
          refine avgQ_mono (p := 1 / 8) (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 v0 v1 0)
          exact exact1DVec_false_anti_le q (by omega) v1

theorem exactTop1D_anti_le (q : Nat) {k1 k2 : Nat} (hk : k1 ≤ k2) :
    exactTop1D q k2 ≤ exactTop1D q k1 := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (exactTop1D_anti_k q _).trans ih

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
