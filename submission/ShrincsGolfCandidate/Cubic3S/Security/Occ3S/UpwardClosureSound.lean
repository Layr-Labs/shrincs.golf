import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSoundCert
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCore

/-!
# `Cubic3S` Upward Closure Pure-`Nat` Soundness (`UpwardClosureSound.lean`)

Proves that `UpwardCore.evalUpwardQ160 q = (tR0, t1, tRest)` is a sound `2^160`-scaled upper bound
on the exact rational upward-closure triple `(exactUcR0 q, exactUcK1 q, exactUcRest q)` and proves
all required analytic properties (`0 ≤ · ≤ 1`, `= 0` at `q = 0`, and `Monotone` in `q`) for direct
grid-certificate integration in `OccEval.lean`:
1. Arithmetic soundness (`add160_sound`, `mulNat160_sound`, `divCeilPow2_sound`, `ubAllKHit160_sound`).
2. `stepBoosted1D_sound`, `evalSeg1D160_sound`, `evalTop1D160_sound`, `evalSegIso160_sound`.
3. `exactUcR0_le_eval`, `exactUcK1_le_eval`, `exactUcRest_le_eval` + monotonicity & `q = 0` vanishing.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore
open scoped BigOperators

set_option maxHeartbeats 1500000

attribute [local irreducible] wloc160ByM lm160ByM gleaf160List bin7Row SCALE_160 SCALE_MASK

/-! ### 1. Pure-`Nat` Arithmetic & Fold Soundness Helpers -/

private theorem nat_le_div_ceil_mul' (a d : Nat) (hd : 0 < d) :
    a ≤ ((a + (d - 1)) / d) * d := by
  have h1 := Nat.div_add_mod (a + (d - 1)) d
  have h2 := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm] at h1
  omega

theorem add160_sound {x y : ℚ} {a b : Nat}
    (ha : x ≤ (a : ℚ) / SCALE_160) (hb : y ≤ (b : ℚ) / SCALE_160) :
    min 1 (x + y) ≤ (add160 a b : ℚ) / SCALE_160 := by
  unfold add160
  by_cases hle : SCALE_160 ≤ a + b
  · rw [Nat.min_eq_left hle, div_self (ne_of_gt scale160_pos_q)]
    exact min_le_left _ _
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
    exact (min_le_right _ _).trans (by
      rw [Nat.cast_add, add_div]; exact add_le_add ha hb)

theorem mulNat160_sound {x : ℚ} {c a : Nat}
    (ha : x ≤ (a : ℚ) / SCALE_160) :
    min 1 ((c : ℚ) * x) ≤ (mulNat160 c a : ℚ) / SCALE_160 := by
  unfold mulNat160
  by_cases hle : SCALE_160 ≤ c * a
  · rw [Nat.min_eq_left hle, div_self (ne_of_gt scale160_pos_q)]
    exact min_le_left _ _
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
    refine (min_le_right _ _).trans ?_
    have hmul := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) c)
    simpa [Nat.cast_mul, mul_div_assoc] using hmul

theorem divCeilPow2_sound (a sh : Nat) :
    (a : ℚ) / ((2 ^ sh : ℚ) * SCALE_160) ≤ (divCeilPow2 a sh : ℚ) / SCALE_160 := by
  unfold divCeilPow2
  by_cases h0 : sh = 0
  · subst h0; simp
  · simp only [beq_iff_eq, h0, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hpos : 0 < 2 ^ sh := by positivity
    have hceil := nat_le_div_ceil_mul' a (2 ^ sh) hpos
    rw [Nat.add_comm (2 ^ sh - 1) a]
    have hq : (a : ℚ) ≤ (((a + (2 ^ sh - 1)) / 2 ^ sh : Nat) : ℚ) * (2 ^ sh : ℚ) := by
      exact_mod_cast hceil
    have hS := scale160_pos_q
    calc (a : ℚ) / (2 ^ sh * SCALE_160)
        ≤ ((((a + (2 ^ sh - 1)) / 2 ^ sh : Nat) : ℚ) * 2 ^ sh) / (2 ^ sh * SCALE_160) :=
          div_le_div_of_nonneg_right hq (by positivity)
      _ = (((a + (2 ^ sh - 1)) / 2 ^ sh : Nat) : ℚ) / SCALE_160 := by field_simp

theorem min_scale_divCeilPow2_sound {x : ℚ} {a sh : Nat} (hx1 : x ≤ 1)
    (hx : x ≤ (a : ℚ) / ((2 ^ sh : ℚ) * SCALE_160)) :
    x ≤ ((min SCALE_160 (divCeilPow2 a sh) : Nat) : ℚ) / SCALE_160 := by
  by_cases hle : SCALE_160 ≤ divCeilPow2 a sh
  · rw [Nat.min_eq_left hle, div_self (ne_of_gt scale160_pos_q)]; exact hx1
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hx.trans (divCeilPow2_sound a sh)

theorem foldl_max_ge_init (n : Nat) (f : Nat → Nat) (init : Nat) :
    init ≤ (List.range n).foldl (fun acc i => max acc (f i)) init := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    exact ih.trans (Nat.le_max_left _ _)

theorem foldl_max_ge_elem (n : Nat) (f : Nat → Nat) (init : Nat) {k : Nat} (hk : k < n) :
    f k ≤ (List.range n).foldl (fun acc i => max acc (f i)) init := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact (ih hlt).trans (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

theorem foldl_add160_sound (n : Nat) {g : Nat → ℚ} {f : Nat → Nat}
    (hg0 : ∀ i < n, 0 ≤ g i)
    (hf : ∀ i < n, g i ≤ (f i : ℚ) / SCALE_160) :
    min 1 (∑ i ∈ Finset.range n, g i) ≤
      (((List.range n).foldl (fun acc i => add160 acc (f i)) 0 : Nat) : ℚ) / SCALE_160 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    have hprev := ih (fun i hi => hg0 i (by omega)) (fun i hi => hf i (by omega))
    have hlast := hf n (Nat.lt_succ_self n)
    have hgn : 0 ≤ g n := hg0 n (Nat.lt_succ_self n)
    have hstep : min 1 (min 1 (∑ i ∈ Finset.range n, g i) + g n) ≤
        (add160 ((List.range n).foldl (fun acc i => add160 acc (f i)) 0) (f n) : ℚ) / SCALE_160 :=
      add160_sound hprev hlast
    refine le_trans ?_ hstep
    by_cases h1 : ∑ i ∈ Finset.range n, g i ≤ 1
    · rw [min_eq_right h1]
    · rw [min_eq_left (le_of_not_ge h1)]
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]

/-! ### 2. Falling-Factorial Bound `exactFallPow` & `ubAllKHit160_sound` -/

/-- Exact rational capped falling-factorial bound `min 1 ((∏_{i < k} (q - i)) / (2^sh)^k)`. -/
def exactFallPow (q k sh : Nat) : ℚ :=
  if k = 0 then 1
  else if q < k then 0
  else min 1 ((∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) / (2 ^ sh : ℚ) ^ k)

theorem exactFallPow_nonneg (q k sh : Nat) : 0 ≤ exactFallPow q k sh := by
  unfold exactFallPow
  split_ifs
  · norm_num
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))

theorem exactFallPow_le_one (q k sh : Nat) : exactFallPow q k sh ≤ 1 := by
  unfold exactFallPow
  split_ifs
  · exact le_rfl
  · norm_num
  · exact min_le_left _ _

theorem exactFallPow_zero_of_lt {q k : Nat} (sh : Nat) (hk : 0 < k) (hlt : q < k) :
    exactFallPow q k sh = 0 := by
  unfold exactFallPow
  rw [if_neg (by omega), if_pos hlt]

theorem exactFallPow_mono_q (k sh : Nat) : Monotone (fun q => exactFallPow q k sh) := by
  intro q1 q2 hq
  dsimp only
  unfold exactFallPow
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    by_cases h1 : q1 < k
    · rw [if_pos h1]
      split_ifs
      · exact le_rfl
      · exact le_min (by norm_num) (div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    · have h2 : ¬ q2 < k := by omega
      rw [if_neg h1, if_neg h2]
      refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by exact_mod_cast Nat.sub_le_sub_right hq i

private theorem prodFall_eq (q : Nat) :
    ∀ (i acc : Nat), ubAllKHit160.prodFall q i acc = acc * ∏ j ∈ Finset.range i, (q - j) := by
  intro i
  induction i with
  | zero => intro acc; simp [ubAllKHit160.prodFall]
  | succ i ih =>
    intro acc
    simp only [ubAllKHit160.prodFall, ih, Finset.prod_range_succ]
    ring

theorem exactFallPow_le_ubAllKHit160 (q k sh : Nat) :
    exactFallPow q k sh ≤ (ubAllKHit160 q k sh : ℚ) / SCALE_160 := by
  unfold exactFallPow ubAllKHit160
  by_cases hk : k = 0
  · subst hk; simp [div_self (ne_of_gt scale160_pos_q)]
  · simp only [beq_iff_eq, hk, ↓reduceIte]
    by_cases hlt : q < k
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      set p : Nat := ubAllKHit160.prodFall q k 1
      have hp_eq : p = ∏ i ∈ Finset.range k, (q - i) := by
        dsimp only [p]; rw [prodFall_eq, one_mul]
      set v : Nat := if sh * k ≤ 160 then p <<< (160 - sh * k) else divCeilPow2 p (sh * k - 160)
      have hv_bound : (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) / (2 ^ sh : ℚ) ^ k ≤
          (v : ℚ) / SCALE_160 := by
        have hprod_cast : (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) = (p : ℚ) := by
          rw [hp_eq, Nat.cast_prod]
        rw [hprod_cast, ← pow_mul]
        dsimp only [v]
        by_cases hle : sh * k ≤ 160
        · rw [if_pos hle, Nat.shiftLeft_eq]
          have hsc : (SCALE_160 : ℚ) = (2 ^ (160 - sh * k) : ℚ) * (2 ^ (sh * k) : ℚ) := by
            rw [scale160_eq, ← pow_add, Nat.sub_add_cancel hle]; push_cast; rfl
          rw [hsc]; push_cast; field_simp; exact le_rfl
        · rw [if_neg hle]
          have hpow : (2 : ℚ) ^ (sh * k) = (2 ^ (sh * k - 160) : ℚ) * (SCALE_160 : ℚ) := by
            rw [scale160_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          exact divCeilPow2_sound p (sh * k - 160)
      by_cases hcap : SCALE_160 ≤ v
      · rw [Nat.min_eq_left hcap, div_self (ne_of_gt scale160_pos_q)]
        exact min_le_left _ _
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
        exact (min_le_right _ _).trans hv_bound

/-! ### 3. Exact 1D Vector, Boosted Step, Segment & Top Soundness -/

/-- Exact 1D matrix-power vector with configurable terminal base (`hasLeaf`). -/
def exact1DVec (q : Nat) (hasLeaf : Bool) : Nat → Nat → ℚ
  | 0, m => if hasLeaf then exactGLeaf m else 1
  | s + 1, m => avgQ (1 / 64) q fun n1 => exactWloc m n1 (exact1DVec q hasLeaf s)

theorem exact1DVec_nonneg (q : Nat) (hasLeaf : Bool) (s m : Nat) : 0 ≤ exact1DVec q hasLeaf s m := by
  induction s generalizing m with
  | zero =>
    unfold exact1DVec; split_ifs
    · exact exactGLeaf_nonneg m
    · norm_num
  | succ s ih =>
    exact avgQ_nonneg (by norm_num) (by norm_num) q fun n1 _ =>
      exactWloc_nonneg m n1 fun mp _ => ih mp

theorem exact1DVec_le_one (q : Nat) (hasLeaf : Bool) (s m : Nat) : exact1DVec q hasLeaf s m ≤ 1 := by
  induction s generalizing m with
  | zero =>
    unfold exact1DVec; split_ifs
    · exact exactGLeaf_le_one m
    · exact le_rfl
  | succ s ih =>
    exact avgQ_le_one (by norm_num) (by norm_num) q fun n1 _ =>
      exactWloc_le_one m n1 (fun mp _ => exact1DVec_nonneg q hasLeaf s mp) (fun mp _ => ih mp)

theorem exactWloc_mono_all {g1 g2 : Nat → ℚ}
    (hg1_nn : ∀ k, 0 ≤ g1 k) (hg1_m : Monotone g1) (hle : ∀ k, g1 k ≤ g2 k) :
    (∀ m n1, exactWloc m n1 g1 ≤ exactWloc m n1 g2) ∧
    (∀ m n1, exactWloc m n1 g1 ≤ exactWloc m (n1 + 1) g1) ∧
    (∀ m n1, exactWloc m n1 g1 ≤ exactWloc (m + 1) n1 g1) := by
  refine ⟨fun m n1 => ?_, fun m n1 => ?_, fun m n1 => ?_⟩
  · exact avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
      avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
        mul_le_mul_of_nonneg_left (hle (v + a)) (probMidCov_nonneg 0 m v (n1 - a))
  · refine avgQ_mono (by norm_num) (by norm_num) m fun v _ => ?_
    simp only [avgQ]
    have hA : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * g1 (v + a)) ≤
        avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - a) * g1 (v + a) :=
      avgQ_mono (by norm_num) (by norm_num) n1 fun a ha =>
        mul_le_mul_of_nonneg_right
          (by rw [show n1 + 1 - a = (n1 - a) + 1 by omega]; exact probMidCov_mono_r 0 m v (n1 - a))
          (hg1_nn (v + a))
    have hB : (avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * g1 (v + a)) ≤
        avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 + 1 - (a + 1)) * g1 (v + (a + 1)) :=
      avgQ_mono (by norm_num) (by norm_num) n1 fun a _ => by
        rw [Nat.add_sub_add_right]
        exact mul_le_mul_of_nonneg_left (hg1_m (by omega)) (probMidCov_nonneg 0 m v (n1 - a))
    linarith
  · simp only [exactWloc, avgQ]
    have hA : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * g1 (v + a)) ≤
        avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) v (n1 - a) * g1 (v + a) :=
      avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
          mul_le_mul_of_nonneg_right (probMidCov_mono_other 0 m v (n1 - a) hv) (hg1_nn (v + a))
    have hB : (avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 m v (n1 - a) * g1 (v + a)) ≤
        avgQ (1 / 8) m fun v => avgQ (1 / 8) n1 fun a => probMidCov 0 (m + 1) (v + 1) (n1 - a) * g1 (v + 1 + a) :=
      avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
        avgQ_mono (by norm_num) (by norm_num) n1 fun a _ =>
          mul_le_mul (probMidCov_mono_v 0 m v (n1 - a)) (hg1_m (by omega))
            (hg1_nn (v + a)) (probMidCov_nonneg 0 (m + 1) (v + 1) (n1 - a))
    linarith

theorem exactWloc_mono_n1 {g : Nat → ℚ} (hg0 : ∀ k, 0 ≤ g k) (hgm : Monotone g) (m : Nat) :
    Monotone (fun n1 => exactWloc m n1 g) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((exactWloc_mono_all hg0 hgm (fun _ => le_rfl)).2.1 m _)

theorem exactWloc_mono_m {g : Nat → ℚ} (hg0 : ∀ k, 0 ≤ g k) (hgm : Monotone g) (n1 : Nat) :
    Monotone (fun m => exactWloc m n1 g) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((exactWloc_mono_all hg0 hgm (fun _ => le_rfl)).2.2 _ n1)

theorem exact1DVec_mono_m (q : Nat) (hasLeaf : Bool) (s : Nat) :
    Monotone (exact1DVec q hasLeaf s) := by
  induction s with
  | zero =>
    intro a b hab; unfold exact1DVec; split_ifs
    · exact exactGLeaf_mono hab
    · exact le_rfl
  | succ s ih =>
    intro a b hab
    exact avgQ_mono (by norm_num) (by norm_num) q fun n1 _ =>
      exactWloc_mono_m (exact1DVec_nonneg q hasLeaf s) ih n1 hab

theorem exact1DVec_mono_q (hasLeaf : Bool) (s m : Nat) :
    Monotone (fun q => exact1DVec q hasLeaf s m) := by
  induction s generalizing m with
  | zero => intro _ _ _; exact le_rfl
  | succ s ih =>
    intro q1 q2 hq
    have h1 : avgQ (1 / 64) q1 (fun n1 => exactWloc m n1 (exact1DVec q1 hasLeaf s)) ≤
        avgQ (1 / 64) q1 (fun n1 => exactWloc m n1 (exact1DVec q2 hasLeaf s)) :=
      avgQ_mono (by norm_num) (by norm_num) q1 fun n1 _ =>
        (exactWloc_mono_all (exact1DVec_nonneg q1 hasLeaf s) (exact1DVec_mono_m q1 hasLeaf s)
          (fun mp => ih mp hq)).1 m n1
    have h2 : avgQ (1 / 64) q1 (fun n1 => exactWloc m n1 (exact1DVec q2 hasLeaf s)) ≤
        avgQ (1 / 64) q2 (fun n1 => exactWloc m n1 (exact1DVec q2 hasLeaf s)) :=
      avgQ_mono_n (by norm_num) (by norm_num)
        (exactWloc_mono_n1 (exact1DVec_nonneg q2 hasLeaf s) (exact1DVec_mono_m q2 hasLeaf s) m) hq
    exact h1.trans h2

private theorem iterMat1D_succ_right (ctx : Mat1D160) (s : Nat) (g : List Nat) :
    iterMat1D ctx (s + 1) g = stepMat1D ctx (iterMat1D ctx s g) := by
  induction s generalizing g with
  | zero => rfl
  | succ s ih => exact ih (stepMat1D ctx g)

theorem exact1DVec_le_iterMat1D (q n1c0 mc0 : Nat) (hasLeaf : Bool) (s : Nat) :
    let ctx := mkMat1D160 q n1c0 mc0
    let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
    ∀ m ≤ min mc0 MID_M_CAP,
      exact1DVec q hasLeaf s m ≤ ((iterMat1D ctx s gInit).getD m SCALE_160 : ℚ) / SCALE_160 := by
  dsimp only
  induction s with
  | zero =>
    intro m hm
    unfold exact1DVec iterMat1D
    cases hasLeaf with
    | true =>
      simp only [↓reduceIte, mkMat1D160, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le hm), Option.map_some, Option.getD_some]
      exact exactGLeaf_le_gleaf160 m
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mkMat1D160, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, Nat.lt_succ_of_le hm, ↓reduceIte, Option.getD_some,
        div_self (ne_of_gt scale160_pos_q)]
      exact le_rfl
  | succ s ih =>
    intro m hm
    rw [iterMat1D_succ_right]
    exact stepMat1D_sound q n1c0 mc0
      (exact1DVec_nonneg q hasLeaf s) (exact1DVec_le_one q hasLeaf s) ih m hm

private theorem stepMat1D_length (ctx : Mat1D160) (gVec : List Nat) :
    (stepMat1D ctx gVec).length = min ctx.matM.length ctx.vecT.length := by
  have hgo : ∀ (ms : List (List Nat)) (ts : List Nat),
      (stepMat1D.go gVec ms ts).length = min ms.length ts.length := by
    intro ms; induction ms with
    | nil => intro ts; cases ts <;> simp [stepMat1D.go]
    | cons _ ms ih =>
      intro ts; cases ts with
      | nil => simp [stepMat1D.go]
      | cons _ ts => simp [stepMat1D.go, ih, Nat.succ_min_succ]
  exact hgo ctx.matM ctx.vecT

theorem iterMat1D_length (q n1c0 mc0 : Nat) (hasLeaf : Bool) (s : Nat) :
    let ctx := mkMat1D160 q n1c0 mc0
    let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
    (iterMat1D ctx s gInit).length = min mc0 MID_M_CAP + 1 := by
  dsimp only
  induction s with
  | zero =>
    unfold iterMat1D; cases hasLeaf <;> simp [mkMat1D160]
  | succ s _ =>
    rw [iterMat1D_succ_right, stepMat1D_length]
    simp [mkMat1D160]

theorem exact1DVec_le_iterMat1D_all (q n1c0 mc0 : Nat) (hasLeaf : Bool) (s : Nat) :
    let ctx := mkMat1D160 q n1c0 mc0
    let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
    ∀ m, exact1DVec q hasLeaf s m ≤ ((iterMat1D ctx s gInit).getD m SCALE_160 : ℚ) / SCALE_160 := by
  dsimp only
  intro m
  by_cases hm : m ≤ min mc0 MID_M_CAP
  · exact exact1DVec_le_iterMat1D q n1c0 mc0 hasLeaf s m hm
  · have hlen := iterMat1D_length q n1c0 mc0 hasLeaf s
    have hnone : (iterMat1D (mkMat1D160 q n1c0 mc0) s
        (if hasLeaf then (mkMat1D160 q n1c0 mc0).gLeaf else List.replicate ((mkMat1D160 q n1c0 mc0).mc + 1) SCALE_160))[m]? = none :=
      List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none, div_self (ne_of_gt scale160_pos_q)]
    exact exact1DVec_le_one q hasLeaf s m

/-- Exact rational semantics of `DPCore.stepBoosted1D`. -/
def exactStepBoosted (q n1Det n2Bin8 : Nat) (g : Nat → ℚ) (m : Nat) : ℚ :=
  avgQ (1 / 64) q fun k64 => avgQ (1 / 8) n2Bin8 fun k8 => exactWloc m (n1Det + k8 + k64) g

theorem exactStepBoosted_nonneg (q n1Det n2Bin8 : Nat) {g : Nat → ℚ} (hg0 : ∀ mp, 0 ≤ g mp) (m : Nat) :
    0 ≤ exactStepBoosted q n1Det n2Bin8 g m :=
  avgQ_nonneg (by norm_num) (by norm_num) q fun _ _ =>
    avgQ_nonneg (by norm_num) (by norm_num) n2Bin8 fun _ _ => exactWloc_nonneg m _ fun mp _ => hg0 mp

theorem exactStepBoosted_le_one (q n1Det n2Bin8 : Nat) {g : Nat → ℚ}
    (hg0 : ∀ mp, 0 ≤ g mp) (hg1 : ∀ mp, g mp ≤ 1) (m : Nat) :
    exactStepBoosted q n1Det n2Bin8 g m ≤ 1 :=
  avgQ_le_one (by norm_num) (by norm_num) q fun _ _ =>
    avgQ_le_one (by norm_num) (by norm_num) n2Bin8 fun _ _ =>
      exactWloc_le_one m _ (fun mp _ => hg0 mp) (fun mp _ => hg1 mp)

theorem exactStepBoosted_mono_m (q n1Det n2Bin8 : Nat) {g : Nat → ℚ}
    (hg0 : ∀ mp, 0 ≤ g mp) (hgm : Monotone g) :
    Monotone (exactStepBoosted q n1Det n2Bin8 g) := by
  intro a b hab
  exact avgQ_mono (by norm_num) (by norm_num) q fun k64 _ =>
    avgQ_mono (by norm_num) (by norm_num) n2Bin8 fun k8 _ =>
      exactWloc_mono_m hg0 hgm (n1Det + k8 + k64) hab

theorem exactStepBoosted_mono_qg {q1 q2 : Nat} (hq : q1 ≤ q2) (n1Det n2Bin8 : Nat)
    {g1 g2 : Nat → ℚ} (hg1_nn : ∀ mp, 0 ≤ g1 mp) (hg1_m : Monotone g1)
    (hg2_nn : ∀ mp, 0 ≤ g2 mp) (hg2_m : Monotone g2) (hle : ∀ mp, g1 mp ≤ g2 mp) (m : Nat) :
    exactStepBoosted q1 n1Det n2Bin8 g1 m ≤ exactStepBoosted q2 n1Det n2Bin8 g2 m := by
  have h1 : exactStepBoosted q1 n1Det n2Bin8 g1 m ≤ exactStepBoosted q1 n1Det n2Bin8 g2 m :=
    avgQ_mono (by norm_num) (by norm_num) q1 fun k64 _ =>
      avgQ_mono (by norm_num) (by norm_num) n2Bin8 fun k8 _ =>
        (exactWloc_mono_all hg1_nn hg1_m hle).1 m (n1Det + k8 + k64)
  have h2 : exactStepBoosted q1 n1Det n2Bin8 g2 m ≤ exactStepBoosted q2 n1Det n2Bin8 g2 m :=
    avgQ_mono_n (by norm_num) (by norm_num)
      (fun a b hab => avgQ_mono (by norm_num) (by norm_num) n2Bin8 fun k8 _ =>
        exactWloc_mono_n1 hg2_nn hg2_m m (by omega)) hq
  exact h1.trans h2

/-- Soundness of `DPCore.stepBoosted1D` (matches `DPCore.lean:309-340`), for ALL `m : Nat`! -/
theorem stepBoosted1D_sound (q n1c0 mc0 n1Det n2Bin8 : Nat) {g : Nat → ℚ} {gVec : List Nat}
    (hg0 : ∀ mp, 0 ≤ g mp) (hg1 : ∀ mp, g mp ≤ 1)
    (hgv : ∀ mp, g mp ≤ (gVec.getD mp SCALE_160 : ℚ) / SCALE_160) :
    ∀ m, exactStepBoosted q n1Det n2Bin8 g m ≤
        ((stepBoosted1D (mkMat1D160 q n1c0 mc0) gVec n1Det n2Bin8).getD m SCALE_160 : ℚ) / SCALE_160 := by
  intro m
  by_cases hm : m ≤ min mc0 MID_M_CAP
  swap
  · have hlen : (stepBoosted1D (mkMat1D160 q n1c0 mc0) gVec n1Det n2Bin8).length = min mc0 MID_M_CAP + 1 := by
      unfold stepBoosted1D; simp [mkMat1D160]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        div_self (ne_of_gt scale160_pos_q)]
    exact exactStepBoosted_le_one q n1Det n2Bin8 hg0 hg1 m
  set ctx := mkMat1D160 q n1c0 mc0
  set mc := min mc0 MID_M_CAP
  set n1c := min n1c0 MID_R_CAP
  set p8 := binomPtsPow2 n2Bin8 3
  -- Exact spec of inner loop `go8`
  have hgo8_spec : ∀ (k64 pk64 k8 : Nat) (ps8 : List Nat) (aP : List Nat) (aT : Nat),
      aP.length = n1c + 1 →
      let res := stepBoosted1D.go64.go8 ctx n1Det k64 pk64 k8 ps8 aP aT
      res.1.length = n1c + 1 ∧
      (∀ t ≤ n1c, res.1.getD t 0 = aP.getD t 0 +
        ∑ j ∈ Finset.range ps8.length, if n1Det + (k8 + j) + k64 = t then pk64 * ps8.getD j 0 else 0) ∧
      res.2 = aT + ∑ j ∈ Finset.range ps8.length, if n1Det + (k8 + j) + k64 ≤ n1c then 0 else pk64 * ps8.getD j 0 := by
    intro k64 pk64 k8 ps8
    induction ps8 generalizing k8 with
    | nil =>
      intro aP aT hlen
      simp [stepBoosted1D.go64.go8, hlen]
    | cons pk8 ps8' ih =>
      intro aP aT hlen
      simp only [stepBoosted1D.go64.go8]
      by_cases htot : n1Det + k8 + k64 ≤ n1c
      · have htot' : n1Det + k8 + k64 ≤ ctx.n1c := htot
        rw [if_pos htot']
        have hlen' : (aP.modify (n1Det + k8 + k64) (· + pk64 * pk8)).length = n1c + 1 := by
          simpa using hlen
        have hrec := ih (k8 + 1) _ aT hlen'
        refine ⟨hrec.1, fun t ht => ?_, ?_⟩
        · rw [hrec.2.1 t ht, List.length_cons, Finset.sum_range_succ']
          have hmod : (aP.modify (n1Det + k8 + k64) (· + pk64 * pk8)).getD t 0 =
              aP.getD t 0 + if n1Det + (k8 + 0) + k64 = t then pk64 * pk8 else 0 := by
            have hlt : t < aP.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hlt]
            by_cases heq : n1Det + k8 + k64 = t
            · subst heq; simp
            · have hne : t ≠ n1Det + k8 + k64 := Ne.symm heq
              simp [heq]
          rw [hmod]
          have h0 : (if n1Det + (k8 + 0) + k64 = t then pk64 * (pk8 :: ps8').getD 0 0 else 0) =
              if n1Det + (k8 + 0) + k64 = t then pk64 * pk8 else 0 := rfl
          have hsum_eq : (∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + 1 + x) + k64 = t then pk64 * ps8'.getD x 0 else 0) =
            ∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + (x + 1)) + k64 = t then pk64 * (pk8 :: ps8').getD (x + 1) 0 else 0 :=
            Finset.sum_congr rfl fun x _ => by rw [show k8 + 1 + x = k8 + (x + 1) by omega]; rfl
          rw [h0, hsum_eq]; omega
        · rw [hrec.2.2, List.length_cons, Finset.sum_range_succ']
          have h0 : (if n1Det + (k8 + 0) + k64 ≤ n1c then 0 else pk64 * (pk8 :: ps8').getD 0 0) = 0 := by
            rw [Nat.add_zero, if_pos htot]
          have hsum_eq : (∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + 1 + x) + k64 ≤ n1c then 0 else pk64 * ps8'.getD x 0) =
            ∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + (x + 1)) + k64 ≤ n1c then 0 else pk64 * (pk8 :: ps8').getD (x + 1) 0 :=
            Finset.sum_congr rfl fun x _ => by rw [show k8 + 1 + x = k8 + (x + 1) by omega]; rfl
          rw [h0, hsum_eq, Nat.add_zero]
      · have htot' : ¬ n1Det + k8 + k64 ≤ ctx.n1c := htot
        rw [if_neg htot']
        have hrec := ih (k8 + 1) aP (aT + pk64 * pk8) hlen
        refine ⟨hrec.1, fun t ht => ?_, ?_⟩
        · rw [hrec.2.1 t ht, List.length_cons, Finset.sum_range_succ']
          have hne : n1Det + (k8 + 0) + k64 ≠ t := by omega
          rw [if_neg hne, Nat.add_zero]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by rw [show k8 + 1 + x = k8 + (x + 1) by omega]; rfl
        · rw [hrec.2.2, List.length_cons, Finset.sum_range_succ']
          have h0 : (if n1Det + (k8 + 0) + k64 ≤ n1c then 0 else pk64 * (pk8 :: ps8').getD 0 0) = pk64 * pk8 := by
            rw [Nat.add_zero, if_neg htot]; rfl
          have hsum_eq : (∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + 1 + x) + k64 ≤ n1c then 0 else pk64 * ps8'.getD x 0) =
            ∑ x ∈ Finset.range ps8'.length,
              if n1Det + (k8 + (x + 1)) + k64 ≤ n1c then 0 else pk64 * (pk8 :: ps8').getD (x + 1) 0 :=
            Finset.sum_congr rfl fun x _ => by rw [show k8 + 1 + x = k8 + (x + 1) by omega]; rfl
          rw [h0, hsum_eq]; omega
  -- Exact spec of outer loop `go64`
  have hgo64_spec : ∀ (k64 : Nat) (ps64 : List Nat) (accP : List Nat) (accT : Nat),
      accP.length = n1c + 1 →
      let res := stepBoosted1D.go64 ctx n1Det p8 k64 ps64 accP accT
      res.1.length = n1c + 1 ∧
      (∀ t ≤ n1c, res.1.getD t 0 = div160 (accP.getD t 0 +
        ∑ i ∈ Finset.range ps64.length, ∑ j ∈ Finset.range p8.length,
          if n1Det + j + (k64 + i) = t then ps64.getD i 0 * p8.getD j 0 else 0)) ∧
      res.2 = div160 (accT + ∑ i ∈ Finset.range ps64.length, ∑ j ∈ Finset.range p8.length,
        if n1Det + j + (k64 + i) ≤ n1c then 0 else ps64.getD i 0 * p8.getD j 0) := by
    intro k64 ps64
    induction ps64 generalizing k64 with
    | nil =>
      intro accP accT hlen
      refine ⟨by simp [stepBoosted1D.go64, hlen], fun t ht => ?_, by simp [stepBoosted1D.go64]⟩
      have hlt : t < accP.length := by omega
      simp [stepBoosted1D.go64, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    | cons pk64 ps64' ih =>
      intro accP accT hlen
      simp only [stepBoosted1D.go64]
      have h8 := hgo8_spec k64 pk64 0 p8 accP accT hlen
      set res8 := stepBoosted1D.go64.go8 ctx n1Det k64 pk64 0 p8 accP accT
      have hrec := ih (k64 + 1) res8.1 res8.2 h8.1
      refine ⟨hrec.1, fun t ht => ?_, ?_⟩
      · rw [hrec.2.1 t ht, h8.2.1 t ht, List.length_cons, Finset.sum_range_succ']
        congr 1
        have h0 : (∑ j ∈ Finset.range p8.length, if n1Det + (0 + j) + k64 = t then pk64 * p8.getD j 0 else 0) =
            ∑ j ∈ Finset.range p8.length, if n1Det + j + (k64 + 0) = t then (pk64 :: ps64').getD 0 0 * p8.getD j 0 else 0 :=
          Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add, Nat.add_zero]; rfl
        have hsum_eq : (∑ x ∈ Finset.range ps64'.length, ∑ j ∈ Finset.range p8.length,
            if n1Det + j + (k64 + 1 + x) = t then ps64'.getD x 0 * p8.getD j 0 else 0) =
          ∑ x ∈ Finset.range ps64'.length, ∑ j ∈ Finset.range p8.length,
            if n1Det + j + (k64 + (x + 1)) = t then (pk64 :: ps64').getD (x + 1) 0 * p8.getD j 0 else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
            rw [show k64 + 1 + x = k64 + (x + 1) by omega]; rfl
        rw [h0, hsum_eq]; omega
      · rw [hrec.2.2, h8.2.2, List.length_cons, Finset.sum_range_succ']
        congr 1
        have h0 : (∑ j ∈ Finset.range p8.length, if n1Det + (0 + j) + k64 ≤ n1c then 0 else pk64 * p8.getD j 0) =
            ∑ j ∈ Finset.range p8.length, if n1Det + j + (k64 + 0) ≤ n1c then 0 else (pk64 :: ps64').getD 0 0 * p8.getD j 0 :=
          Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add, Nat.add_zero]; rfl
        have hsum_eq : (∑ x ∈ Finset.range ps64'.length, ∑ j ∈ Finset.range p8.length,
            if n1Det + j + (k64 + 1 + x) ≤ n1c then 0 else ps64'.getD x 0 * p8.getD j 0) =
          ∑ x ∈ Finset.range ps64'.length, ∑ j ∈ Finset.range p8.length,
            if n1Det + j + (k64 + (x + 1)) ≤ n1c then 0 else (pk64 :: ps64').getD (x + 1) 0 * p8.getD j 0 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
            rw [show k64 + 1 + x = k64 + (x + 1) by omega]; rfl
        rw [h0, hsum_eq]; omega
  -- Exact spec of final loop `goN1`
  have hgoN1_spec : ∀ (n1 : Nat) (ps : List Nat) (acc : Nat),
      stepBoosted1D.goN1 gVec m n1 ps acc =
        div160 (acc + ∑ k ∈ Finset.range ps.length,
          if ps.getD k 0 = 0 then 0 else
            div160 (zipDotTail (wloc160Pair m (n1 + k)).1 gVec (SCALE_160 * (wloc160Pair m (n1 + k)).2)) *
              ps.getD k 0) := by
    intro n1 ps
    induction ps generalizing n1 with
    | nil => intro acc; simp [stepBoosted1D.goN1]
    | cons pn1 ps' ih =>
      intro acc
      by_cases hz : pn1 = 0
      · have hst : stepBoosted1D.goN1 gVec m n1 (pn1 :: ps') acc = stepBoosted1D.goN1 gVec m (n1 + 1) ps' acc := by
          conv_lhs => unfold stepBoosted1D.goN1
          simp [hz]
        rw [hst, ih, List.length_cons, Finset.sum_range_succ']
        congr 1
        have h0 : (if (pn1 :: ps').getD 0 0 = 0 then 0 else
            div160 (zipDotTail (wloc160Pair m (n1 + 0)).1 gVec (SCALE_160 * (wloc160Pair m (n1 + 0)).2)) *
              (pn1 :: ps').getD 0 0) = 0 := by simp [hz]
        have hsum : (∑ x ∈ Finset.range ps'.length,
            if ps'.getD x 0 = 0 then 0 else
              div160 (zipDotTail (wloc160Pair m (n1 + 1 + x)).1 gVec (SCALE_160 * (wloc160Pair m (n1 + 1 + x)).2)) *
                ps'.getD x 0) =
          ∑ x ∈ Finset.range ps'.length,
            if (pn1 :: ps').getD (x + 1) 0 = 0 then 0 else
              div160 (zipDotTail (wloc160Pair m (n1 + (x + 1))).1 gVec (SCALE_160 * (wloc160Pair m (n1 + (x + 1))).2)) *
                (pn1 :: ps').getD (x + 1) 0 :=
          Finset.sum_congr rfl fun x _ => by rw [show n1 + 1 + x = n1 + (x + 1) by omega]; rfl
        rw [hsum, h0, Nat.add_zero]
      · have hst : stepBoosted1D.goN1 gVec m n1 (pn1 :: ps') acc =
            stepBoosted1D.goN1 gVec m (n1 + 1) ps'
              (acc + div160 (zipDotTail (wloc160Pair m n1).1 gVec (SCALE_160 * (wloc160Pair m n1).2)) * pn1) := by
          conv_lhs => unfold stepBoosted1D.goN1
          simp [hz]
        rw [hst, ih, List.length_cons, Finset.sum_range_succ']
        congr 1
        have h0 : (if (pn1 :: ps').getD 0 0 = 0 then 0 else
            div160 (zipDotTail (wloc160Pair m (n1 + 0)).1 gVec (SCALE_160 * (wloc160Pair m (n1 + 0)).2)) *
              (pn1 :: ps').getD 0 0) =
            div160 (zipDotTail (wloc160Pair m n1).1 gVec (SCALE_160 * (wloc160Pair m n1).2)) * pn1 := by
          simp [hz]
        have hsum : (∑ x ∈ Finset.range ps'.length,
            if ps'.getD x 0 = 0 then 0 else
              div160 (zipDotTail (wloc160Pair m (n1 + 1 + x)).1 gVec (SCALE_160 * (wloc160Pair m (n1 + 1 + x)).2)) *
                ps'.getD x 0) =
          ∑ x ∈ Finset.range ps'.length,
            if (pn1 :: ps').getD (x + 1) 0 = 0 then 0 else
              div160 (zipDotTail (wloc160Pair m (n1 + (x + 1))).1 gVec (SCALE_160 * (wloc160Pair m (n1 + (x + 1))).2)) *
                (pn1 :: ps').getD (x + 1) 0 :=
          Finset.sum_congr rfl fun x _ => by rw [show n1 + 1 + x = n1 + (x + 1) by omega]; rfl
        rw [hsum, h0, Nat.add_assoc, Nat.add_comm (_ * pn1)]
  -- Unpack stepBoosted1D at index m ≤ mc
  have hres := hgo64_spec 0 ctx.p64 (List.replicate (n1c + 1) 0) (SCALE_160 * ctx.tail64) (by simp)
  set pair := stepBoosted1D.go64 ctx n1Det p8 0 ctx.p64 (List.replicate (n1c + 1) 0) (SCALE_160 * ctx.tail64)
  have hget : (stepBoosted1D ctx gVec n1Det n2Bin8).getD m SCALE_160 =
      stepBoosted1D.goN1 gVec m 0 pair.1 (SCALE_160 * pair.2) := by
    unfold stepBoosted1D
    have hmc_eq : ctx.mc = mc := rfl
    have hn1c_eq : ctx.n1c = n1c := rfl
    rw [hmc_eq, hn1c_eq]
    dsimp only [p8, pair]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hm), Option.map_some, Option.getD_some]
  rw [hget, hgoN1_spec, hres.1]
  apply div160_sound (exactStepBoosted_le_one q n1Det n2Bin8 hg0 hg1 m)
  -- Define exact probabilities p64e and p8e
  let p64e : Nat → ℚ := fun k => (Nat.choose q k : ℚ) * (1 / 64 : ℚ) ^ k * (1 - 1 / 64 : ℚ) ^ (q - k)
  let p8e  : Nat → ℚ := fun k => (Nat.choose n2Bin8 k : ℚ) * (1 / 8 : ℚ) ^ k * (1 - 1 / 8 : ℚ) ^ (n2Bin8 - k)
  have hp64e_nn : ∀ k, 0 ≤ p64e k := fun k => by dsimp only [p64e]; positivity
  have hp8e_nn  : ∀ k, 0 ≤ p8e k  := fun k => by dsimp only [p8e]; positivity
  have hp8e_sum : ∑ j ∈ Finset.range (n2Bin8 + 1), p8e j = 1 := by
    have h := avgQ_eq_sum (1 / 8 : ℚ) n2Bin8 (fun _ => 1)
    rw [avgQ_const] at h; simpa [p8e] using h.symm
  have hp64e_sum : ∑ i ∈ Finset.range (q + 1), p64e i = 1 := by
    have h := avgQ_eq_sum (1 / 64 : ℚ) q (fun _ => 1)
    rw [avgQ_const] at h; simpa [p64e] using h.symm
  have hp64_eq : ctx.p64 = (binomPtsPow2 q 6).take (min q n1c + 1) ∧
      ctx.tail64 = min SCALE_160 ((binomPtsPow2 q 6).drop (min q n1c + 1)).sum := by
    simp [ctx, mkMat1D160, splitSumTail_eq, n1c]
  have hp64_len : ctx.p64.length = min q n1c + 1 := by
    rw [hp64_eq.1, List.length_take, binomPtsPow2_length]; omega
  have hp8_len : p8.length = n2Bin8 + 1 := binomPtsPow2_length n2Bin8 3
  have hp64_le : ∀ i ≤ min q n1c, p64e i ≤ (ctx.p64.getD i 0 : ℚ) / SCALE_160 := by
    intro i hi
    have hget64 : ctx.p64.getD i 0 = (binomPtsPow2 q 6).getD i 0 := by
      rw [hp64_eq.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega)]
    rw [hget64]
    have h := binomPtsPow2_sound q 6 i (by omega) (by omega)
    simpa [p64e, show (2 : ℚ) ^ 6 = 64 by norm_num] using h
  have hp8_le : ∀ j ≤ n2Bin8, p8e j ≤ (p8.getD j 0 : ℚ) / SCALE_160 := by
    intro j hj
    have h := binomPtsPow2_sound n2Bin8 3 j (by omega) hj
    simpa [p8e, show (2 : ℚ) ^ 3 = 8 by norm_num] using h
  -- Define exact merged probabilities qP t (t ≤ n1c) and qT (tail)
  let qP : Nat → ℚ := fun t =>
    ∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
      if n1Det + j + i = t then p64e i * p8e j else 0
  let qT : ℚ :=
    (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) +
    ∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
      if n1Det + j + i ≤ n1c then 0 else p64e i * p8e j
  have hqP_nn : ∀ t, 0 ≤ qP t := fun t =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hp64e_nn i) (hp8e_nn j)
      · exact le_rfl
  have hqP_le1 : ∀ t, qP t ≤ 1 := by
    intro t
    calc qP t ≤ ∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1), p64e i * p8e j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hp64e_nn i) (hp8e_nn j)
      _ = ∑ i ∈ Finset.range (min q n1c + 1), p64e i :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hp8e_sum, mul_one]
      _ ≤ ∑ i ∈ Finset.range (q + 1), p64e i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hp64e_nn _
      _ = 1 := hp64e_sum
  have hqT_le1 : qT ≤ 1 := by
    have hsplit_q : q + 1 = (min q n1c + 1) + (q - min q n1c) := by omega
    have h1 : (∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
          if n1Det + j + i ≤ n1c then 0 else p64e i * p8e j) ≤
        ∑ i ∈ Finset.range (min q n1c + 1), p64e i := by
      calc _ ≤ ∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1), p64e i * p8e j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              split_ifs
              · exact mul_nonneg (hp64e_nn i) (hp8e_nn j)
              · exact le_rfl
        _ = ∑ i ∈ Finset.range (min q n1c + 1), p64e i :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hp8e_sum, mul_one]
    calc qT ≤ (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) +
              ∑ i ∈ Finset.range (min q n1c + 1), p64e i := add_le_add le_rfl h1
      _ = (∑ i ∈ Finset.range (min q n1c + 1), p64e i) +
              ∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d) := add_comm _ _
      _ = ∑ i ∈ Finset.range (q + 1), p64e i := by
          symm; rw [hsplit_q]; exact Finset.sum_range_add p64e (min q n1c + 1) (q - min q n1c)
      _ = 1 := hp64e_sum
  have hqP_bound : ∀ t ≤ n1c, qP t ≤ (pair.1.getD t 0 : ℚ) / SCALE_160 := by
    intro t ht
    rw [hres.2.1 t ht, hp64_len, hp8_len]
    have hrep0 : (List.replicate (n1c + 1) 0).getD t 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le ht]
    rw [hrep0, Nat.zero_add]
    apply div160_sound (hqP_le1 t)
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hi' : i ≤ min q n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ n2Bin8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.zero_add]
    split_ifs
    · have hm := mul_le_mul (hp64_le i hi') (hp8_le j hj') (hp8e_nn j) (by positivity)
      simpa [Nat.cast_mul, div_mul_div_comm] using hm
    · simp
  have htail64_le : (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) ≤
      (ctx.tail64 : ℚ) / SCALE_160 := by
    rw [hp64_eq.2]
    by_cases hcap : SCALE_160 ≤ ((binomPtsPow2 q 6).drop (min q n1c + 1)).sum
    · rw [Nat.min_eq_left hcap, div_self (ne_of_gt scale160_pos_q)]
      have hsplit_q : q + 1 = (min q n1c + 1) + (q - min q n1c) := by omega
      have hle : (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d)) ≤
          ∑ i ∈ Finset.range (q + 1), p64e i := by
        rw [hsplit_q, Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hp64e_nn _)
      exact hle.trans (le_of_eq hp64e_sum)
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
      have hlist_sum : ∀ (l : List Nat), l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          have h0 : (x :: xs).getD 0 0 = x := rfl
          have hs : (∑ k ∈ Finset.range xs.length, (x :: xs).getD (k + 1) 0) =
              ∑ k ∈ Finset.range xs.length, xs.getD k 0 := Finset.sum_congr rfl fun _ _ => rfl
          rw [h0, hs]; omega
      have hdrop_eq : ((binomPtsPow2 q 6).drop (min q n1c + 1)).sum =
          ∑ d ∈ Finset.range (q - min q n1c), (binomPtsPow2 q 6).getD (min q n1c + 1 + d) 0 := by
        have hlen : ((binomPtsPow2 q 6).drop (min q n1c + 1)).length = q - min q n1c := by
          rw [List.length_drop, binomPtsPow2_length]; omega
        rw [hlist_sum, hlen]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hdrop_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' : min q n1c + 1 + d ≤ q := by have := Finset.mem_range.mp hd; omega
      have h := binomPtsPow2_sound q 6 (min q n1c + 1 + d) (by omega) hd'
      simpa [p64e, show (2 : ℚ) ^ 6 = 64 by norm_num] using h
  have hqT_bound : qT ≤ (pair.2 : ℚ) / SCALE_160 := by
    rw [hres.2.2, hp64_len, hp8_len]
    apply div160_sound hqT_le1
    rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
    refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
    · calc (∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d))
          ≤ (ctx.tail64 : ℚ) / SCALE_160 := htail64_le
        _ = ((SCALE_160 * ctx.tail64 : Nat) : ℚ) / (SCALE_160 * SCALE_160) := by push_cast; field_simp
    · rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hi' : i ≤ min q n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ n2Bin8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.zero_add]
      split_ifs
      · simp
      · have hm := mul_le_mul (hp64_le i hi') (hp8_le j hj') (hp8e_nn j) (by positivity)
        simpa [Nat.cast_mul, div_mul_div_comm] using hm
  -- Step 3: Split exactStepBoosted into qT + ∑_{t ≤ n1c} qP t * exactWloc m t g
  have hsplit_q : q + 1 = (min q n1c + 1) + (q - min q n1c) := by omega
  have hLHS : exactStepBoosted q n1Det n2Bin8 g m ≤
      qT + ∑ t ∈ Finset.range (n1c + 1), qP t * exactWloc m t g := by
    unfold exactStepBoosted
    rw [avgQ_eq_sum]
    simp_rw [avgQ_eq_sum, Finset.mul_sum]
    rw [hsplit_q, Finset.sum_range_add]
    have hhi : (∑ d ∈ Finset.range (q - min q n1c), ∑ j ∈ Finset.range (n2Bin8 + 1),
          p64e (min q n1c + 1 + d) * (p8e j * exactWloc m (n1Det + j + (min q n1c + 1 + d)) g)) ≤
        ∑ d ∈ Finset.range (q - min q n1c), p64e (min q n1c + 1 + d) := by
      refine Finset.sum_le_sum fun d _ => ?_
      calc (∑ j ∈ Finset.range (n2Bin8 + 1),
              p64e (min q n1c + 1 + d) * (p8e j * exactWloc m (n1Det + j + (min q n1c + 1 + d)) g))
          ≤ ∑ j ∈ Finset.range (n2Bin8 + 1), p64e (min q n1c + 1 + d) * p8e j :=
            Finset.sum_le_sum fun j _ => by
              have hw1 := exactWloc_le_one m (n1Det + j + (min q n1c + 1 + d)) (fun mp _ => hg0 mp) (fun mp _ => hg1 mp)
              have hm1 : p8e j * exactWloc m (n1Det + j + (min q n1c + 1 + d)) g ≤ p8e j := by
                simpa using mul_le_mul_of_nonneg_left hw1 (hp8e_nn j)
              exact mul_le_mul_of_nonneg_left hm1 (hp64e_nn _)
        _ = p64e (min q n1c + 1 + d) := by rw [← Finset.mul_sum, hp8e_sum, mul_one]
    have hlo : (∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
          p64e i * (p8e j * exactWloc m (n1Det + j + i) g)) ≤
        (∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
          if n1Det + j + i ≤ n1c then 0 else p64e i * p8e j) +
        ∑ t ∈ Finset.range (n1c + 1), qP t * exactWloc m t g := by
      have hre : (∑ t ∈ Finset.range (n1c + 1), qP t * exactWloc m t g) =
          ∑ i ∈ Finset.range (min q n1c + 1), ∑ j ∈ Finset.range (n2Bin8 + 1),
            if n1Det + j + i ≤ n1c then p64e i * (p8e j * exactWloc m (n1Det + j + i) g) else 0 := by
        simp_rw [qP, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hle : n1Det + j + i ≤ n1c
        · rw [if_pos hle, Finset.sum_eq_single (n1Det + j + i)]
          · rw [if_pos rfl]; ring
          · intro t _ hne; rw [if_neg (Ne.symm hne), zero_mul]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [if_neg hle]
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht' : t ≤ n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [if_neg (by omega), zero_mul]
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hle : n1Det + j + i ≤ n1c
      · rw [if_pos hle, if_pos hle, zero_add]
      · rw [if_neg hle, if_neg hle, add_zero]
        have hw1 := exactWloc_le_one m (n1Det + j + i) (fun mp _ => hg0 mp) (fun mp _ => hg1 mp)
        have hm1 : p8e j * exactWloc m (n1Det + j + i) g ≤ p8e j := by
          simpa using mul_le_mul_of_nonneg_left hw1 (hp8e_nn j)
        exact mul_le_mul_of_nonneg_left hm1 (hp64e_nn i)
    exact (add_le_add hlo hhi).trans_eq (by dsimp only [qT]; ring)
  -- Step 4: Bound each term `qP t * exactWloc m t g`!
  have hterm : ∀ t ∈ Finset.range (n1c + 1),
      qP t * exactWloc m t g ≤
        ((if pair.1.getD t 0 = 0 then 0 else
            div160 (zipDotTail (wloc160Pair m (0 + t)).1 gVec
              (SCALE_160 * (wloc160Pair m (0 + t)).2)) * pair.1.getD t 0 : Nat) : ℚ) / (SCALE_160 * SCALE_160) := by
    intro t ht
    have ht' : t ≤ n1c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hqp := hqP_bound t ht'
    by_cases hz : pair.1.getD t 0 = 0
    · rw [if_pos hz]
      have hq0 : qP t = 0 := by
        rw [hz] at hqp; norm_num at hqp
        linarith [hqP_nn t]
      simp [hq0]
    · rw [if_neg hz, Nat.zero_add]
      have hw := exactWloc_le_wloc160 m t (fun mp _ => hg0 mp) (fun mp _ => hg1 mp) (fun mp _ => hgv mp)
      have hmul := mul_le_mul hqp hw (exactWloc_nonneg m t fun mp _ => hg0 mp) (by positivity)
      simpa [Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul
  calc exactStepBoosted q n1Det n2Bin8 g m
      ≤ qT + ∑ t ∈ Finset.range (n1c + 1), qP t * exactWloc m t g := hLHS
    _ ≤ (pair.2 : ℚ) / SCALE_160 +
        ∑ t ∈ Finset.range (n1c + 1),
          ((if pair.1.getD t 0 = 0 then 0 else
              div160 (zipDotTail (wloc160Pair m (0 + t)).1 gVec
                (SCALE_160 * (wloc160Pair m (0 + t)).2)) * pair.1.getD t 0 : Nat) : ℚ) / (SCALE_160 * SCALE_160) :=
        add_le_add hqT_bound (Finset.sum_le_sum hterm)
    _ = ((SCALE_160 * pair.2 + ∑ t ∈ Finset.range (n1c + 1),
          if pair.1.getD t 0 = 0 then 0 else
            div160 (zipDotTail (wloc160Pair m (0 + t)).1 gVec
              (SCALE_160 * (wloc160Pair m (0 + t)).2)) * pair.1.getD t 0 : Nat) : ℚ) / (SCALE_160 * SCALE_160) := by
        rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
        congr 1; push_cast; field_simp

/-! ### 4. Exact Segment (`exactSeg1D`), Top (`exactTop1D`), and Isolated (`exactSegIso`) Soundness -/

/-- Exact rational semantics of `DPCore.evalSeg1D160`. -/
def exactSeg1D (q kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) : ℚ :=
  if kMid = 0 ∧ !hasLeaf then 1
  else
    let gTop : Nat → ℚ :=
      if kMid = 0 then exact1DVec q hasLeaf 0
      else if kMid = 1 then exactStepBoosted q n1B 0 (exact1DVec q hasLeaf 0)
      else exactStepBoosted q n1B 0 (exactStepBoosted q 0 n2B (exact1DVec q hasLeaf (kMid - 2)))
    avgQ (1 / 512) q fun b => gTop (mB + b)

theorem exactSeg1D_nonneg (q kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    0 ≤ exactSeg1D q kMid hasLeaf mB n1B n2B := by
  unfold exactSeg1D
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · rw [if_pos htriv]; norm_num
  · rw [if_neg htriv]
    refine avgQ_nonneg (by norm_num) (by norm_num) q fun b _ => ?_
    by_cases hk0 : kMid = 0
    · simp only [hk0, ↓reduceIte]; exact exact1DVec_nonneg q hasLeaf 0 _
    · by_cases hk1 : kMid = 1
      · simp only [hk1, ↓reduceIte]
        exact exactStepBoosted_nonneg q n1B 0 (exact1DVec_nonneg q hasLeaf 0) _
      · simp only [hk0, hk1, ↓reduceIte]
        exact exactStepBoosted_nonneg q n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))) _

theorem exactSeg1D_le_one (q kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    exactSeg1D q kMid hasLeaf mB n1B n2B ≤ 1 := by
  unfold exactSeg1D
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · rw [if_pos htriv]
  · rw [if_neg htriv]
    refine avgQ_le_one (by norm_num) (by norm_num) q fun b _ => ?_
    by_cases hk0 : kMid = 0
    · simp only [hk0, ↓reduceIte]; exact exact1DVec_le_one q hasLeaf 0 _
    · by_cases hk1 : kMid = 1
      · simp only [hk1, ↓reduceIte]
        exact exactStepBoosted_le_one q n1B 0 (exact1DVec_nonneg q hasLeaf 0)
          (exact1DVec_le_one q hasLeaf 0) _
      · simp only [hk0, hk1, ↓reduceIte]
        exact exactStepBoosted_le_one q n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2)))
          (exactStepBoosted_le_one q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))
            (exact1DVec_le_one q hasLeaf (kMid - 2))) _

theorem exactSeg1D_mono_q (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    Monotone (fun q => exactSeg1D q kMid hasLeaf mB n1B n2B) := by
  intro q1 q2 hq
  dsimp only
  unfold exactSeg1D
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · rw [if_pos htriv, if_pos htriv]
  · rw [if_neg htriv, if_neg htriv]
    dsimp only
    by_cases hk0 : kMid = 0
    · simp only [hk0, ↓reduceIte]
      have h1 : avgQ (1 / 512) q1 (fun b => exact1DVec q1 hasLeaf 0 (mB + b)) ≤
          avgQ (1 / 512) q1 (fun b => exact1DVec q2 hasLeaf 0 (mB + b)) :=
        avgQ_mono (by norm_num) (by norm_num) q1 fun b _ => exact1DVec_mono_q hasLeaf 0 (mB + b) hq
      have h2 : avgQ (1 / 512) q1 (fun b => exact1DVec q2 hasLeaf 0 (mB + b)) ≤
          avgQ (1 / 512) q2 (fun b => exact1DVec q2 hasLeaf 0 (mB + b)) :=
        avgQ_mono_n (p := 1 / 512) (by norm_num) (by norm_num)
          (fun a b hab => exact1DVec_mono_m q2 hasLeaf 0 (by omega)) hq
      exact h1.trans h2
    · by_cases hk1 : kMid = 1
      · simp only [hk1, ↓reduceIte]
        have h1 : avgQ (1 / 512) q1 (fun b => exactStepBoosted q1 n1B 0 (exact1DVec q1 hasLeaf 0) (mB + b)) ≤
            avgQ (1 / 512) q1 (fun b => exactStepBoosted q2 n1B 0 (exact1DVec q2 hasLeaf 0) (mB + b)) :=
          avgQ_mono (by norm_num) (by norm_num) q1 fun b _ =>
            exactStepBoosted_mono_qg hq n1B 0 (exact1DVec_nonneg q1 hasLeaf 0) (exact1DVec_mono_m q1 hasLeaf 0)
              (exact1DVec_nonneg q2 hasLeaf 0) (exact1DVec_mono_m q2 hasLeaf 0)
              (fun mp => exact1DVec_mono_q hasLeaf 0 mp hq) (mB + b)
        have h2 : avgQ (1 / 512) q1 (fun b => exactStepBoosted q2 n1B 0 (exact1DVec q2 hasLeaf 0) (mB + b)) ≤
            avgQ (1 / 512) q2 (fun b => exactStepBoosted q2 n1B 0 (exact1DVec q2 hasLeaf 0) (mB + b)) :=
          avgQ_mono_n (p := 1 / 512) (by norm_num) (by norm_num)
            (fun a b hab => exactStepBoosted_mono_m q2 n1B 0 (exact1DVec_nonneg q2 hasLeaf 0)
              (exact1DVec_mono_m q2 hasLeaf 0) (by omega)) hq
        exact h1.trans h2
      · simp only [hk0, hk1, ↓reduceIte]
        have hinner_le : ∀ mp, exactStepBoosted q1 0 n2B (exact1DVec q1 hasLeaf (kMid - 2)) mp ≤
            exactStepBoosted q2 0 n2B (exact1DVec q2 hasLeaf (kMid - 2)) mp := fun mp =>
          exactStepBoosted_mono_qg hq 0 n2B
            (exact1DVec_nonneg q1 hasLeaf (kMid - 2)) (exact1DVec_mono_m q1 hasLeaf (kMid - 2))
            (exact1DVec_nonneg q2 hasLeaf (kMid - 2)) (exact1DVec_mono_m q2 hasLeaf (kMid - 2))
            (fun x => exact1DVec_mono_q hasLeaf (kMid - 2) x hq) mp
        have h1 : avgQ (1 / 512) q1 (fun b => exactStepBoosted q1 n1B 0 (exactStepBoosted q1 0 n2B (exact1DVec q1 hasLeaf (kMid - 2))) (mB + b)) ≤
            avgQ (1 / 512) q1 (fun b => exactStepBoosted q2 n1B 0 (exactStepBoosted q2 0 n2B (exact1DVec q2 hasLeaf (kMid - 2))) (mB + b)) :=
          avgQ_mono (by norm_num) (by norm_num) q1 fun b _ =>
            exactStepBoosted_mono_qg hq n1B 0
              (exactStepBoosted_nonneg q1 0 n2B (exact1DVec_nonneg q1 hasLeaf (kMid - 2)))
              (exactStepBoosted_mono_m q1 0 n2B (exact1DVec_nonneg q1 hasLeaf (kMid - 2)) (exact1DVec_mono_m q1 hasLeaf (kMid - 2)))
              (exactStepBoosted_nonneg q2 0 n2B (exact1DVec_nonneg q2 hasLeaf (kMid - 2)))
              (exactStepBoosted_mono_m q2 0 n2B (exact1DVec_nonneg q2 hasLeaf (kMid - 2)) (exact1DVec_mono_m q2 hasLeaf (kMid - 2)))
              hinner_le (mB + b)
        have h2 : avgQ (1 / 512) q1 (fun b => exactStepBoosted q2 n1B 0 (exactStepBoosted q2 0 n2B (exact1DVec q2 hasLeaf (kMid - 2))) (mB + b)) ≤
            avgQ (1 / 512) q2 (fun b => exactStepBoosted q2 n1B 0 (exactStepBoosted q2 0 n2B (exact1DVec q2 hasLeaf (kMid - 2))) (mB + b)) :=
          avgQ_mono_n (p := 1 / 512) (by norm_num) (by norm_num)
            (fun a b hab => exactStepBoosted_mono_m q2 n1B 0
              (exactStepBoosted_nonneg q2 0 n2B (exact1DVec_nonneg q2 hasLeaf (kMid - 2)))
              (exactStepBoosted_mono_m q2 0 n2B (exact1DVec_nonneg q2 hasLeaf (kMid - 2)) (exact1DVec_mono_m q2 hasLeaf (kMid - 2)))
              (by omega)) hq
        exact h1.trans h2

private theorem evalSeg1D160_zero (ctx : Mat1D160) (p512 : List Nat) (mB n1B n2B : Nat) :
    evalSeg1D160 ctx p512 0 true mB n1B n2B = div160 (zipDotTail p512 (ctx.gLeaf.drop mB) 0) := rfl

private theorem evalSeg1D160_one (ctx : Mat1D160) (p512 : List Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    evalSeg1D160 ctx p512 1 hasLeaf mB n1B n2B =
      let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
      div160 (zipDotTail p512 ((stepBoosted1D ctx gInit n1B 0).drop mB) 0) := by
  unfold evalSeg1D160; rfl

private theorem evalSeg1D160_ge2 (ctx : Mat1D160) (p512 : List Nat) {kMid : Nat} (hk2 : 2 ≤ kMid)
    (hasLeaf : Bool) (mB n1B n2B : Nat) :
    evalSeg1D160 ctx p512 kMid hasLeaf mB n1B n2B =
      let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
      div160 (zipDotTail p512 ((stepBoosted1D ctx (stepBoosted1D ctx (iterMat1D ctx (kMid - 2) gInit) 0 n2B) n1B 0).drop mB) 0) := by
  unfold evalSeg1D160
  have h0 : (kMid == 0) = false := by simp [show kMid ≠ 0 by omega]
  simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ge_iff_le, hk2]

theorem exactSeg1D_le_evalSeg1D160 (q n1c0 mc0 kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    exactSeg1D q kMid hasLeaf mB n1B n2B ≤
      (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf mB n1B n2B : ℚ) / SCALE_160 := by
  have hDrop : ∀ (vs : List Nat) (b : Nat), (vs.drop mB).getD b SCALE_160 = vs.getD (mB + b) SCALE_160 := by
    intro vs b
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hpow9 : (1 : ℚ) / (512 : ℚ) = 1 / (2 ^ 9 : ℚ) := by norm_num
  by_cases hk0 : kMid = 0
  · subst hk0
    cases hasLeaf with
    | false =>
      unfold exactSeg1D evalSeg1D160
      simp [div_self (ne_of_gt scale160_pos_q)]
    | true =>
      rw [evalSeg1D160_zero]
      unfold exactSeg1D
      simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, hpow9]
      refine avgQ_pow2_le_zipDotTail q 9 (by omega)
        (fun b _ => exact1DVec_nonneg q true 0 _)
        (fun b _ => exact1DVec_le_one q true 0 _) fun b _ => ?_
      rw [hDrop]
      exact exact1DVec_le_iterMat1D_all q n1c0 mc0 true 0 (mB + b)
  · by_cases hk1 : kMid = 1
    · subst hk1
      rw [evalSeg1D160_one]
      unfold exactSeg1D
      simp only [↓reduceIte, hpow9]
      refine avgQ_pow2_le_zipDotTail q 9 (by omega)
        (fun b _ => exactStepBoosted_nonneg q n1B 0 (exact1DVec_nonneg q hasLeaf 0) _)
        (fun b _ => exactStepBoosted_le_one q n1B 0 (exact1DVec_nonneg q hasLeaf 0)
          (exact1DVec_le_one q hasLeaf 0) _) fun b _ => ?_
      rw [hDrop]
      exact stepBoosted1D_sound q n1c0 mc0 n1B 0
        (exact1DVec_nonneg q hasLeaf 0) (exact1DVec_le_one q hasLeaf 0)
        (exact1DVec_le_iterMat1D_all q n1c0 mc0 hasLeaf 0) (mB + b)
    · have hk2 : 2 ≤ kMid := by omega
      rw [evalSeg1D160_ge2 _ _ hk2]
      unfold exactSeg1D
      simp only [hk0, hk1, false_and, ↓reduceIte, hpow9]
      refine avgQ_pow2_le_zipDotTail q 9 (by omega)
        (fun b _ => exactStepBoosted_nonneg q n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))) _)
        (fun b _ => exactStepBoosted_le_one q n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2)))
          (exactStepBoosted_le_one q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))
            (exact1DVec_le_one q hasLeaf (kMid - 2))) _) fun b _ => ?_
      rw [hDrop]
      exact stepBoosted1D_sound q n1c0 mc0 n1B 0
        (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2)))
        (exactStepBoosted_le_one q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))
          (exact1DVec_le_one q hasLeaf (kMid - 2)))
        (stepBoosted1D_sound q n1c0 mc0 0 n2B
          (exact1DVec_nonneg q hasLeaf (kMid - 2)) (exact1DVec_le_one q hasLeaf (kMid - 2))
          (exact1DVec_le_iterMat1D_all q n1c0 mc0 hasLeaf (kMid - 2))) (mB + b)

/-- Exact rational semantics of `UpwardCore.evalTop1D160`. -/
def exactTop1D (q kMid : Nat) : ℚ :=
  if kMid = 0 then 1
  else if kMid = 1 then
    avgQ (1 / 8) q fun m0 => avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0
  else
    avgQ (1 / 8) q fun m0 => avgQ (1 / 8) m0 fun v0 =>
      probMidCov 0 m0 v0 0 * avgQ (1 / 8) v0 fun v1 =>
        probMidCov 0 v0 v1 0 * exact1DVec q false (kMid - 2) v1

theorem exactTop1D_nonneg (q kMid : Nat) : 0 ≤ exactTop1D q kMid := by
  unfold exactTop1D
  split_ifs
  · norm_num
  · exact avgQ_nonneg (by norm_num) (by norm_num) q fun m0 _ =>
      avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ => probMidCov_nonneg 0 m0 v0 0
  · exact avgQ_nonneg (by norm_num) (by norm_num) q fun m0 _ =>
      avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ =>
        mul_nonneg (probMidCov_nonneg 0 m0 v0 0)
          (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1))

theorem exactTop1D_le_one (q kMid : Nat) : exactTop1D q kMid ≤ 1 := by
  unfold exactTop1D
  split_ifs
  · exact le_rfl
  · exact avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
      avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ => probMidCov_le_one 0 m0 v0 0
  · exact avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
      avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ =>
        mul_le_one₀ (probMidCov_le_one 0 m0 v0 0)
          (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1))
          (avgQ_le_one (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_le_one₀ (probMidCov_le_one 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1)
              (exact1DVec_le_one q false (kMid - 2) v1))

private theorem avgQ_probMid_mono_m {f : Nat → ℚ} (hf0 : ∀ v, 0 ≤ f v) (hfm : Monotone f) :
    Monotone (fun m => avgQ (1 / 8) m fun v => probMidCov 0 m v 0 * f v) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    conv_rhs => simp only [avgQ]
    have hA : (avgQ (1 / 8) m fun v => probMidCov 0 m v 0 * f v) ≤
        avgQ (1 / 8) m fun v => probMidCov 0 (m + 1) v 0 * f v :=
      avgQ_mono (by norm_num) (by norm_num) m fun v hv =>
        mul_le_mul_of_nonneg_right (probMidCov_mono_other 0 m v 0 hv) (hf0 v)
    have hB : (avgQ (1 / 8) m fun v => probMidCov 0 m v 0 * f v) ≤
        avgQ (1 / 8) m fun v => probMidCov 0 (m + 1) (v + 1) 0 * f (v + 1) :=
      avgQ_mono (by norm_num) (by norm_num) m fun v _ =>
        mul_le_mul (probMidCov_mono_v 0 m v 0) (hfm (Nat.le_succ v)) (hf0 v) (probMidCov_nonneg 0 (m + 1) (v + 1) 0)
    linarith

theorem exactTop1D_mono_q (kMid : Nat) : Monotone (fun q => exactTop1D q kMid) := by
  intro q1 q2 hq
  unfold exactTop1D
  by_cases hk0 : kMid = 0
  · simp [hk0]
  · by_cases hk1 : kMid = 1
    · simp only [hk1, ↓reduceIte]
      have hm : Monotone (fun m0 => avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0) := by
        simpa using avgQ_probMid_mono_m (f := fun _ => (1 : ℚ)) (fun _ => by norm_num) (fun _ _ _ => le_rfl)
      exact avgQ_mono_n (p := 1 / 8) (by norm_num) (by norm_num) hm hq
    · simp only [hk0, hk1, ↓reduceIte]
      have h1 : (avgQ (1 / 8) q1 fun m0 => avgQ (1 / 8) m0 fun v0 =>
            probMidCov 0 m0 v0 0 * avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q1 false (kMid - 2) v1) ≤
          (avgQ (1 / 8) q1 fun m0 => avgQ (1 / 8) m0 fun v0 =>
            probMidCov 0 m0 v0 0 * avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q2 false (kMid - 2) v1) :=
        avgQ_mono (by norm_num) (by norm_num) q1 fun m0 _ =>
          avgQ_mono (by norm_num) (by norm_num) m0 fun v0 _ =>
            mul_le_mul_of_nonneg_left
              (avgQ_mono (by norm_num) (by norm_num) v0 fun v1 _ =>
                mul_le_mul_of_nonneg_left (exact1DVec_mono_q false (kMid - 2) v1 hq) (probMidCov_nonneg 0 v0 v1 0))
              (probMidCov_nonneg 0 m0 v0 0)
      have hm1 : Monotone (fun v0 => avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q2 false (kMid - 2) v1) :=
        avgQ_probMid_mono_m (exact1DVec_nonneg q2 false (kMid - 2)) (exact1DVec_mono_m q2 false (kMid - 2))
      have hm0 : Monotone (fun m0 => avgQ (1 / 8) m0 fun v0 =>
          probMidCov 0 m0 v0 0 * avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q2 false (kMid - 2) v1) :=
        avgQ_probMid_mono_m (fun v0 => avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
          mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q2 false (kMid - 2) v1)) hm1
      exact h1.trans (avgQ_mono_n (p := 1 / 8) (by norm_num) (by norm_num) hm0 hq)

theorem exactTop1D_le_evalTop1D160 (q n1c0 mc0 kMid : Nat) :
    exactTop1D q kMid ≤
      (evalTop1D160 (mkMat1D160 q n1c0 mc0) (mkBinTable q 3) kMid : ℚ) / SCALE_160 := by
  unfold exactTop1D evalTop1D160
  by_cases hk0 : kMid = 0
  · simp [hk0, div_self (ne_of_gt scale160_pos_q)]
  · simp only [hk0, ↓reduceIte, beq_iff_eq]
    set ctx := mkMat1D160 q n1c0 mc0
    set bin8 := mkBinTable q 3
    have hgoM0 : ∀ (f1 : List Nat) (m0 : Nat) (ps : List Nat) (acc : Nat),
        evalTop1D160.goM0 bin8 f1 m0 ps acc =
          div160 (acc + ∑ k ∈ Finset.range ps.length,
            evalRow01Local (m0 + k) (bin8.getD (m0 + k) []) f1 * ps.getD k 0) := by
      intro f1 m0 ps
      induction ps generalizing m0 with
      | nil => intro acc; simp [evalTop1D160.goM0]
      | cons pm0 ps' ih =>
        intro acc
        change evalTop1D160.goM0 bin8 f1 (m0 + 1) ps' _ = _
        rw [ih (m0 + 1), List.length_cons, Finset.sum_range_succ']
        congr 1
        have hsum : (∑ x ∈ Finset.range ps'.length,
            evalRow01Local (m0 + 1 + x) (bin8.getD (m0 + 1 + x) []) f1 * ps'.getD x 0) =
          ∑ x ∈ Finset.range ps'.length,
            evalRow01Local (m0 + (x + 1)) (bin8.getD (m0 + (x + 1)) []) f1 * (pm0 :: ps').getD (x + 1) 0 :=
          Finset.sum_congr rfl fun x _ => by rw [show m0 + 1 + x = m0 + (x + 1) by omega]; rfl
        have h0 : evalRow01Local (m0 + 0) (bin8.getD (m0 + 0) []) f1 * (pm0 :: ps').getD 0 0 =
            evalRow01Local m0 (bin8.getD m0 []) f1 * pm0 := rfl
        rw [hsum, h0, Nat.add_assoc, Nat.add_comm (_ * pm0)]
    have hbin_q : bin8.getD ctx.q [] = binomPtsPow2 q 3 := mkBinTable_getD q 3 q le_rfl
    rw [hgoM0, hbin_q, binomPtsPow2_length, Nat.zero_add]
    set f1 : List Nat :=
      if kMid == 1 then List.replicate (ctx.q + 1) SCALE_160
      else
        let g2 := iterMat1D ctx (kMid - 2) (List.replicate (ctx.mc + 1) SCALE_160)
        (List.range (ctx.q + 1)).map fun v0 => evalRow01Local v0 (bin8.getD v0 []) g2
    by_cases hk1 : kMid = 1
    · simp only [hk1, ↓reduceIte]
      apply div160_sound (avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
        avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ => probMidCov_le_one 0 m0 v0 0)
      rw [avgQ_eq_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun m0 hm0 => ?_
      have hm0' : m0 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm0)
      have hp8 := binomPtsPow2_sound q 3 m0 (by omega) hm0'
      have hpow3 : (2 : ℚ) ^ 3 = 8 := by norm_num
      rw [hpow3] at hp8
      have hrow : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0) ≤
          (evalRow01Local m0 (bin8.getD m0 []) f1 : ℚ) / SCALE_160 := by
        rw [mkBinTable_getD q 3 m0 hm0']
        have h1 : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0) =
            avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 * 1 := by
          refine avgQ_congr (1 / 8) m0 fun v0 _ => by ring
        rw [h1]
        refine evalRow01Local_sound m0 (fun _ _ => by norm_num) (fun _ _ => le_rfl) fun v0 hv0 => ?_
        have hlt : v0 < ctx.q + 1 := by change v0 < q + 1; omega
        dsimp only [f1]
        rw [if_pos (by simp [hk1])]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt, ↓reduceIte,
          Option.getD_some, div_self (ne_of_gt scale160_pos_q), le_rfl]
      have hmul := mul_le_mul hp8 hrow
        (avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ => probMidCov_nonneg 0 m0 v0 0) (by positivity)
      have hf1_eq : f1 = List.replicate (ctx.q + 1) SCALE_160 := by dsimp only [f1]; rw [if_pos (by simp [hk1])]
      rw [hf1_eq] at hmul
      simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul
    · simp only [hk1, ↓reduceIte]
      apply div160_sound (avgQ_le_one (by norm_num) (by norm_num) q fun m0 _ =>
        avgQ_le_one (by norm_num) (by norm_num) m0 fun v0 _ =>
          mul_le_one₀ (probMidCov_le_one 0 m0 v0 0)
            (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
              mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1))
            (avgQ_le_one (by norm_num) (by norm_num) v0 fun v1 _ =>
              mul_le_one₀ (probMidCov_le_one 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1)
                (exact1DVec_le_one q false (kMid - 2) v1)))
      rw [avgQ_eq_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun m0 hm0 => ?_
      have hm0' : m0 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm0)
      have hp8 := binomPtsPow2_sound q 3 m0 (by omega) hm0'
      have hpow3 : (2 : ℚ) ^ 3 = 8 := by norm_num
      rw [hpow3] at hp8
      have hrow : (avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0 *
            avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false (kMid - 2) v1) ≤
          (evalRow01Local m0 (bin8.getD m0 []) f1 : ℚ) / SCALE_160 := by
        rw [mkBinTable_getD q 3 m0 hm0']
        refine evalRow01Local_sound m0
          (fun v0 _ => avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1))
          (fun v0 _ => avgQ_le_one (by norm_num) (by norm_num) v0 fun v1 _ =>
            mul_le_one₀ (probMidCov_le_one 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1)
              (exact1DVec_le_one q false (kMid - 2) v1))
          fun v0 hv0 => ?_
        have hv0_le : v0 ≤ q := by omega
        have hf1_eq : f1.getD v0 SCALE_160 =
            evalRow01Local v0 (bin8.getD v0 []) (iterMat1D ctx (kMid - 2) (List.replicate (ctx.mc + 1) SCALE_160)) := by
          dsimp only [f1]
          rw [if_neg (by simp [hk1])]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (show v0 < ctx.q + 1 by simp [ctx, mkMat1D160]; omega),
            Option.map_some, Option.getD_some]
        rw [hf1_eq, mkBinTable_getD q 3 v0 hv0_le]
        exact evalRow01Local_sound v0
          (fun v1 _ => exact1DVec_nonneg q false (kMid - 2) v1)
          (fun v1 _ => exact1DVec_le_one q false (kMid - 2) v1)
          (fun v1 _ => exact1DVec_le_iterMat1D_all q n1c0 mc0 false (kMid - 2) v1)
      have hmul := mul_le_mul hp8 hrow
        (avgQ_nonneg (by norm_num) (by norm_num) m0 fun v0 _ =>
          mul_nonneg (probMidCov_nonneg 0 m0 v0 0)
            (avgQ_nonneg (by norm_num) (by norm_num) v0 fun v1 _ =>
              mul_nonneg (probMidCov_nonneg 0 v0 v1 0) (exact1DVec_nonneg q false (kMid - 2) v1)))
        (by positivity)
      have hf1_eq : f1 = (List.range (ctx.q + 1)).map fun v0 =>
          evalRow01Local v0 (bin8.getD v0 []) (iterMat1D ctx (kMid - 2) (List.replicate (ctx.mc + 1) SCALE_160)) := by
        dsimp only [f1]; rw [if_neg (by simp [hk1])]
      rw [hf1_eq] at hmul
      simpa [Nat.zero_add, Nat.cast_mul, div_mul_div_comm, mul_comm] using hmul

/-- Exact rational semantics of `UpwardCore.evalSegIso160`. -/
def exactSegIso (q kMid : Nat) (hasLeaf : Bool) : ℚ :=
  if kMid = 0 ∧ !hasLeaf then 1
  else (56 / 64) * exactSeg1D q kMid hasLeaf 0 0 1 +
       (7 / 64)  * exactSeg1D q kMid hasLeaf 0 1 0 +
       (1 / 64)  * exactSeg1D q kMid hasLeaf 1 0 0

theorem exactSegIso_nonneg (q kMid : Nat) (hasLeaf : Bool) : 0 ≤ exactSegIso q kMid hasLeaf := by
  unfold exactSegIso; split_ifs
  · norm_num
  · have h1 := exactSeg1D_nonneg q kMid hasLeaf 0 0 1
    have h2 := exactSeg1D_nonneg q kMid hasLeaf 0 1 0
    have h3 := exactSeg1D_nonneg q kMid hasLeaf 1 0 0
    linarith

theorem exactSegIso_le_one (q kMid : Nat) (hasLeaf : Bool) : exactSegIso q kMid hasLeaf ≤ 1 := by
  unfold exactSegIso; split_ifs
  · exact le_rfl
  · have h1 := exactSeg1D_le_one q kMid hasLeaf 0 0 1
    have h2 := exactSeg1D_le_one q kMid hasLeaf 0 1 0
    have h3 := exactSeg1D_le_one q kMid hasLeaf 1 0 0
    linarith

theorem exactSegIso_mono_q (kMid : Nat) (hasLeaf : Bool) :
    Monotone (fun q => exactSegIso q kMid hasLeaf) := by
  intro q1 q2 hq
  unfold exactSegIso; split_ifs
  · exact le_rfl
  · have h1 := exactSeg1D_mono_q kMid hasLeaf 0 0 1 hq
    have h2 := exactSeg1D_mono_q kMid hasLeaf 0 1 0 hq
    have h3 := exactSeg1D_mono_q kMid hasLeaf 1 0 0 hq
    linarith

theorem exactSegIso_le_evalSegIso160 (q n1c0 mc0 kMid : Nat) (hasLeaf : Bool) :
    exactSegIso q kMid hasLeaf ≤
      (evalSegIso160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf : ℚ) / SCALE_160 := by
  unfold exactSegIso evalSegIso160
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · have hb : (kMid == 0 && !hasLeaf) = true := by simp [htriv.1, htriv.2]
    rw [if_pos htriv, if_pos hb, div_self (ne_of_gt scale160_pos_q)]
  · have hb : (kMid == 0 && !hasLeaf) = false := by cases hasLeaf <;> simp_all
    rw [if_neg htriv, if_neg (by simp [hb])]
    apply min_scale_divCeilPow2_sound
    · have h1 := exactSeg1D_le_one q kMid hasLeaf 0 0 1
      have h2 := exactSeg1D_le_one q kMid hasLeaf 0 1 0
      have h3 := exactSeg1D_le_one q kMid hasLeaf 1 0 0
      linarith
    · have h1 := exactSeg1D_le_evalSeg1D160 q n1c0 mc0 kMid hasLeaf 0 0 1
      have h2 := exactSeg1D_le_evalSeg1D160 q n1c0 mc0 kMid hasLeaf 0 1 0
      have h3 := exactSeg1D_le_evalSeg1D160 q n1c0 mc0 kMid hasLeaf 1 0 0
      have h64 : (2 : ℚ) ^ 6 = 64 := by norm_num
      rw [h64]
      push_cast
      have hS := scale160_pos_q
      have hcomb : 56 * exactSeg1D q kMid hasLeaf 0 0 1 + 7 * exactSeg1D q kMid hasLeaf 0 1 0 +
            exactSeg1D q kMid hasLeaf 1 0 0 ≤
          (56 * (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 0 1 : ℚ) +
           7 * (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 1 0 : ℚ) +
           (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 1 0 0 : ℚ)) / SCALE_160 := by
        have : (56 * (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 0 1 : ℚ) +
            7 * (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 1 0 : ℚ) +
            (evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 1 0 0 : ℚ)) / SCALE_160 =
            56 * ((evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 0 1 : ℚ) / SCALE_160) +
            7 * ((evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 0 1 0 : ℚ) / SCALE_160) +
            ((evalSeg1D160 (mkMat1D160 q n1c0 mc0) (binomPtsPow2 q 9) kMid hasLeaf 1 0 0 : ℚ) / SCALE_160) := by
          ring
        rw [this]; linarith
      calc (56 / 64 : ℚ) * exactSeg1D q kMid hasLeaf 0 0 1 + (7 / 64 : ℚ) * exactSeg1D q kMid hasLeaf 0 1 0 +
            (1 / 64 : ℚ) * exactSeg1D q kMid hasLeaf 1 0 0
          = (56 * exactSeg1D q kMid hasLeaf 0 0 1 + 7 * exactSeg1D q kMid hasLeaf 0 1 0 +
              exactSeg1D q kMid hasLeaf 1 0 0) / 64 := by ring
        _ ≤ _ := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            rw [le_div_iff₀ hS] at hcomb
            linarith

/-! ### 5. Exact Rational Upward Closure Triple (`exactUcR0`, `exactUcK1`, `exactUcRest`) & Soundness -/

def qAdd (x y : ℚ) : ℚ := min 1 (x + y)
def qMulNat (c : Nat) (x : ℚ) : ℚ := min 1 ((c : ℚ) * x)

theorem qAdd_nonneg {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ qAdd x y :=
  le_min (by norm_num) (add_nonneg hx hy)

theorem qAdd_le_one (x y : ℚ) : qAdd x y ≤ 1 := min_le_left _ _

theorem qAdd_mono {x1 x2 y1 y2 : ℚ} (hx : x1 ≤ x2) (hy : y1 ≤ y2) : qAdd x1 y1 ≤ qAdd x2 y2 :=
  min_le_min le_rfl (add_le_add hx hy)

theorem qAdd_zero : qAdd 0 0 = 0 := by unfold qAdd; norm_num

theorem qAdd_le_add160 {x y : ℚ} {a b : Nat}
    (ha : x ≤ (a : ℚ) / SCALE_160) (hb : y ≤ (b : ℚ) / SCALE_160) :
    qAdd x y ≤ (add160 a b : ℚ) / SCALE_160 := add160_sound ha hb

theorem qMulNat_nonneg (c : Nat) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ qMulNat c x :=
  le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hx)

theorem qMulNat_le_one (c : Nat) (x : ℚ) : qMulNat c x ≤ 1 := min_le_left _ _

theorem qMulNat_mono (c : Nat) {x1 x2 : ℚ} (hx : x1 ≤ x2) : qMulNat c x1 ≤ qMulNat c x2 :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

theorem qMulNat_zero (c : Nat) : qMulNat c 0 = 0 := by unfold qMulNat; simp

theorem qMulNat_le_mulNat160 (c : Nat) {x : ℚ} {a : Nat}
    (ha : x ≤ (a : ℚ) / SCALE_160) :
    qMulNat c x ≤ (mulNat160 c a : ℚ) / SCALE_160 := mulNat160_sound ha

theorem foldl_max_q_nonneg (n : Nat) {init : ℚ} {f : Nat → ℚ}
    (hi : 0 ≤ init) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ (List.range n).foldl (fun acc i => max acc (f i)) init := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    exact le_max_of_le_left (ih (fun i hi' => hf i (by omega)))

theorem foldl_max_q_le_one (n : Nat) {init : ℚ} {f : Nat → ℚ}
    (hi : init ≤ 1) (hf : ∀ i < n, f i ≤ 1) :
    (List.range n).foldl (fun acc i => max acc (f i)) init ≤ 1 := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    exact max_le (ih (fun i hi' => hf i (by omega))) (hf n (Nat.lt_succ_self n))

theorem foldl_max_q_mono (n : Nat) {init1 init2 : ℚ} {f1 f2 : Nat → ℚ}
    (hi : init1 ≤ init2) (hf : ∀ i < n, f1 i ≤ f2 i) :
    (List.range n).foldl (fun acc i => max acc (f1 i)) init1 ≤
      (List.range n).foldl (fun acc i => max acc (f2 i)) init2 := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact max_le_max (ih (fun i hi' => hf i (by omega))) (hf n (Nat.lt_succ_self n))

theorem foldl_max_q_sound (n : Nat) {initQ : ℚ} {initN : Nat} {fQ : Nat → ℚ} {fN : Nat → Nat}
    (hi : initQ ≤ (initN : ℚ) / SCALE_160) (hf : ∀ i < n, fQ i ≤ (fN i : ℚ) / SCALE_160) :
    (List.range n).foldl (fun acc i => max acc (fQ i)) initQ ≤
      (((List.range n).foldl (fun acc i => max acc (fN i)) initN : Nat) : ℚ) / SCALE_160 := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hprev := ih (fun i hi' => hf i (by omega))
    have hlast := hf n (Nat.lt_succ_self n)
    exact max_le
      (hprev.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_left _ _) (le_of_lt scale160_pos_q)))
      (hlast.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_right _ _) (le_of_lt scale160_pos_q)))

theorem exactSeg1D_mono_mB (q kMid : Nat) (hasLeaf : Bool) (n1B n2B : Nat) :
    Monotone (fun mB => exactSeg1D q kMid hasLeaf mB n1B n2B) := by
  intro a b hab
  dsimp only
  unfold exactSeg1D
  by_cases htriv : kMid = 0 ∧ !hasLeaf
  · rw [if_pos htriv, if_pos htriv]
  · rw [if_neg htriv, if_neg htriv]
    refine avgQ_mono (by norm_num) (by norm_num) q fun k _ => ?_
    by_cases hk0 : kMid = 0
    · simp only [hk0, ↓reduceIte]; exact exact1DVec_mono_m q hasLeaf 0 (by omega)
    · by_cases hk1 : kMid = 1
      · simp only [hk1, ↓reduceIte]
        exact exactStepBoosted_mono_m q n1B 0 (exact1DVec_nonneg q hasLeaf 0)
          (exact1DVec_mono_m q hasLeaf 0) (by omega)
      · simp only [hk0, hk1, ↓reduceIte]
        exact exactStepBoosted_mono_m q n1B 0
          (exactStepBoosted_nonneg q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2)))
          (exactStepBoosted_mono_m q 0 n2B (exact1DVec_nonneg q hasLeaf (kMid - 2))
            (exact1DVec_mono_m q hasLeaf (kMid - 2))) (by omega)


/-- Compact `[0, 1]` + `2^160` upper-bound witness, eliminating boilerplate in v8 soundness proofs. -/
private structure U01 (x : ℚ) (n : Nat) : Prop where
  nn : 0 ≤ x
  le1 : x ≤ 1
  ub : x ≤ (n : ℚ) / SCALE_160

private theorem U01.zero : U01 0 0 := ⟨le_rfl, by norm_num, by simp⟩

private theorem U01.add {x y : ℚ} {a b : Nat} (hx : U01 x a) (hy : U01 y b) :
    U01 (qAdd x y) (add160 a b) :=
  ⟨qAdd_nonneg hx.nn hy.nn, qAdd_le_one _ _, qAdd_le_add160 hx.ub hy.ub⟩

private theorem U01.mul {x y : ℚ} {a b : Nat} (hx : U01 x a) (hy : U01 y b) :
    U01 (x * y) (mul160 a b) :=
  ⟨mul_nonneg hx.nn hy.nn, mul_le_one₀ hx.le1 hy.nn hy.le1,
    mul160_sound hx.nn hy.nn hx.le1 hy.le1 hx.ub hy.ub⟩

private theorem U01.max {x y : ℚ} {a b : Nat} (hx : U01 x a) (hy : U01 y b) :
    U01 (max x y) (max a b) :=
  ⟨le_max_of_le_left hx.nn, max_le hx.le1 hy.le1,
    max_le
      (hx.ub.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_left a b) (le_of_lt scale160_pos_q)))
      (hy.ub.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_right a b) (le_of_lt scale160_pos_q)))⟩

private theorem U01.mulNat (c : Nat) {x : ℚ} {a : Nat} (hx : U01 x a) :
    U01 (qMulNat c x) (mulNat160 c a) :=
  ⟨qMulNat_nonneg c hx.nn, qMulNat_le_one c x, qMulNat_le_mulNat160 c hx.ub⟩

private theorem U01.fall (q k sh : Nat) : U01 (exactFallPow q k sh) (ubAllKHit160 q k sh) :=
  ⟨exactFallPow_nonneg q k sh, exactFallPow_le_one q k sh, exactFallPow_le_ubAllKHit160 q k sh⟩

private theorem U01.ite {P : Prop} [Decidable P] {x : ℚ} {a : Nat} (hx : P → U01 x a) :
    U01 (if P then x else 0) (if P then a else 0) := by
  by_cases h : P
  · simpa [h] using hx h
  · simpa [h] using U01.zero

private theorem U01.foldl (n : Nat) {fQ : ℚ → Nat → ℚ} {fN : Nat → Nat → Nat}
    {initQ : ℚ} {initN : Nat} (hi : U01 initQ initN)
    (hf : ∀ aQ aN i, U01 aQ aN → i < n → U01 (fQ aQ i) (fN aN i)) :
    U01 ((List.range n).foldl fQ initQ) ((List.range n).foldl fN initN) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hf _ _ n (ih fun aQ aN i ha hi' => hf aQ aN i ha (by omega)) (Nat.lt_succ_self n)

/-- Compact `[0, 1]` + monotonicity witness for `q1 ≤ q2`. -/
private structure M01 (x1 x2 : ℚ) : Prop where
  nn1 : 0 ≤ x1
  nn2 : 0 ≤ x2
  le  : x1 ≤ x2

private theorem M01.zero : M01 0 0 := ⟨le_rfl, le_rfl, le_rfl⟩

private theorem M01.add {x1 x2 y1 y2 : ℚ} (hx : M01 x1 x2) (hy : M01 y1 y2) :
    M01 (qAdd x1 y1) (qAdd x2 y2) :=
  ⟨qAdd_nonneg hx.nn1 hy.nn1, qAdd_nonneg hx.nn2 hy.nn2, qAdd_mono hx.le hy.le⟩

private theorem M01.mul {x1 x2 y1 y2 : ℚ} (hx : M01 x1 x2) (hy : M01 y1 y2) :
    M01 (x1 * y1) (x2 * y2) :=
  ⟨mul_nonneg hx.nn1 hy.nn1, mul_nonneg hx.nn2 hy.nn2, mul_le_mul hx.le hy.le hy.nn1 hx.nn2⟩

private theorem M01.max {x1 x2 y1 y2 : ℚ} (hx : M01 x1 x2) (hy : M01 y1 y2) :
    M01 (max x1 y1) (max x2 y2) :=
  ⟨le_max_of_le_left hx.nn1, le_max_of_le_left hx.nn2, max_le_max hx.le hy.le⟩

private theorem M01.mulNat (c : Nat) {x1 x2 : ℚ} (hx : M01 x1 x2) :
    M01 (qMulNat c x1) (qMulNat c x2) :=
  ⟨qMulNat_nonneg c hx.nn1, qMulNat_nonneg c hx.nn2, qMulNat_mono c hx.le⟩

private theorem M01.fall {q1 q2 : Nat} (hq : q1 ≤ q2) (k sh : Nat) :
    M01 (exactFallPow q1 k sh) (exactFallPow q2 k sh) :=
  ⟨exactFallPow_nonneg q1 k sh, exactFallPow_nonneg q2 k sh, exactFallPow_mono_q k sh hq⟩

private theorem M01.ite_ge {q1 q2 : Nat} (hq : q1 ≤ q2) (thr : Nat) {x1 x2 : ℚ}
    (hx2 : thr ≤ q2 → 0 ≤ x2) (hx : thr ≤ q1 → M01 x1 x2) :
    M01 (if q1 ≥ thr then x1 else 0) (if q2 ≥ thr then x2 else 0) := by
  by_cases h1 : q1 ≥ thr
  · have h2 : q2 ≥ thr := by omega
    simpa [h1, h2] using hx h1
  · by_cases h2 : q2 ≥ thr
    · simpa [h1, h2] using (⟨le_rfl, hx2 h2, hx2 h2⟩ : M01 0 x2)
    · simpa [h1, h2] using M01.zero

private theorem M01.foldl (n : Nat) {f1 f2 : ℚ → Nat → ℚ} {init1 init2 : ℚ}
    (hi : M01 init1 init2) (hf : ∀ a1 a2 i, M01 a1 a2 → i < n → M01 (f1 a1 i) (f2 a2 i)) :
    M01 ((List.range n).foldl f1 init1) ((List.range n).foldl f2 init2) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hf _ _ n (ih fun a1 a2 i ha hi' => hf a1 a2 i ha (by omega)) (Nat.lt_succ_self n)

/-- Row-0 upward-closure bound is identically `0` (`CoverGT` never queries `ownerRootDisclosed` at row `0`). -/
def exactUcR0 (_ : Nat) : ℚ := 0

theorem exactUcR0_zero : exactUcR0 0 = 0 := rfl
theorem exactUcR0_nonneg (q : Nat) : 0 ≤ exactUcR0 q := le_rfl
theorem exactUcR0_le_one (q : Nat) : exactUcR0 q ≤ 1 := by unfold exactUcR0; norm_num
theorem exactUcR0_mono : Monotone exactUcR0 := fun _ _ _ => le_rfl

/-- Exact rational `E_k1` single-closed-block bound matching `t1` of `evalUpwardQ160` (v8, `7/64` only). -/
def exactUcK1 (q : Nat) : ℚ :=
  (List.range 15).foldl (fun acc idx =>
    let r := idx + 1
    let nt := if r ≥ 3 then r - 2 else 0
    let nb := 15 - r
    qAdd acc (qMulNat 64 (exactFallPow q 8 9) *
      ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)))) 0

theorem exactUcK1_zero : exactUcK1 0 = 0 := by
  unfold exactUcK1
  have hz : exactFallPow 0 8 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  suffices h : ∀ n, (List.range n).foldl (fun acc idx =>
      let r := idx + 1
      let nt := if r ≥ 3 then r - 2 else 0
      let nb := 15 - r
      qAdd acc (qMulNat 64 (exactFallPow 0 8 9) *
        ((7 / 64 : ℚ) * (exactTop1D 0 nt * exactSeg1D 0 nb true 0 0 1)))) 0 = 0 from h 15
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, hz, qMulNat_zero, zero_mul, qAdd_zero]

private theorem exactUcK1_M01 {q1 q2 : Nat} (hq : q1 ≤ q2) : M01 (exactUcK1 q1) (exactUcK1 q2) := by
  unfold exactUcK1
  exact M01.foldl 15 M01.zero fun a1 a2 idx ha _ => by
    set nt := if idx + 1 ≥ 3 then idx + 1 - 2 else 0
    set nb := 15 - (idx + 1)
    have hT : M01 (exactTop1D q1 nt) (exactTop1D q2 nt) :=
      ⟨exactTop1D_nonneg q1 nt, exactTop1D_nonneg q2 nt, exactTop1D_mono_q nt hq⟩
    have hB : M01 (exactSeg1D q1 nb true 0 0 1) (exactSeg1D q2 nb true 0 0 1) :=
      ⟨exactSeg1D_nonneg q1 nb true 0 0 1, exactSeg1D_nonneg q2 nb true 0 0 1, exactSeg1D_mono_q nb true 0 0 1 hq⟩
    have hC : M01 (7 / 64 : ℚ) (7 / 64 : ℚ) := ⟨by norm_num, by norm_num, le_rfl⟩
    exact ha.add (((M01.fall hq 8 9).mulNat 64).mul (hC.mul (hT.mul hB)))

theorem exactUcK1_nonneg (q : Nat) : 0 ≤ exactUcK1 q := (exactUcK1_M01 (le_refl q)).nn1

theorem exactUcK1_le_one (q : Nat) : exactUcK1 q ≤ 1 := by
  unfold exactUcK1
  suffices h : ∀ n, (List.range n).foldl (fun acc idx =>
      let r := idx + 1
      let nt := if r ≥ 3 then r - 2 else 0
      let nb := 15 - r
      qAdd acc (qMulNat 64 (exactFallPow q 8 9) *
        ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)))) 0 ≤ 1 from h 15
  intro n; cases n with
  | zero => simp
  | succ n =>
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; exact qAdd_le_one _ _

theorem exactUcK1_mono : Monotone exactUcK1 := fun _ _ hq => (exactUcK1_M01 hq).le

/-- Exact rational ordered next-closed-row factor under `¬SameRow2` matching `UpwardCore.nextOrdNoSR2`. -/
def exactNextOrdNoSR2 (q kPrev : Nat) : ℚ :=
  let fFar  := qMulNat (15 * 64) (exactFallPow q 8 9)
  let fAdj1 := if kPrev ≥ 1 ∧ q ≥ 6 then qMulNat 8  (exactFallPow (q - 6) 7 9) else 0
  let fAdj2 := if kPrev ≥ 1 ∧ q ≥ 6 then qMulNat 64 (exactFallPow (q - 6) 7 9) else 0
  let fBoth := if kPrev ≥ 2 ∧ q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0
  qAdd (qAdd fFar fAdj1) (qAdd fAdj2 fBoth)

theorem exactNextOrdNoSR2_zero (kPrev : Nat) : exactNextOrdNoSR2 0 kPrev = 0 := by
  unfold exactNextOrdNoSR2
  have hz : exactFallPow 0 8 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  have h6 : ¬ (kPrev ≥ 1 ∧ 0 ≥ 6) := by omega
  have h12 : ¬ (kPrev ≥ 2 ∧ 0 ≥ 12) := by omega
  simp only [hz, h6, h12, ↓reduceIte, qMulNat_zero, qAdd_zero]

private theorem exactNextOrdNoSR2_U01 (q kPrev : Nat) :
    U01 (exactNextOrdNoSR2 q kPrev) (nextOrdNoSR2 q kPrev) := by
  unfold exactNextOrdNoSR2 nextOrdNoSR2
  exact (((U01.fall q 8 9).mulNat _).add (U01.ite fun _ => (U01.fall _ 7 9).mulNat _)).add
        ((U01.ite fun _ => (U01.fall _ 7 9).mulNat _).add (U01.ite fun _ => (U01.fall _ 6 9).mulNat _))

private theorem exactNextOrdNoSR2_M01 {q1 q2 : Nat} (hq : q1 ≤ q2) (kPrev : Nat) :
    M01 (exactNextOrdNoSR2 q1 kPrev) (exactNextOrdNoSR2 q2 kPrev) := by
  unfold exactNextOrdNoSR2
  have h1 : M01 (if kPrev ≥ 1 ∧ q1 ≥ 6 then qMulNat 8 (exactFallPow (q1 - 6) 7 9) else 0)
                (if kPrev ≥ 1 ∧ q2 ≥ 6 then qMulNat 8 (exactFallPow (q2 - 6) 7 9) else 0) := by
    by_cases hk : kPrev ≥ 1
    · simpa [hk] using M01.ite_ge hq 6 (fun _ => qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
        (fun _ => (M01.fall (by omega) 7 9).mulNat 8)
    · simpa [hk] using M01.zero
  have h2 : M01 (if kPrev ≥ 1 ∧ q1 ≥ 6 then qMulNat 64 (exactFallPow (q1 - 6) 7 9) else 0)
                (if kPrev ≥ 1 ∧ q2 ≥ 6 then qMulNat 64 (exactFallPow (q2 - 6) 7 9) else 0) := by
    by_cases hk : kPrev ≥ 1
    · simpa [hk] using M01.ite_ge hq 6 (fun _ => qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
        (fun _ => (M01.fall (by omega) 7 9).mulNat 64)
    · simpa [hk] using M01.zero
  have h3 : M01 (if kPrev ≥ 2 ∧ q1 ≥ 12 then qMulNat 8 (exactFallPow (q1 - 12) 6 9) else 0)
                (if kPrev ≥ 2 ∧ q2 ≥ 12 then qMulNat 8 (exactFallPow (q2 - 12) 6 9) else 0) := by
    by_cases hk : kPrev ≥ 2
    · simpa [hk] using M01.ite_ge hq 12 (fun _ => qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
        (fun _ => (M01.fall (by omega) 6 9).mulNat 8)
    · simpa [hk] using M01.zero
  exact (((M01.fall hq 8 9).mulNat _).add h1).add (h2.add h3)

/-- Exact rational `E_rest` upward-closure bound matching `tRest` of `evalUpwardQ160` (v8). -/
def exactUcRest (q : Nat) : ℚ :=
  let topS   := fun l => exactTop1D q l
  let midIso := fun l => exactSegIso q l false
  let botIso := fun l => exactSegIso q l true
  let midB2  := fun l => exactSeg1D q l false 2 2 2
  let botB2  := fun l => exactSeg1D q l true  2 2 2
  let midB3  := fun l => exactSeg1D q l false 3 3 3
  let botB3  := fun l => exactSeg1D q l true  3 3 3
  let midB4  := fun l => exactSeg1D q l false 4 4 2
  let botB4  := fun l => exactSeg1D q l true  4 4 2
  let qLf : ℚ := ((min q 2048 : Nat) : ℚ) / 2048

  -- (2) E_sr3
  let pSr3_0 := qMulNat (15 * 41664) (exactFallPow q 24 9)
  let pSr4_0 := qMulNat (15 * 635376) (exactFallPow q 32 9)
  let wcSr3_0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB3 (13 - a))) 0
  let fExtSr3 := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                      (if q ≥ 24 then qMulNat (3 * 64 * 56) (exactFallPow (q - 24) 5 9) else 0)
  let tSr3_0 := qAdd (pSr4_0 * qLf) (qAdd (pSr3_0 * wcSr3_0) ((pSr3_0 * fExtSr3) * qLf))
  let pSr3_1 :=
    if q ≥ 6 then
      let inner := qAdd
        (qAdd (qMulNat 56    (exactFallPow (q - 6) 21 9))
              (qMulNat 1568  (exactFallPow (q - 6) 22 9)))
        (qAdd (qMulNat 12320 (exactFallPow (q - 6) 23 9))
              (qMulNat 27720 (exactFallPow (q - 6) 24 9)))
      qMulNat (14 * 64 * 28) (exactFallPow q 6 9) * inner
    else 0
  let pSr3_2 :=
    if q ≥ 12 then
      qMulNat (14 * 2016 * 784) (exactFallPow q 12 9) *
        qMulNat 41664 (exactFallPow (q - 12) 18 9)
    else 0
  let tSr3 := qAdd tSr3_0 (qAdd pSr3_1 pSr3_2 * qLf)

  -- (3) E_sr2
  let pSrA := qMulNat (15 * 2016) (exactFallPow q 16 9)
  let u7 := exactFallPow q 7 9
  let pSrB1 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 28 (exactFallPow (q - 7) 14 9) else 0
  let pSrB2 := if q ≥ 7 then qMulNat (14 * 64 * 8) u7 * qMulNat 2016 (exactFallPow (q - 7) 15 9) else 0
  let pSrB := qAdd pSrB1 pSrB2

  let fR3B :=
    if q ≥ 14 then
      qMulNat (64 * 56) (exactFallPow (q - 14) 5 9) *
        qAdd (qMulNat 28  (exactFallPow (q - 5) 14 9))
             (qMulNat 448 (exactFallPow (q - 5) 15 9))
    else 0
  let fR3 := qAdd (qMulNat 2016 (exactFallPow q 16 9)) fR3B
  let fSr2Far := qAdd (qAdd pSrA pSrB) fR3
  let fSr2A := qAdd fSr2Far (if q ≥ 16 then qMulNat (2 * 2016 * 784)  (exactFallPow (q - 16) 12 9) else 0)
  let fSr2B := qAdd fSr2Far (if q ≥ 14 then qMulNat (2 * 2016 * 3136) (exactFallPow (q - 14) 10 9) else 0)
  let tSrTwo := qAdd (pSrA * fSr2A) (pSrB * fSr2B) * qLf

  let fExt1A := qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
                     (if q ≥ 16 then qMulNat (3 * 64 * 28) (exactFallPow (q - 16) 6 9) else 0)
  let fExt2A := qAdd
    (qAdd fExt1A (if q ≥ 21 then qMulNat (3 * 64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
          (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0))
  let fExtB := qAdd
    (qAdd (qMulNat (15 * 64) (exactFallPow q 8 9))
          (if q ≥ 21 then qMulNat (64 * 56) (exactFallPow (q - 21) 5 9) else 0))
    (qAdd (if q ≥ 14 then qMulNat (64 * 28) (exactFallPow (q - 14) 6 9) else 0)
          (qAdd (if q ≥ 6 then qMulNat 72 (exactFallPow (q - 6) 7 9) else 0)
                (if q ≥ 12 then qMulNat 8 (exactFallPow (q - 12) 6 9) else 0)))

  let wcSrA0 := (List.range 14).foldl (fun acc a => max acc (topS a * botB2 (13 - a))) 0
  let wcSrA1a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB4 b) * botB4 (10 - a - b))) acc) 0
  let wcSrA1 := (List.range 12).foldl (fun acc a => max acc (topS a * botB4 (11 - a))) wcSrA1a
  let wcSrA2a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (((topS a * midB4 b) * midB4 c) * botB4 (7 - a - b - c))) acc2) acc) 0
  let wcSrA2b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB4 b) * botB4 (8 - a - b))) acc) wcSrA2a
  let wcSrA2 := (List.range 10).foldl (fun acc a => max acc (topS a * botB4 (9 - a))) wcSrA2b

  let pSrA1 := pSrA * fExt1A
  let pSrA2 := pSrA1 * fExt2A
  let pSrA3 := pSrA2 * fExt2A
  let tSrA := qAdd (qAdd (pSrA * wcSrA0) (pSrA1 * wcSrA1))
                   (qAdd (pSrA2 * wcSrA2) (pSrA3 * qLf))

  let wcSrB0 := (List.range 13).foldl (fun acc a => max acc (topS a * botB3 (12 - a))) 0
  let pSrB1e := pSrB * fExtB
  let pSrB2e := pSrB1e * fExtB
  let tSrB := qAdd (qAdd (pSrB * wcSrB0) (pSrB1e * wcSrA2)) (pSrB2e * qLf)
  let tSr2 := qAdd tSrTwo (qAdd tSrA tSrB)

  -- (4) E_noSR2
  let c1 := exactNextOrdNoSR2 q 0
  let c2 := c1 * exactNextOrdNoSR2 q 1
  let c3 := c2 * exactNextOrdNoSR2 q 2
  let c4 := c3 * exactNextOrdNoSR2 q 3
  let c5 := c4 * exactNextOrdNoSR2 q 4

  let wc2a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b => max acc2 ((topS a * midIso b) * botIso (10 - a - b))) acc) 0
  let wc2 := (List.range 12).foldl (fun acc a => max acc (topS a * botB2 (11 - a))) wc2a
  let t2 := c2 * wc2

  let wc3a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (((topS a * midIso b) * midIso c) * botIso (7 - a - b - c))) acc2) acc) 0
  let wc3b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b =>
      let v1 := (topS a * midB2 b) * botIso (8 - a - b)
      let v2 := (topS a * midIso b) * botB2 (8 - a - b)
      max acc2 (max v1 v2)) acc) wc3a
  let wc3 := (List.range 10).foldl (fun acc a => max acc (topS a * botB3 (9 - a))) wc3b
  let t3 := c3 * wc3

  let wc4a := (List.range 5).foldl (fun acc a =>
    (List.range (5 - a)).foldl (fun acc2 b =>
      (List.range (5 - a - b)).foldl (fun acc3 c =>
        (List.range (5 - a - b - c)).foldl (fun acc4 d =>
          max acc4 ((((topS a * midIso b) * midIso c) * midIso d) * botIso (4 - a - b - c - d))) acc3) acc2) acc) 0
  let wc4b := (List.range 6).foldl (fun acc a =>
    (List.range (6 - a)).foldl (fun acc2 b =>
      (List.range (6 - a - b)).foldl (fun acc3 c =>
        let d := 5 - a - b - c
        let v1 := ((topS a * midB2 b) * midIso c) * botIso d
        let v2 := ((topS a * midIso b) * midB2 c) * botIso d
        let v3 := ((topS a * midIso b) * midIso c) * botB2 d
        max acc3 (max v1 (max v2 v3))) acc2) acc) wc4a
  let wc4c := (List.range 7).foldl (fun acc a =>
    (List.range (7 - a)).foldl (fun acc2 b => max acc2 ((topS a * midB3 b) * botB3 (6 - a - b))) acc) wc4b
  let wc4 := (List.range 8).foldl (fun acc a => max acc (topS a * botB3 (7 - a))) wc4c
  let t4 := c4 * wc4
  let t5 := c5 * qLf
  qAdd (qAdd tSr3 tSr2) (qAdd (qAdd t2 t3) (qAdd t4 t5))

theorem exactUcRest_zero : exactUcRest 0 = 0 := by
  unfold exactUcRest
  have hz24 : exactFallPow 0 24 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  have hz32 : exactFallPow 0 32 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  have hz16 : exactFallPow 0 16 9 = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  have hz8  : exactFallPow 0 8 9  = 0 := exactFallPow_zero_of_lt 9 (by omega) (by omega)
  have h6   : ¬ (0 ≥ 6)  := by omega
  have h7   : ¬ (0 ≥ 7)  := by omega
  have h12  : ¬ (0 ≥ 12) := by omega
  have h14  : ¬ (0 ≥ 14) := by omega
  have h16  : ¬ (0 ≥ 16) := by omega
  have h21  : ¬ (0 ≥ 21) := by omega
  have h24  : ¬ (0 ≥ 24) := by omega
  simp only [hz24, hz32, hz16, hz8, h6, h7, h12, h14, h16, h21, h24, ↓reduceIte,
    qMulNat_zero, qAdd_zero, exactNextOrdNoSR2_zero, zero_mul]

private theorem exactUcRest_M01 {q1 q2 : Nat} (hq : q1 ≤ q2) :
    M01 (exactUcRest q1) (exactUcRest q2) := by
  unfold exactUcRest
  dsimp only
  have hT  : ∀ l, M01 (exactTop1D q1 l) (exactTop1D q2 l) := fun l =>
    ⟨exactTop1D_nonneg q1 l, exactTop1D_nonneg q2 l, exactTop1D_mono_q l hq⟩
  have hI  : ∀ l b, M01 (exactSegIso q1 l b) (exactSegIso q2 l b) := fun l b =>
    ⟨exactSegIso_nonneg q1 l b, exactSegIso_nonneg q2 l b, exactSegIso_mono_q l b hq⟩
  have hS  : ∀ l b x y z, M01 (exactSeg1D q1 l b x y z) (exactSeg1D q2 l b x y z) := fun l b x y z =>
    ⟨exactSeg1D_nonneg q1 l b x y z, exactSeg1D_nonneg q2 l b x y z, exactSeg1D_mono_q l b x y z hq⟩
  have hLf : M01 (((min q1 2048 : Nat) : ℚ) / 2048) (((min q2 2048 : Nat) : ℚ) / 2048) :=
    ⟨by positivity, by positivity,
     div_le_div_of_nonneg_right (by exact_mod_cast (show min q1 2048 ≤ min q2 2048 by omega)) (by norm_num)⟩
  have hF  : ∀ k, M01 (exactFallPow q1 k 9) (exactFallPow q2 k 9) := fun k => M01.fall hq k 9
  have hIf : ∀ thr c k, M01 (if q1 ≥ thr then qMulNat c (exactFallPow (q1 - thr) k 9) else 0)
                            (if q2 ≥ thr then qMulNat c (exactFallPow (q2 - thr) k 9) else 0) := fun thr c k =>
    M01.ite_ge hq thr (fun _ => qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))
      (fun _ => (M01.fall (Nat.sub_le_sub_right hq thr) k 9).mulNat c)
  have hFs : ∀ thr k, M01 (exactFallPow (q1 - thr) k 9) (exactFallPow (q2 - thr) k 9) := fun thr k =>
    M01.fall (Nat.sub_le_sub_right hq thr) k 9
  -- Split into 6 independent `M01` subgoals so `isDefEq` never unfolds deeply!
  refine M01.add (M01.add ?_ ?_) (M01.add (M01.add ?_ ?_) (M01.add ?_ ?_))
  · -- tSr3
    have hSr3_0 := (hF 24).mulNat (15 * 41664)
    have hSr4_0 := (hF 32).mulNat (15 * 635376)
    have hWcSr3_0 := M01.foldl 14 M01.zero fun _ _ a ha _ => ha.max ((hT a).mul (hS (13 - a) true 3 3 3))
    have hFExtSr3 := ((hF 8).mulNat (15 * 64)).add (hIf 24 (3 * 64 * 56) 5)
    have hTSr3_0 := (hSr4_0.mul hLf).add ((hSr3_0.mul hWcSr3_0).add ((hSr3_0.mul hFExtSr3).mul hLf))
    have hSr3_1 := M01.ite_ge hq 6
      (fun _ => mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))))
      (fun _ => ((hF 6).mulNat (14 * 64 * 28)).mul
        ((((hFs 6 21).mulNat 56).add ((hFs 6 22).mulNat 1568)).add
         (((hFs 6 23).mulNat 12320).add ((hFs 6 24).mulNat 27720))))
    have hSr3_2 := M01.ite_ge hq 12
      (fun _ => mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))
      (fun _ => ((hF 12).mulNat (14 * 2016 * 784)).mul ((hFs 12 18).mulNat 41664))
    exact hTSr3_0.add ((hSr3_1.add hSr3_2).mul hLf)
  · -- tSr2
    have hSrA := (hF 16).mulNat (15 * 2016)
    have hSrB1 := M01.ite_ge hq 7
      (fun _ => mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))
      (fun _ => ((hF 7).mulNat (14 * 64 * 8)).mul ((hFs 7 14).mulNat 28))
    have hSrB2 := M01.ite_ge hq 7
      (fun _ => mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)))
      (fun _ => ((hF 7).mulNat (14 * 64 * 8)).mul ((hFs 7 15).mulNat 2016))
    have hSrB := hSrB1.add hSrB2
    refine M01.add ?_ (M01.add ?_ ?_)
    · -- tSrTwo
      have hFR3B := M01.ite_ge hq 14
        (fun _ => mul_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qAdd_nonneg (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _)) (qMulNat_nonneg _ (exactFallPow_nonneg _ _ _))))
        (fun _ => ((hFs 14 5).mulNat (64 * 56)).mul
          (((hFs 5 14).mulNat 28).add ((hFs 5 15).mulNat 448)))
      have hFR3 := ((hF 16).mulNat 2016).add hFR3B
      have hFSr2Far := (hSrA.add hSrB).add hFR3
      have hFSr2A := hFSr2Far.add (hIf 16 (2 * 2016 * 784) 12)
      have hFSr2B := hFSr2Far.add (hIf 14 (2 * 2016 * 3136) 10)
      exact ((hSrA.mul hFSr2A).add (hSrB.mul hFSr2B)).mul hLf
    · -- tSrA
      have hFExt1A := ((hF 8).mulNat (15 * 64)).add (hIf 16 (3 * 64 * 28) 6)
      have hFExt2A := (hFExt1A.add (hIf 21 (3 * 64 * 56) 5)).add ((hIf 6 72 7).add (hIf 12 8 6))
      have hSrA1 := hSrA.mul hFExt1A
      have hSrA2 := hSrA1.mul hFExt2A
      have hSrA3 := hSrA2.mul hFExt2A
      refine M01.add (M01.add ?_ ?_) (M01.add ?_ ?_)
      · exact hSrA.mul (M01.foldl 14 M01.zero fun _ _ a ha _ => ha.max ((hT a).mul (hS (13 - a) true 2 2 2)))
      · have h1a := M01.foldl 11 M01.zero fun _ _ a ha _ =>
          M01.foldl (11 - a) ha fun _ _ b hb _ => hb.max (((hT a).mul (hS b false 4 4 2)).mul (hS (10 - a - b) true 4 4 2))
        exact hSrA1.mul (M01.foldl 12 h1a fun _ _ a ha _ => ha.max ((hT a).mul (hS (11 - a) true 4 4 2)))
      · have h2a := M01.foldl 8 M01.zero fun _ _ a ha _ =>
          M01.foldl (8 - a) ha fun _ _ b hb _ =>
            M01.foldl (8 - a - b) hb fun _ _ c hc _ =>
              hc.max ((((hT a).mul (hS b false 4 4 2)).mul (hS c false 4 4 2)).mul (hS (7 - a - b - c) true 4 4 2))
        have h2b := M01.foldl 9 h2a fun _ _ a ha _ =>
          M01.foldl (9 - a) ha fun _ _ b hb _ => hb.max (((hT a).mul (hS b false 4 4 2)).mul (hS (8 - a - b) true 4 4 2))
        exact hSrA2.mul (M01.foldl 10 h2b fun _ _ a ha _ => ha.max ((hT a).mul (hS (9 - a) true 4 4 2)))
      · exact hSrA3.mul hLf
    · -- tSrB
      have hFExtB := (((hF 8).mulNat (15 * 64)).add (hIf 21 (64 * 56) 5)).add ((hIf 14 (64 * 28) 6).add ((hIf 6 72 7).add (hIf 12 8 6)))
      have hSrB1e := hSrB.mul hFExtB
      have hSrB2e := hSrB1e.mul hFExtB
      refine M01.add (M01.add ?_ ?_) ?_
      · exact hSrB.mul (M01.foldl 13 M01.zero fun _ _ a ha _ => ha.max ((hT a).mul (hS (12 - a) true 3 3 3)))
      · have h2a := M01.foldl 8 M01.zero fun _ _ a ha _ =>
          M01.foldl (8 - a) ha fun _ _ b hb _ =>
            M01.foldl (8 - a - b) hb fun _ _ c hc _ =>
              hc.max ((((hT a).mul (hS b false 4 4 2)).mul (hS c false 4 4 2)).mul (hS (7 - a - b - c) true 4 4 2))
        have h2b := M01.foldl 9 h2a fun _ _ a ha _ =>
          M01.foldl (9 - a) ha fun _ _ b hb _ => hb.max (((hT a).mul (hS b false 4 4 2)).mul (hS (8 - a - b) true 4 4 2))
        exact hSrB1e.mul (M01.foldl 10 h2b fun _ _ a ha _ => ha.max ((hT a).mul (hS (9 - a) true 4 4 2)))
      · exact hSrB2e.mul hLf
  · -- t2
    have hc1 := exactNextOrdNoSR2_M01 hq 0
    have hc2 := hc1.mul (exactNextOrdNoSR2_M01 hq 1)
    have hWc2a := M01.foldl 11 M01.zero fun _ _ a ha _ =>
      M01.foldl (11 - a) ha fun _ _ b hb _ => hb.max (((hT a).mul (hI b false)).mul (hI (10 - a - b) true))
    have hWc2 := M01.foldl 12 hWc2a fun _ _ a ha _ => ha.max ((hT a).mul (hS (11 - a) true 2 2 2))
    exact hc2.mul hWc2
  · -- t3
    have hc1 := exactNextOrdNoSR2_M01 hq 0
    have hc2 := hc1.mul (exactNextOrdNoSR2_M01 hq 1)
    have hc3 := hc2.mul (exactNextOrdNoSR2_M01 hq 2)
    have hWc3a := M01.foldl 8 M01.zero fun _ _ a ha _ =>
      M01.foldl (8 - a) ha fun _ _ b hb _ =>
        M01.foldl (8 - a - b) hb fun _ _ c hc _ =>
          hc.max ((((hT a).mul (hI b false)).mul (hI c false)).mul (hI (7 - a - b - c) true))
    have hWc3b := M01.foldl 9 hWc3a fun _ _ a ha _ =>
      M01.foldl (9 - a) ha fun _ _ b hb _ =>
        hb.max ((((hT a).mul (hS b false 2 2 2)).mul (hI (8 - a - b) true)).max
                (((hT a).mul (hI b false)).mul (hS (8 - a - b) true 2 2 2)))
    have hWc3 := M01.foldl 10 hWc3b fun _ _ a ha _ => ha.max ((hT a).mul (hS (9 - a) true 3 3 3))
    exact hc3.mul hWc3
  · -- t4
    have hc1 := exactNextOrdNoSR2_M01 hq 0
    have hc2 := hc1.mul (exactNextOrdNoSR2_M01 hq 1)
    have hc3 := hc2.mul (exactNextOrdNoSR2_M01 hq 2)
    have hc4 := hc3.mul (exactNextOrdNoSR2_M01 hq 3)
    have hWc4a := M01.foldl 5 M01.zero fun _ _ a ha _ =>
      M01.foldl (5 - a) ha fun _ _ b hb _ =>
        M01.foldl (5 - a - b) hb fun _ _ c hc _ =>
          M01.foldl (5 - a - b - c) hc fun _ _ d hd _ =>
            hd.max (((((hT a).mul (hI b false)).mul (hI c false)).mul (hI d false)).mul (hI (4 - a - b - c - d) true))
    have hWc4b := M01.foldl 6 hWc4a fun _ _ a ha _ =>
      M01.foldl (6 - a) ha fun _ _ b hb _ =>
        M01.foldl (6 - a - b) hb fun _ _ c hc _ =>
          hc.max (((((hT a).mul (hS b false 2 2 2)).mul (hI c false)).mul (hI (5 - a - b - c) true)).max
            (((((hT a).mul (hI b false)).mul (hS c false 2 2 2)).mul (hI (5 - a - b - c) true)).max
             ((((hT a).mul (hI b false)).mul (hI c false)).mul (hS (5 - a - b - c) true 2 2 2))))
    have hWc4c := M01.foldl 7 hWc4b fun _ _ a ha _ =>
      M01.foldl (7 - a) ha fun _ _ b hb _ => hb.max (((hT a).mul (hS b false 3 3 3)).mul (hS (6 - a - b) true 3 3 3))
    have hWc4 := M01.foldl 8 hWc4c fun _ _ a ha _ => ha.max ((hT a).mul (hS (7 - a) true 3 3 3))
    exact hc4.mul hWc4
  · -- t5
    have hc1 := exactNextOrdNoSR2_M01 hq 0
    have hc2 := hc1.mul (exactNextOrdNoSR2_M01 hq 1)
    have hc3 := hc2.mul (exactNextOrdNoSR2_M01 hq 2)
    have hc4 := hc3.mul (exactNextOrdNoSR2_M01 hq 3)
    have hc5 := hc4.mul (exactNextOrdNoSR2_M01 hq 4)
    exact hc5.mul hLf

theorem exactUcRest_nonneg (q : Nat) : 0 ≤ exactUcRest q := (exactUcRest_M01 (le_refl q)).nn1
theorem exactUcRest_le_one (q : Nat) : exactUcRest q ≤ 1 := qAdd_le_one _ _
theorem exactUcRest_mono : Monotone exactUcRest := fun _ _ hq => (exactUcRest_M01 hq).le

/-- **Master Upward-Closure Pure-`Nat` Soundness Theorem (v8)**:
    For EVERY load `q : Nat`, `evalUpwardQ160 q = (0, t1, tRest)` is a sound `2^160`-scaled upper
    bound on `(exactUcR0 q, exactUcK1 q, exactUcRest q)`! -/
theorem exactUc_le_evalUpwardQ160 (q : Nat) :
    exactUcR0 q ≤ ((evalUpwardQ160 q).1 : ℚ) / SCALE_160 ∧
    exactUcK1 q ≤ ((evalUpwardQ160 q).2.1 : ℚ) / SCALE_160 ∧
    exactUcRest q ≤ ((evalUpwardQ160 q).2.2 : ℚ) / SCALE_160 := by
  set ctx := mkMat1D160 q 20 16
  set bin8 := mkBinTable q 3
  set p512 := binomPtsPow2 q 9
  have hMapGet : ∀ (f : Nat → Nat) (l : Nat),
      (((List.range 16).map f).getD l SCALE_160 : ℚ) / SCALE_160 =
        if l < 16 then (f l : ℚ) / SCALE_160 else 1 := by
    intro f l
    by_cases hl : l < 16
    · simp only [hl, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.getD_some]
    · have hnone : (List.range 16)[l]? = none := List.getElem?_eq_none (by simp; omega)
      simp only [hl, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        hnone, Option.map_none, Option.getD_none, div_self (ne_of_gt scale160_pos_q)]
  have hTop : ∀ l, U01 (exactTop1D q l) (((List.range 16).map fun l => evalTop1D160 ctx bin8 l).getD l SCALE_160) := by
    intro l
    refine ⟨exactTop1D_nonneg q l, exactTop1D_le_one q l, ?_⟩
    rw [hMapGet]; split_ifs
    · exact exactTop1D_le_evalTop1D160 q 20 16 l
    · exact exactTop1D_le_one q l
  have hSeg : ∀ l b x y z,
      U01 (exactSeg1D q l b x y z) (((List.range 16).map fun l => evalSeg1D160 ctx p512 l b x y z).getD l SCALE_160) := by
    intro l b x y z
    refine ⟨exactSeg1D_nonneg q l b x y z, exactSeg1D_le_one q l b x y z, ?_⟩
    rw [hMapGet]; split_ifs
    · exact exactSeg1D_le_evalSeg1D160 q 20 16 l b x y z
    · exact exactSeg1D_le_one q l b x y z
  have hIso : ∀ l b,
      U01 (exactSegIso q l b) (((List.range 16).map fun l => evalSegIso160 ctx p512 l b).getD l SCALE_160) := by
    intro l b
    refine ⟨exactSegIso_nonneg q l b, exactSegIso_le_one q l b, ?_⟩
    rw [hMapGet]; split_ifs
    · exact exactSegIso_le_evalSegIso160 q 20 16 l b
    · exact exactSegIso_le_one q l b
  have hLf : U01 (((min q 2048 : Nat) : ℚ) / 2048) (min SCALE_160 (divCeilPow2 ((min q 2048) <<< 160) 11)) := by
    refine ⟨by positivity, by rw [div_le_one (by norm_num)]; exact_mod_cast Nat.min_le_right q 2048, ?_⟩
    apply min_scale_divCeilPow2_sound (by rw [div_le_one (by norm_num)]; exact_mod_cast Nat.min_le_right q 2048)
    rw [Nat.shiftLeft_eq, show (2 ^ 160 : Nat) = SCALE_160 from scale160_eq.symm]
    push_cast
    have hS := scale160_pos_q
    rw [show (2 : ℚ) ^ 11 = 2048 by norm_num]
    field_simp; exact le_rfl
  refine ⟨by simp [exactUcR0, evalUpwardQ160], ?_, ?_⟩
  · -- (1) t1
    unfold exactUcK1 evalUpwardQ160
    dsimp only
    exact (U01.foldl 15 U01.zero fun _ _ idx ha _ => by
      set r := idx + 1
      set nt := if r ≥ 3 then r - 2 else 0
      set nb := 15 - r
      have hTB := (hTop nt).mul (hSeg nb true 0 0 1)
      have hTerm : U01 ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1))
          (min SCALE_160 (divCeilPow2 (7 * mul160 (((List.range 16).map fun l => evalTop1D160 ctx bin8 l).getD nt SCALE_160)
            (((List.range 16).map fun l => evalSeg1D160 ctx p512 l true 0 0 1).getD nb SCALE_160)) 6)) := by
        refine ⟨mul_nonneg (by norm_num) hTB.nn, by linarith [hTB.le1, hTB.nn], ?_⟩
        apply min_scale_divCeilPow2_sound (by linarith [hTB.le1, hTB.nn])
        rw [show (2 : ℚ) ^ 6 = 64 by norm_num, Nat.cast_mul, Nat.cast_ofNat]
        have hS := scale160_pos_q
        calc (7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)
            ≤ (7 / 64 : ℚ) * ((mul160 _ _ : ℚ) / SCALE_160) := mul_le_mul_of_nonneg_left hTB.ub (by norm_num)
          _ = 7 * (mul160 _ _ : ℚ) / (64 * SCALE_160) := by ring
      exact ha.add (((U01.fall q 8 9).mulNat 64).mul hTerm)).ub
  · -- (2) tRest
    unfold exactUcRest evalUpwardQ160
    dsimp only
    have hF := fun k => U01.fall q k 9
    have hIf : ∀ thr c k, U01 (if q ≥ thr then qMulNat c (exactFallPow (q - thr) k 9) else 0)
                              (if q ≥ thr then mulNat160 c (ubAllKHit160 (q - thr) k 9) else 0) :=
      fun thr c k => U01.ite fun _ => (U01.fall (q - thr) k 9).mulNat c
    -- Split into 6 subgoals (`tSr3`, `tSr2`, `t2`, `t3`, `t4`, `t5`) for fast `isDefEq`!
    refine (U01.add (U01.add ?_ ?_) (U01.add (U01.add ?_ ?_) (U01.add ?_ ?_))).ub
    · -- tSr3
      have hSr3_0 := (hF 24).mulNat (15 * 41664)
      have hSr4_0 := (hF 32).mulNat (15 * 635376)
      have hWcSr3_0 := U01.foldl 14 U01.zero fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (13 - a) true 3 3 3))
      have hFExtSr3 := ((hF 8).mulNat (15 * 64)).add (hIf 24 (3 * 64 * 56) 5)
      have hTSr3_0 := (hSr4_0.mul hLf).add ((hSr3_0.mul hWcSr3_0).add ((hSr3_0.mul hFExtSr3).mul hLf))
      have hSr3_1 := U01.ite (P := q ≥ 6) fun _ =>
        ((hF 6).mulNat (14 * 64 * 28)).mul
          ((((U01.fall (q - 6) 21 9).mulNat 56).add ((U01.fall (q - 6) 22 9).mulNat 1568)).add
           (((U01.fall (q - 6) 23 9).mulNat 12320).add ((U01.fall (q - 6) 24 9).mulNat 27720)))
      have hSr3_2 := U01.ite (P := q ≥ 12) fun _ =>
        ((hF 12).mulNat (14 * 2016 * 784)).mul ((U01.fall (q - 12) 18 9).mulNat 41664)
      exact hTSr3_0.add ((hSr3_1.add hSr3_2).mul hLf)
    · -- tSr2
      have hSrA := (hF 16).mulNat (15 * 2016)
      have hSrB1 := U01.ite (P := q ≥ 7) fun _ => ((hF 7).mulNat (14 * 64 * 8)).mul ((U01.fall (q - 7) 14 9).mulNat 28)
      have hSrB2 := U01.ite (P := q ≥ 7) fun _ => ((hF 7).mulNat (14 * 64 * 8)).mul ((U01.fall (q - 7) 15 9).mulNat 2016)
      have hSrB := hSrB1.add hSrB2
      have hFR3B := U01.ite (P := q ≥ 14) fun _ =>
        ((U01.fall (q - 14) 5 9).mulNat (64 * 56)).mul
          (((U01.fall (q - 5) 14 9).mulNat 28).add ((U01.fall (q - 5) 15 9).mulNat 448))
      have hFR3 := ((hF 16).mulNat 2016).add hFR3B
      have hFSr2Far := (hSrA.add hSrB).add hFR3
      have hFSr2A := hFSr2Far.add (hIf 16 (2 * 2016 * 784) 12)
      have hFSr2B := hFSr2Far.add (hIf 14 (2 * 2016 * 3136) 10)
      have hTSrTwo := ((hSrA.mul hFSr2A).add (hSrB.mul hFSr2B)).mul hLf
      have hFExt1A := ((hF 8).mulNat (15 * 64)).add (hIf 16 (3 * 64 * 28) 6)
      have hFExt2A := (hFExt1A.add (hIf 21 (3 * 64 * 56) 5)).add ((hIf 6 72 7).add (hIf 12 8 6))
      have hFExtB := (((hF 8).mulNat (15 * 64)).add (hIf 21 (64 * 56) 5)).add ((hIf 14 (64 * 28) 6).add ((hIf 6 72 7).add (hIf 12 8 6)))
      have hWcSrA0 := U01.foldl 14 U01.zero fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (13 - a) true 2 2 2))
      have hWcSrA1a := U01.foldl 11 U01.zero fun _ _ a ha _ =>
        U01.foldl (11 - a) ha fun _ _ b hb _ => hb.max (((hTop a).mul (hSeg b false 4 4 2)).mul (hSeg (10 - a - b) true 4 4 2))
      have hWcSrA1 := U01.foldl 12 hWcSrA1a fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (11 - a) true 4 4 2))
      have hWcSrA2a := U01.foldl 8 U01.zero fun _ _ a ha _ =>
        U01.foldl (8 - a) ha fun _ _ b hb _ =>
          U01.foldl (8 - a - b) hb fun _ _ c hc _ =>
            hc.max ((((hTop a).mul (hSeg b false 4 4 2)).mul (hSeg c false 4 4 2)).mul (hSeg (7 - a - b - c) true 4 4 2))
      have hWcSrA2b := U01.foldl 9 hWcSrA2a fun _ _ a ha _ =>
        U01.foldl (9 - a) ha fun _ _ b hb _ => hb.max (((hTop a).mul (hSeg b false 4 4 2)).mul (hSeg (8 - a - b) true 4 4 2))
      have hWcSrA2 := U01.foldl 10 hWcSrA2b fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (9 - a) true 4 4 2))
      have hSrA1 := hSrA.mul hFExt1A
      have hSrA2 := hSrA1.mul hFExt2A
      have hSrA3 := hSrA2.mul hFExt2A
      have hTSrA := ((hSrA.mul hWcSrA0).add (hSrA1.mul hWcSrA1)).add ((hSrA2.mul hWcSrA2).add (hSrA3.mul hLf))
      have hWcSrB0 := U01.foldl 13 U01.zero fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (12 - a) true 3 3 3))
      have hSrB1e := hSrB.mul hFExtB
      have hSrB2e := hSrB1e.mul hFExtB
      have hTSrB := ((hSrB.mul hWcSrB0).add (hSrB1e.mul hWcSrA2)).add (hSrB2e.mul hLf)
      exact hTSrTwo.add (hTSrA.add hTSrB)
    · -- t2
      have hc1 := exactNextOrdNoSR2_U01 q 0
      have hc2 := hc1.mul (exactNextOrdNoSR2_U01 q 1)
      have hWc2a := U01.foldl 11 U01.zero fun _ _ a ha _ =>
        U01.foldl (11 - a) ha fun _ _ b hb _ => hb.max (((hTop a).mul (hIso b false)).mul (hIso (10 - a - b) true))
      have hWc2 := U01.foldl 12 hWc2a fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (11 - a) true 2 2 2))
      exact hc2.mul hWc2
    · -- t3
      have hc1 := exactNextOrdNoSR2_U01 q 0
      have hc2 := hc1.mul (exactNextOrdNoSR2_U01 q 1)
      have hc3 := hc2.mul (exactNextOrdNoSR2_U01 q 2)
      have hWc3a := U01.foldl 8 U01.zero fun _ _ a ha _ =>
        U01.foldl (8 - a) ha fun _ _ b hb _ =>
          U01.foldl (8 - a - b) hb fun _ _ c hc _ =>
            hc.max ((((hTop a).mul (hIso b false)).mul (hIso c false)).mul (hIso (7 - a - b - c) true))
      have hWc3b := U01.foldl 9 hWc3a fun _ _ a ha _ =>
        U01.foldl (9 - a) ha fun _ _ b hb _ =>
          hb.max ((((hTop a).mul (hSeg b false 2 2 2)).mul (hIso (8 - a - b) true)).max
                  (((hTop a).mul (hIso b false)).mul (hSeg (8 - a - b) true 2 2 2)))
      have hWc3 := U01.foldl 10 hWc3b fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (9 - a) true 3 3 3))
      exact hc3.mul hWc3
    · -- t4
      have hc1 := exactNextOrdNoSR2_U01 q 0
      have hc2 := hc1.mul (exactNextOrdNoSR2_U01 q 1)
      have hc3 := hc2.mul (exactNextOrdNoSR2_U01 q 2)
      have hc4 := hc3.mul (exactNextOrdNoSR2_U01 q 3)
      have hWc4a := U01.foldl 5 U01.zero fun _ _ a ha _ =>
        U01.foldl (5 - a) ha fun _ _ b hb _ =>
          U01.foldl (5 - a - b) hb fun _ _ c hc _ =>
            U01.foldl (5 - a - b - c) hc fun _ _ d hd _ =>
              hd.max (((((hTop a).mul (hIso b false)).mul (hIso c false)).mul (hIso d false)).mul (hIso (4 - a - b - c - d) true))
      have hWc4b := U01.foldl 6 hWc4a fun _ _ a ha _ =>
        U01.foldl (6 - a) ha fun _ _ b hb _ =>
          U01.foldl (6 - a - b) hb fun _ _ c hc _ =>
            hc.max (((((hTop a).mul (hSeg b false 2 2 2)).mul (hIso c false)).mul (hIso (5 - a - b - c) true)).max
              (((((hTop a).mul (hIso b false)).mul (hSeg c false 2 2 2)).mul (hIso (5 - a - b - c) true)).max
               ((((hTop a).mul (hIso b false)).mul (hIso c false)).mul (hSeg (5 - a - b - c) true 2 2 2))))
      have hWc4c := U01.foldl 7 hWc4b fun _ _ a ha _ =>
        U01.foldl (7 - a) ha fun _ _ b hb _ => hb.max (((hTop a).mul (hSeg b false 3 3 3)).mul (hSeg (6 - a - b) true 3 3 3))
      have hWc4 := U01.foldl 8 hWc4c fun _ _ a ha _ => ha.max ((hTop a).mul (hSeg (7 - a) true 3 3 3))
      exact hc4.mul hWc4
    · -- t5
      have hc1 := exactNextOrdNoSR2_U01 q 0
      have hc2 := hc1.mul (exactNextOrdNoSR2_U01 q 1)
      have hc3 := hc2.mul (exactNextOrdNoSR2_U01 q 2)
      have hc4 := hc3.mul (exactNextOrdNoSR2_U01 q 3)
      have hc5 := hc4.mul (exactNextOrdNoSR2_U01 q 4)
      exact hc5.mul hLf

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
