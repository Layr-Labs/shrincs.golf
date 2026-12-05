import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JBridge2

/-!
# RHO-B1 · `J`, part 3: the evaluator total as a signed packed polynomial

* `pdfs_specB`: `pdfs_spec` for leaves known only for `D ≤ 63 N'` (`D ≤ Wb k · N'` is an invariant).
* `jTop_eq`, `zv_jTop`: `zv (jTop d) = Σ_{t < 120} CJ d t · XH^t`.
* `CJ_eq_bal`: every `CJ d t` is a balanced base-`XH` digit of `zv (jTop d)` (`|CJ| < XH / 2`).
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

theorem KH_lt : BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 * 128 < XH := by
  unfold BGS_NK XH; decide +kernel

/-- Total weight of the LCA depths `< k`: `Σ_{j<k} 2^(5-j)`. -/
def Wb (k : Nat) : Nat := 64 - 2 ^ (6 - k)

theorem Wb_step (k : Nat) (hk : k < 6) : Wb k + wt k = Wb (k + 1) := by
  interval_cases k <;> rfl
theorem Wb_mono (k : Nat) (hk : k < 6) : Wb k ≤ Wb (k + 1) := by interval_cases k <;> decide
theorem Wb_le (k : Nat) (hk : k ≤ 6) : Wb k ≤ 63 := by interval_cases k <;> decide

theorem pdfs_specB (leaf : PSt → Nat × Nat) (L : Nat → Nat → (Nat → Bool) → Nat → Nat × Nat)
    (hleaf : ∀ a q1 q2 D s, D ≤ 63 * BGS_NK → leaf ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
      sg s (ksum q1 fun r1 => ksum q2 fun r2 => L r1 r2 a D))
    (hz : ∀ r1 r2 a D, cnt a = 0 → L r1 r2 a D = 0) :
    ∀ n k, k + n ≤ 6 → ∀ a q1 q2 D s, D ≤ Wb k * BGS_NK →
      pdfs leaf (rows k n) k ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
        sg s (ksum q1 fun r1 => ksum q2 fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) k n a D 0)
  | 0, k, hk, a, q1, q2, D, s, hD => by
    simp only [rows, List.range'_zero, List.map_nil, pdfs, Phi]
    exact hleaf a q1 q2 D s (le_trans hD (Nat.mul_le_mul_right _ (Wb_le k (by omega))))
  | n + 1, k, hkn, a, q1, q2, D, s, hD => by
    have hk6 : k < 6 := by omega
    have hz' : ∀ r1 r2 a D fs, cnt a = 0 → (fun a D (_ : Nat) => L r1 r2 a D) a D fs = 0 :=
      fun r1 r2 a D _ h => hz r1 r2 a D h
    rw [rows_succ]
    simp only [pdfs]
    rw [foldl_cond2]
    have h0 : p0 k ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
        ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D + wt k * cnt a, s⟩ := by
      simp only [p0, pop_kl, wt, if_pos hk6]
    have hD0 : D + wt k * cnt a ≤ Wb (k + 1) * BGS_NK := by
      rw [← Wb_step k hk6, Nat.add_mul]; exact Nat.add_le_add hD (Nat.mul_le_mul_left _ (cnt_le a))
    rw [h0, pdfs_specB leaf L hleaf hz n (k + 1) (by omega) a q1 q2 _ s hD0]
    have hc : ∀ c ∈ List.range' 1 (bgsCap k),
        (if (pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩).dead = true then 0
          else pdfs leaf (rows (k + 1) n) (k + 1) (pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩)) +
        (if (pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩).dead = true then 0
          else pdfs leaf (rows (k + 1) n) (k + 1) (pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩)) =
        sg s (swp (ksum (fun r => q1 r && decide (digNat r k = c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k ≤ c))
              (fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)) +
          ksum (fun r => q1 r && decide (digNat r k < c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k = c))
              (fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)))) := by
      intro c hcm
      simp only [List.mem_range'] at hcm
      have hP := pqP_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hQ := pqQ_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hL := leB_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hA : pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
            ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
          ⟨bitsOf keptList (andLt a k c), bitsOf keptList (fun r => q1 r && decide (digNat r k = c)),
            bitsOf keptList (fun r => q2 r && decide (digNat r k ≤ c)), D, !s⟩ := by
        simp only [pA, hP, hQ, hL, land_kl] <;> rfl
      have hB : pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
            ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
          ⟨bitsOf keptList (andLt a k c), bitsOf keptList (fun r => q1 r && decide (digNat r k < c)),
            bitsOf keptList (fun r => q2 r && decide (digNat r k = c)), D, !s⟩ := by
        simp only [pB, hP, hQ, land_kl] <;> rfl
      rw [hA, hB, swp_add, sg_add, ← sg_not, ← sg_not]
      have hdead : ∀ (x1 x2 : Nat → Bool),
          (if (⟨bitsOf keptList (andLt a k c), bitsOf keptList x1, bitsOf keptList x2, D, !s⟩ : PSt).dead = true
            then 0 else pdfs leaf (rows (k + 1) n) (k + 1)
              ⟨bitsOf keptList (andLt a k c), bitsOf keptList x1, bitsOf keptList x2, D, !s⟩) =
          sg (!s) (ksum x1 fun r1 => ksum x2 fun r2 =>
            Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0) := by
        intro x1 x2
        split_ifs with hd
        · simp only [PSt.dead, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with (hd | hd) | hd
          · have h0 := cnt_zero_of_bits hd
            rw [ksum_congr (g := fun _ => 0) (fun r1 _ => by
              rw [ksum_congr (g := fun _ => 0) (fun r2 _ =>
                Phi_zero _ (hz' r1 r2) (emx r1 r2) n (k + 1) _ D 0 h0), ksum_zero]), ksum_zero, sg_zero]
          · rw [ksum_eq_zero_of_cnt (cnt_zero_of_bits hd), sg_zero]
          · rw [ksum_congr (g := fun _ => 0) (fun r1 _ => ksum_eq_zero_of_cnt (cnt_zero_of_bits hd) _),
              ksum_zero, sg_zero]
        · exact pdfs_specB leaf L hleaf hz n (k + 1) (by omega) _ _ _ D (!s)
            (le_trans hD (Nat.mul_le_mul_right _ (Wb_mono k hk6)))
      rw [hdead, hdead]
    simp only [rowOf, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun c hcm => hc c hcm)]
    have hsum := ksum_split2 q1 q2 k (by omega)
      (fun c r1 r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)
    rw [sum_sg_swp, hsum, ← sg_add, ← ksum_swp, ← ksum_add]
    congr 1; apply ksum_congr; intro r1 _
    rw [← ksum_swp, ← ksum_add]; apply ksum_congr; intro r2 _
    rw [Phi.eq_2, Phi_fs (L r1 r2) (emx r1 r2) n (k + 1) a _ (0 + cnt a * wf k) 0]


/-! ### The `J` evaluator total -/

def jTop (d : Nat) : Nat × Nat := pdfs (leafJ d) (rows 0 d) 0 pinit

theorem blk_zero (v : Nat) : blk 0 v = 0 := by simp [blk]

theorem PhiH_zero (d r : Nat) (a : Nat → Bool) (D : Nat) (h : cnt a = 0) : PhiH d r a D = 0 :=
  Phi_zero LH LH_zero (digs r) (6 - d) (d + 1) a D 0 h

theorem LJ_zero (d r1 r2 : Nat) (a : Nat → Bool) (D : Nat) (h : cnt a = 0) : LJ d r1 r2 a D = 0 := by
  unfold LJ; rw [PhiH_zero d r1 a D h, PhiH_zero d r2 a 0 h]
  simp only [conv, Prod.fst_zero, Prod.snd_zero, blk_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_mul,
    Finset.sum_const_zero]; rfl

theorem jTop_eq (d : Nat) (hd : d ≤ 5) :
    jTop d = ksum (fun _ => true) fun r1 => ksum (fun _ => true) fun r2 =>
      Phi (fun a D _ => LJ d r1 r2 a D) (emx r1 r2) 0 d (fun _ => true) 0 0 := by
  unfold jTop pinit
  rw [ones_kl, pdfs_specB (leafJ d) (LJ d) (fun a q1 q2 D s hD => leafJ_spec d hd a q1 q2 D s hD)
    (fun r1 r2 a D h => LJ_zero d r1 r2 a D h) d 0 (by omega) _ _ _ 0 true (Nat.zero_le _)]
  rfl

/-! ### Signed packed expansion -/

/-- Signed field `f` of the high half-sum. -/
def hZ (d r : Nat) (a : Nat → Bool) (D f : Nat) : Int := (hP d r a D f : Int) - hN d r a D f

/-- Coefficient of `X^w` in `(Σ_{m<10} A m X^m)(Σ_{m<10} B m X^m)`. -/
def convCoef (A B : Nat → Int) (w : Nat) : Int :=
  ∑ m ∈ Finset.range 10, if m ≤ w ∧ w - m < 10 then A m * B (w - m) else 0

theorem poly_mul10 (A B : Nat → Int) (X : Int) :
    (∑ m ∈ Finset.range 10, A m * X ^ m) * (∑ m ∈ Finset.range 10, B m * X ^ m) =
      ∑ w ∈ Finset.range 20, convCoef A B w * X ^ w := by
  simp only [convCoef, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem blkZ (d r : Nat) (a : Nat → Bool) (D v : Nat) (hd : d ≤ 5) (hD : D ≤ 63 * BGS_NK) (hv : v ≤ 4) :
    (blk (PhiH d r a D).1 v : Int) - blk (PhiH d r a D).2 v = ∑ m ∈ Finset.range 10, hZ d r a D (10 * v + m) * (XH : Int) ^ m := by
  have hb : ∀ f < 50, hP d r a D f < XH ∧ hN d r a D f < XH := fun f hf =>
    ⟨lt_of_le_of_lt (hP_le d r a D f hD hf) KH_lt, lt_of_le_of_lt (hN_le d r a D f hD hf) KH_lt⟩
  rw [PhiH_fields d hd, blk_eq _ (fun f hf => (hb f hf).1) v hv, blk_eq _ (fun f hf => (hb f hf).2) v hv]
  simp only [hZ, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro m _; ring

theorem zv_LJ (d r1 r2 : Nat) (a : Nat → Bool) (D : Nat) (hd : d ≤ 5) (hD : D ≤ 63 * BGS_NK) :
    zv (LJ d r1 r2 a D) = ∑ i ∈ Finset.range 6, ∑ w ∈ Finset.range 20,
      convCoef (fun m => hZ d r1 a D (10 * jv1 i + m)) (fun m => hZ d r2 a 0 (10 * jv2 i + m)) w *
        (XH : Int) ^ (20 * i + w) := by
  unfold LJ conv zv
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hv := jv_le i (Finset.mem_range.mp hi)
  have e : ((blk (PhiH d r1 a D).1 (jv1 i) : Int) * blk (PhiH d r2 a 0).1 (jv2 i) +
        (blk (PhiH d r1 a D).2 (jv1 i) : Int) * blk (PhiH d r2 a 0).2 (jv2 i)) * (XH : Int) ^ (20 * i) -
      ((blk (PhiH d r1 a D).1 (jv1 i) : Int) * blk (PhiH d r2 a 0).2 (jv2 i) +
        (blk (PhiH d r1 a D).2 (jv1 i) : Int) * blk (PhiH d r2 a 0).1 (jv2 i)) * (XH : Int) ^ (20 * i) =
      ((blk (PhiH d r1 a D).1 (jv1 i) : Int) - blk (PhiH d r1 a D).2 (jv1 i)) *
        ((blk (PhiH d r2 a 0).1 (jv2 i) : Int) - blk (PhiH d r2 a 0).2 (jv2 i)) * (XH : Int) ^ (20 * i) := by ring
  rw [e, blkZ d r1 a D (jv1 i) hd hD hv.1, blkZ d r2 a 0 (jv2 i) hd (Nat.zero_le _) hv.2, poly_mul10,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro w _; rw [pow_add]; ring

theorem Iv_0d (d : Nat) (hd : d ≤ 5) : 0 + d ≤ 7 := by omega

abbrev aL (r1 r2 : Nat) (SL : Finset (Fin 7)) : Nat → Bool := aS (fun _ => true) (emx r1 r2) SL
abbrev DL (d r1 r2 : Nat) (SL : Finset (Fin 7)) : Nat := Dsum (fun _ => true) (emx r1 r2) SL (Iv 0 d)
abbrev okL (r1 r2 : Nat) (SL : Finset (Fin 7)) : Prop := ∀ i ∈ SL, 1 ≤ emx r1 r2 i.val

/-- Signed coefficient of `XH^t` in `zv (jTop d)` (`t = 20 i + w`). -/
def CJ (d t : Nat) : Int := ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ SL ∈ (Iv 0 d).powerset,
  if okL r1.val r2.val SL then (-1 : Int) ^ SL.card *
    convCoef (fun m => hZ d r1.val (aL r1.val r2.val SL) (DL d r1.val r2.val SL) (10 * jv1 (t / 20) + m))
             (fun m => hZ d r2.val (aL r1.val r2.val SL) 0 (10 * jv2 (t / 20) + m)) (t % 20)
  else 0

theorem DL_le (d r1 r2 : Nat) (SL : Finset (Fin 7)) : DL d r1 r2 SL ≤ 63 * BGS_NK := Dsum_le' _ _ _ _

theorem zv_jTop (d : Nat) (hd : d ≤ 5) : zv (jTop d) = ∑ t ∈ Finset.range 120, CJ d t * (XH : Int) ^ t := by
  rw [jTop_eq d hd, zv_ksum_true]
  simp only [zv_ksum_true]
  simp only [CJ, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r1 _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r2 _
  rw [Phi_unroll _ (emx r1.val r2.val) d 0 (by omega), zv_finset_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro SL _
  rw [zv_ite]
  by_cases h : okL r1.val r2.val SL
  · rw [if_pos h, zv_sgc, Nat.zero_add, zv_LJ d r1.val r2.val _ _ hd (DL_le d r1.val r2.val SL),
      show (120 : Nat) = 6 * 20 from rfl, sum_range_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w hw
    simp only [Finset.mem_range] at hi hw
    have e1 : (i * 20 + w) / 20 = i := by omega
    have e2 : (i * 20 + w) % 20 = w := by omega
    rw [if_pos h, e1, e2, show i * 20 + w = 20 * i + w from by ring]; ring
  · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro t _; rw [if_neg h, zero_mul]

/-! ### Bounds and extraction -/

theorem hZ_abs (d r : Nat) (a : Nat → Bool) (D f : Nat) (hD : D ≤ 63 * BGS_NK) (hf : f < 50) :
    |hZ d r a D f| ≤ KH := by
  unfold hZ
  have h1 := hP_le d r a D f hD hf
  have h2 := hN_le d r a D f hD hf
  have : (BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 * 128 : Nat) = KH := by unfold KH; rfl
  rw [this] at h1 h2
  rw [abs_le]; constructor <;> omega

theorem convCoef_abs (A B : Nat → Int) (K : Nat) (hA : ∀ m < 10, |A m| ≤ K) (hB : ∀ m < 10, |B m| ≤ K) (w : Nat) :
    |convCoef A B w| ≤ 10 * K * K := by
  unfold convCoef
  calc |∑ m ∈ Finset.range 10, _| ≤ ∑ m ∈ Finset.range 10, (K * K : Int) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
        split_ifs with h
        · rw [abs_mul]; exact mul_le_mul (hA m (Finset.mem_range.mp hm)) (hB _ (by omega)) (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
    _ = 10 * K * K := by simp; ring

def MJ : Nat := BGS_NK * BGS_NK * 32 * (10 * KH * KH)

theorem boundMJ : MJ < XH / 2 := by unfold MJ KH BGS_NK XH; decide +kernel

theorem CJ_abs (d t : Nat) (hd : d ≤ 5) (ht : t < 120) : |CJ d t| ≤ MJ := by
  unfold CJ MJ
  have hi : t / 20 < 6 := by omega
  have hv := jv_le (t / 20) hi
  calc |∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ SL ∈ (Iv 0 d).powerset, _|
      ≤ ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ SL ∈ (Iv 0 d).powerset, ((10 * KH * KH : Nat) : Int) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r1 _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r2 _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun SL _ => ?_)
        split_ifs
        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; push_cast
          exact convCoef_abs _ _ KH (fun m hm => hZ_abs _ _ _ _ _ (DL_le _ _ _ _) (by omega))
            (fun m hm => hZ_abs _ _ _ _ _ (Nat.zero_le _) (by omega)) _
        · rw [abs_zero]; positivity
    _ ≤ ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ((32 * (10 * KH * KH) : Nat) : Int) := by
        apply Finset.sum_le_sum; intro r1 _; apply Finset.sum_le_sum; intro r2 _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (Iv 0 d).powerset.card ≤ 32 := by
          rw [Finset.card_powerset]
          have : (Iv 0 d).card ≤ 5 := by
            calc (Iv 0 d).card ≤ (Finset.univ.filter fun i : Fin 7 => i.val < 5).card :=
                  Finset.card_le_card (fun i hi => by simp only [Iv, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩)
              _ = 5 := by decide
          calc 2 ^ (Iv 0 d).card ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) this
            _ = 32 := rfl
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (BGS_NK * BGS_NK * 32 * (10 * KH * KH) : Nat) := by
        rw [Finset.sum_const, Finset.sum_const, card_keptRanks]; simp only [nsmul_eq_mul]; push_cast; ring

theorem XH_half : XH - XH / 2 = XH / 2 := by unfold XH; decide +kernel

theorem CJ_eq_bal (d t : Nat) (hd : d ≤ 5) (ht : t < 120) : CJ d t = balAt XH 120 (zv (jTop d)) t := by
  rw [zv_jTop d hd]
  unfold balAt
  apply bal_extract XH (by unfold XH; positivity) (CJ d) 120 _ t ht
  intro j hj
  have h1 := CJ_abs d j hd hj
  have h2 := boundMJ
  rw [XH_half]
  generalize MJ = N0 at h1 h2
  generalize XH / 2 = K at h2 ⊢
  have h2' : (N0 : Int) < K := by exact_mod_cast h2
  have h3 := neg_abs_le (CJ d j)
  have h4 := le_abs_self (CJ d j)
  constructor <;> omega

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
