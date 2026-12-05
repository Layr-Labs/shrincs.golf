import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.SemBridge
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Assemble

/-!
# RHO-B1 · `F3`: the packed kernel total determines every `ieF3Sum` exactly

`f3Top = dfs1 leafF3 (rows 0 6) 0 sinit` (the slice certificates pin it to a literal).
`zv f3Top = Σ_{i < 900} CF3 i · XB^i` with `CF3 (150 d + 50 x + 10 v + k) = ieF3Sum (v+x+k) v x d`
(`v ≥ 1`) and every `|CF3 i| < XB / 2`, so `ieF3Sum` is the balanced base-`XB` digit (`ieF3Sum_eq_bal`).
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

theorem zv_pair0 (x : Nat) : zv (x, 0) = (x : Int) := by simp only [zv, Nat.cast_zero, sub_zero]

/-! ### 1. The evaluator as a semantic recursion -/

def Lf3 (a : Nat → Bool) (D fs : Nat) : Nat × Nat := (qaN (XB ^ 10) (cnt a) * gF3 D fs, 0)

theorem Lf3_zero (a : Nat → Bool) (D fs : Nat) (h : cnt a = 0) : Lf3 a D fs = 0 := by
  simp only [Lf3, h, qaN_zero', Nat.zero_mul]; rfl

theorem leafF3_spec (a q : Nat → Bool) (D fs : Nat) (s : Bool) :
    leafF3 ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ = sg s (ksum q fun r => Phi Lf3 (digs r) 6 1 a D fs) :=
  leaf1_spec (XB ^ 10) gF3 a q D fs s

def f3Top : Nat × Nat := dfs1 leafF3 (rows 0 6) 0 sinit

theorem f3Top_eq : f3Top = ksum (fun _ => true) fun r => Phi Lf3 (digs r) 0 7 (fun _ => true) 0 0 := by
  have hz : ∀ r a D fs, cnt a = 0 → Phi Lf3 (digs r) 6 1 a D fs = 0 :=
    fun r a D fs h => Phi_zero Lf3 Lf3_zero (digs r) 1 6 a D fs h
  have hs := dfs1_spec leafF3 (fun r a D fs => Phi Lf3 (digs r) 6 1 a D fs) leafF3_spec hz 6 0 (le_refl _)
    (fun _ => true) (fun _ => true) 0 0 true
  unfold f3Top sinit
  rw [ones_kl, hs]
  show ksum _ _ = _
  apply ksum_congr; intro r _
  have := Phi_comp Lf3 (digs r) 1 6 0 (fun _ => true) 0 0
  simpa using this

theorem Iv_07 : Iv 0 7 = Finset.univ := by
  ext i; simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

/-- Abbreviations of the per-`(r, S)` quantities. -/
abbrev Aq (r : Nat) (S : Finset (Fin 7)) : Nat := cnt (aS (fun _ => true) (digs r) S)
abbrev Dq (r : Nat) (S : Finset (Fin 7)) : Nat := Dsum (fun _ => true) (digs r) S Finset.univ
abbrev Fq (r : Nat) (S : Finset (Fin 7)) : Nat := Fsum (fun _ => true) (digs r) S Finset.univ
abbrev okS (r : Nat) (S : Finset (Fin 7)) : Prop := ∀ i ∈ S, 1 ≤ digs r i.val

theorem zv_f3Top : zv f3Top = ∑ r ∈ keptRanks, ∑ S : Finset (Fin 7),
    if okS r.val S then (-1 : Int) ^ S.card * ((qaN (XB ^ 10) (Aq r.val S) * gF3 (Dq r.val S) (Fq r.val S) : Nat) : Int)
    else 0 := by
  rw [f3Top_eq, zv_ksum_true]
  apply Finset.sum_congr rfl; intro r _
  rw [Phi_unroll Lf3 (digs r.val) 7 0 (le_refl _), Iv_07, Finset.powerset_univ, zv_finset_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [zv_ite]
  by_cases h : okS r.val S
  · rw [if_pos h, if_pos h, zv_sgc, Lf3, zv_pair0, Nat.zero_add, Nat.zero_add]
  · rw [if_neg h, if_neg h]

/-! ### 2. Expansion of the packed product -/

def qc (w A : Nat) : Nat := if w = 0 then 0 else A ^ w

theorem qaN_sum (A : Nat) : qaN (XB ^ 10) A = ∑ w ∈ Finset.range 5, qc w A * XB ^ (10 * w) := by
  simp only [qaN, Finset.sum_range_succ, Finset.sum_range_zero, qc, nadd, nmul]; norm_num; ring

theorem pwN_sum (B R : Nat) : pwN B R = ∑ k ∈ Finset.range 10, R ^ k * B ^ k := by
  simp only [pwN, Finset.sum_range_succ, Finset.sum_range_zero, nadd, nmul]; ring

theorem hor3_sum (F : Nat) : hor [1, 1, 1] (F * XB ^ 50) = ∑ x ∈ Finset.range 3, F ^ x * XB ^ (50 * x) := by
  simp only [hor, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem foldr_add_sum (T : Nat → Nat) : ∀ l : List Nat, l.foldr (fun d acc => acc + T d) 0 = (l.map T).sum
  | [] => rfl
  | x :: l => by rw [List.foldr_cons, foldr_add_sum T l, List.map_cons, List.sum_cons, Nat.add_comm]

theorem gF3_sum (D fs : Nat) : gF3 D fs = ∑ d ∈ Finset.range 6,
    XB ^ (150 * d) * hor [1, 1, 1] (fsGet fs d * XB ^ 50) * pwN XB (D - fsGet fs d) := by
  unfold gF3
  rw [foldr_add_sum (fun d => XB ^ (150 * d) * hor [1, 1, 1] (fsGet fs d * XB ^ 50) * pwN XB (D - fsGet fs d)),
    finset_sum_range_list]

theorem f3_block (A F R d : Nat) :
    (∑ w ∈ Finset.range 5, qc w A * XB ^ (10 * w)) * (XB ^ (150 * d) * hor [1, 1, 1] (F * XB ^ 50) * pwN XB R) =
      ∑ x ∈ Finset.range 3, ∑ w ∈ Finset.range 5, ∑ k ∈ Finset.range 10,
        qc w A * F ^ x * R ^ k * XB ^ (150 * d + 50 * x + 10 * w + k) := by
  rw [hor3_sum, pwN_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Field `i` of the packed `F3` leaf value. -/
def f3coef (A D fs i : Nat) : Nat :=
  qc (i % 50 / 10) A * fsGet fs (i / 150) ^ (i % 150 / 50) * (D - fsGet fs (i / 150)) ^ (i % 10)

theorem f3_flat (A D fs : Nat) :
    qaN (XB ^ 10) A * gF3 D fs = ∑ i ∈ Finset.range 900, f3coef A D fs i * XB ^ i := by
  rw [qaN_sum, gF3_sum, Finset.mul_sum, show (900 : Nat) = 6 * 150 from rfl, sum_range_mul]
  apply Finset.sum_congr rfl; intro d hd
  rw [f3_block, show (150 : Nat) = 3 * 50 from rfl, sum_range_mul]
  apply Finset.sum_congr rfl; intro x hx
  rw [show (50 : Nat) = 5 * 10 from rfl, sum_range_mul]
  apply Finset.sum_congr rfl; intro w hw
  apply Finset.sum_congr rfl; intro k hk
  simp only [Finset.mem_range] at hd hx hw hk
  have e1 : (d * (3 * 50) + (x * 50 + (w * 10 + k))) / 150 = d := by omega
  have e2 : (d * (3 * 50) + (x * 50 + (w * 10 + k))) % 150 / 50 = x := by omega
  have e3 : (d * (3 * 50) + (x * 50 + (w * 10 + k))) % 50 / 10 = w := by omega
  have e4 : (d * (3 * 50) + (x * 50 + (w * 10 + k))) % 10 = k := by omega
  simp only [f3coef, e1, e2, e3, e4]
  congr 1; congr 1; ring

/-! ### 3. Coefficients and their bounds -/

/-- Signed coefficient of `XB^i` in `zv f3Top`. -/
def CF3 (i : Nat) : Int := ∑ r ∈ keptRanks, ∑ S : Finset (Fin 7),
  if okS r.val S then (-1 : Int) ^ S.card * (f3coef (Aq r.val S) (Dq r.val S) (Fq r.val S) i : Int) else 0

theorem zv_f3Top_flat : zv f3Top = ∑ i ∈ Finset.range 900, CF3 i * (XB : Int) ^ i := by
  rw [zv_f3Top]
  simp only [CF3, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  split_ifs
  · rw [f3_flat, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_mul, Nat.cast_pow]; ring
  · symm; apply Finset.sum_eq_zero; intro i _; rw [zero_mul]

theorem wt_sum : ∑ j : Fin 7, wt j.val = 63 := by decide

theorem Dsum_le (t : Nat → Nat) (S : Finset (Fin 7)) : Dsum (fun _ => true) t S Finset.univ ≤ 63 * BGS_NK := by
  unfold Dsum
  calc ∑ j ∈ Finset.univ \ S, wt j.val * cnt (aS (fun _ => true) t (S.filter fun i => i.val < j.val))
      ≤ ∑ j ∈ Finset.univ \ S, wt j.val * BGS_NK := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (cnt_le _)
    _ ≤ ∑ j : Fin 7, wt j.val * BGS_NK := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
    _ = 63 * BGS_NK := by rw [← Finset.sum_mul, wt_sum]

def M3 : Nat := BGS_NK ^ 4 * (2 ^ 16) ^ 2 * (63 * BGS_NK) ^ 9

attribute [local irreducible] M3

theorem f3coef_le (A D fs i : Nat) (hA : A ≤ BGS_NK) (hD : D ≤ 63 * BGS_NK) (hi : i < 900) :
    f3coef A D fs i ≤ M3 := by
  unfold f3coef; unfold M3
  have hw : i % 50 / 10 ≤ 4 := by omega
  have hx : i % 150 / 50 ≤ 2 := by omega
  have hk : i % 10 ≤ 9 := by omega
  have hF : fsGet fs (i / 150) ≤ 2 ^ 16 := by unfold fsGet; exact le_of_lt (Nat.mod_lt _ (by positivity))
  have hR : D - fsGet fs (i / 150) ≤ 63 * BGS_NK := le_trans (Nat.sub_le _ _) hD
  have hq : qc (i % 50 / 10) A ≤ BGS_NK ^ 4 := by
    unfold qc; split_ifs
    · exact Nat.zero_le _
    · calc A ^ (i % 50 / 10) ≤ BGS_NK ^ (i % 50 / 10) := Nat.pow_le_pow_left hA _
        _ ≤ BGS_NK ^ 4 := Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hw
  have h2 : fsGet fs (i / 150) ^ (i % 150 / 50) ≤ (2 ^ 16) ^ 2 :=
    le_trans (Nat.pow_le_pow_left hF _) (Nat.pow_le_pow_right (by norm_num) hx)
  have h3 : (D - fsGet fs (i / 150)) ^ (i % 10) ≤ (63 * BGS_NK) ^ 9 :=
    le_trans (Nat.pow_le_pow_left hR _) (Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hk)
  exact Nat.mul_le_mul (Nat.mul_le_mul hq h2) h3

theorem CF3_abs_le (i : Nat) (hi : i < 900) : |CF3 i| ≤ (BGS_NK * 128 * M3 : Nat) := by
  unfold CF3
  calc |∑ r ∈ keptRanks, ∑ S : Finset (Fin 7), _|
      ≤ ∑ r ∈ keptRanks, |∑ S : Finset (Fin 7), (if okS r.val S then (-1 : Int) ^ S.card *
          (f3coef (Aq r.val S) (Dq r.val S) (Fq r.val S) i : Int) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ keptRanks, ∑ S : Finset (Fin 7), (M3 : Int) := by
        apply Finset.sum_le_sum; intro r _
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S _ => ?_)
        split_ifs
        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact_mod_cast f3coef_le _ _ _ i (cnt_le _) (Dsum_le _ _) hi
        · rw [abs_zero]; exact Nat.cast_nonneg _
    _ = (BGS_NK * 128 * M3 : Nat) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, card_keptRanks, Fintype.card_finset,
          Fintype.card_fin]
        simp only [nsmul_eq_mul]; push_cast; ring

theorem bound_F3 : BGS_NK * 128 * M3 < XB / 2 := by unfold M3 BGS_NK XB; decide

theorem XB_half : XB - XB / 2 = XB / 2 := by unfold XB; decide

/-- Balanced digit `i` of a signed packed value. -/
def balAt (B F : Nat) (V : Int) (i : Nat) : Int :=
  (((V + ∑ j ∈ Finset.range F, ((B / 2 : Nat) : Int) * (B : Int) ^ j).toNat / B ^ i % B : Nat) : Int) - ((B / 2 : Nat) : Int)

theorem CF3_eq_bal (i : Nat) (hi : i < 900) : CF3 i = balAt XB 900 (zv f3Top) i := by
  rw [zv_f3Top_flat]
  unfold balAt
  apply bal_extract XB (by unfold XB; positivity) CF3 900 _ i hi
  intro j hj
  have h1 := CF3_abs_le j hj
  have h2 := bound_F3
  rw [XB_half]
  generalize BGS_NK * 128 * M3 = N0 at h1 h2
  generalize XB / 2 = K at h2 ⊢
  have h2' : (N0 : Int) < K := by exact_mod_cast h2
  have h3 := neg_abs_le (CF3 j)
  have h4 := le_abs_self (CF3 j)
  constructor <;> omega

/-! ### 4. Coefficients are the table numerators -/

theorem digs_fin (r : Fin BGS_N) : ∀ i : Fin 7, digs r.val i.val = digv r i := fun i => digNat_fin r i

theorem Ac_zero_of_not_ok (r : Fin BGS_N) (S : Finset (Fin 7)) (h : ¬ okS r.val S) : Ac (digv r) S = 0 := by
  simp only [okS, not_forall, not_le, Nat.lt_one_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  unfold Ac; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy; have := hy i hi; rw [← digs_fin r i, h0] at this; omega

theorem CF3_eq_ieF3Sum (n v x : Nat) (d : Fin 6) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hx : x ≤ 2) (hk : n - v - x ≤ 9)
    (hn : v + x ≤ n) :
    CF3 (150 * d.val + 50 * x + 10 * v + (n - v - x)) = ieF3Sum n v x d := by
  unfold CF3 ieF3Sum
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro S _
  have e1 : (150 * d.val + 50 * x + 10 * v + (n - v - x)) / 150 = d.val := by omega
  have e2 : (150 * d.val + 50 * x + 10 * v + (n - v - x)) % 150 / 50 = x := by omega
  have e3 : (150 * d.val + 50 * x + 10 * v + (n - v - x)) % 50 / 10 = v := by omega
  have e4 : (150 * d.val + 50 * x + 10 * v + (n - v - x)) % 10 = n - v - x := by omega
  have hA : Aq r.val S = Ac (digv r) S := cnt_aS _ _ (digs_fin r) S
  have hD : Dq r.val S = Dc (digv r) S := Dsum_univ _ _ (digs_fin r) S
  have hF : fsGet (Fq r.val S) d.val = Fc (digv r) S d := fsGet_Fsum _ _ (digs_fin r) S d
  simp only [f3coef, e1, e2, e3, e4, qc, show v ≠ 0 from by omega, if_false]
  rw [hA, hD, hF, Dc_sub_Fc]
  split_ifs with h
  · push_cast; ring
  · simp only [Ac_zero_of_not_ok r S h, Nat.cast_zero, zero_pow (show v ≠ 0 by omega), mul_zero, zero_mul]

/-- Every in-range `F3` numerator is a balanced digit of the evaluator total. -/
theorem ieF3Sum_eq_bal (n v x : Nat) (d : Fin 6) (hv : 1 ≤ v) (hvx : v + x ≤ 3) (hn : v + x ≤ n) (hn10 : n ≤ 10) :
    ieF3Sum n v x d = balAt XB 900 (zv f3Top) (150 * d.val + 50 * x + 10 * v + (n - v - x)) := by
  rw [← CF3_eq_ieF3Sum n v x d hv (by omega) (by omega) (by omega) hn]
  exact CF3_eq_bal _ (by have := d.isLt; omega)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
