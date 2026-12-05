import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F3Bridge

/-!
# RHO-B1 · `f2`: the packed kernel total determines every `ieF2Sum` exactly

`f2Top = pdfs leafF2 (rows 0 6) 0 pinit`; `zv f2Top = Σ_{i < 50} CF2 i · XB^i` with
`CF2 (10 v + k) = ieF2Sum (v + k) v` (`v ≥ 1`) and `|CF2 i| < XB / 2` (`ieF2Sum_eq_bal`).
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

def Lf2 (a : Nat → Bool) (D _fs : Nat) : Nat × Nat := (qaN (XB ^ 10) (cnt a) * pwN XB D, 0)

theorem Lf2_zero (a : Nat → Bool) (D fs : Nat) (h : cnt a = 0) : Lf2 a D fs = 0 := by
  simp only [Lf2, h, qaN_zero', Nat.zero_mul]; rfl

def f2Top : Nat × Nat := pdfs leafF2 (rows 0 6) 0 pinit

theorem f2Top_eq : f2Top = ksum (fun _ => true) fun r1 => ksum (fun _ => true) fun r2 =>
    Phi Lf2 (emx r1 r2) 0 7 (fun _ => true) 0 0 := by
  have hz : ∀ r1 r2 a D, cnt a = 0 → Phi Lf2 (emx r1 r2) 6 1 a D 0 = 0 :=
    fun r1 r2 a D h => Phi_zero Lf2 Lf2_zero (emx r1 r2) 1 6 a D 0 h
  have hs := pdfs_spec leafF2 (fun r1 r2 a D => Phi Lf2 (emx r1 r2) 6 1 a D 0) (fun a q1 q2 D s => leafF2_spec a q1 q2 D s)
    hz 6 0 (le_refl _) (fun _ => true) (fun _ => true) (fun _ => true) 0 true
  unfold f2Top pinit
  rw [ones_kl, hs]
  show ksum _ _ = _
  apply ksum_congr; intro r1 _
  apply ksum_congr; intro r2 _
  have hf : (fun a D (_ : Nat) => Phi Lf2 (emx r1 r2) 6 1 a D 0) = (fun a D fs => Phi Lf2 (emx r1 r2) 6 1 a D fs) := by
    funext a D fs; exact Phi_fs (fun a D => (qaN (XB ^ 10) (cnt a) * pwN XB D, 0)) (emx r1 r2) 1 6 a D 0 fs
  rw [hf]
  have := Phi_comp Lf2 (emx r1 r2) 1 6 0 (fun _ => true) 0 0
  simpa using this

abbrev Ap (r1 r2 : Nat) (S : Finset (Fin 7)) : Nat := cnt (aS (fun _ => true) (emx r1 r2) S)
abbrev Dp (r1 r2 : Nat) (S : Finset (Fin 7)) : Nat := Dsum (fun _ => true) (emx r1 r2) S Finset.univ
abbrev okP (r1 r2 : Nat) (S : Finset (Fin 7)) : Prop := ∀ i ∈ S, 1 ≤ emx r1 r2 i.val

theorem zv_f2Top : zv f2Top = ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 7),
    if okP r1.val r2.val S then
      (-1 : Int) ^ S.card * ((qaN (XB ^ 10) (Ap r1.val r2.val S) * pwN XB (Dp r1.val r2.val S) : Nat) : Int)
    else 0 := by
  rw [f2Top_eq, zv_ksum_true]
  apply Finset.sum_congr rfl; intro r1 _
  rw [zv_ksum_true]
  apply Finset.sum_congr rfl; intro r2 _
  rw [Phi_unroll Lf2 (emx r1.val r2.val) 7 0 (le_refl _), Iv_07, Finset.powerset_univ, zv_finset_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [zv_ite]
  by_cases h : okP r1.val r2.val S
  · rw [if_pos h, if_pos h, zv_sgc, Lf2, zv_pair0, Nat.zero_add]
  · rw [if_neg h, if_neg h]

/-- Field `i` of the packed `f2` leaf value. -/
def f2coef (A D i : Nat) : Nat := qc (i / 10) A * D ^ (i % 10)

theorem f2_flat (A D : Nat) : qaN (XB ^ 10) A * pwN XB D = ∑ i ∈ Finset.range 50, f2coef A D i * XB ^ i := by
  rw [qaN_sum, pwN_sum, Finset.sum_mul, show (50 : Nat) = 5 * 10 from rfl, sum_range_mul]
  apply Finset.sum_congr rfl; intro w hw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  simp only [Finset.mem_range] at hw hk
  have e1 : (w * 10 + k) / 10 = w := by omega
  have e2 : (w * 10 + k) % 10 = k := by omega
  simp only [f2coef, e1, e2]
  rw [show w * 10 + k = 10 * w + k from by ring, pow_add]; ring

def CF2 (i : Nat) : Int := ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 7),
  if okP r1.val r2.val S then (-1 : Int) ^ S.card * (f2coef (Ap r1.val r2.val S) (Dp r1.val r2.val S) i : Int) else 0

theorem zv_f2Top_flat : zv f2Top = ∑ i ∈ Finset.range 50, CF2 i * (XB : Int) ^ i := by
  rw [zv_f2Top]
  simp only [CF2, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r1 _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r2 _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  split_ifs
  · rw [f2_flat, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_mul, Nat.cast_pow]; ring
  · symm; apply Finset.sum_eq_zero; intro i _; rw [zero_mul]

def M2 : Nat := BGS_NK ^ 4 * (63 * BGS_NK) ^ 9

attribute [local irreducible] M2

theorem f2coef_le (A D i : Nat) (hA : A ≤ BGS_NK) (hD : D ≤ 63 * BGS_NK) (hi : i < 50) : f2coef A D i ≤ M2 := by
  unfold f2coef; unfold M2
  have hw : i / 10 ≤ 4 := by omega
  have hk : i % 10 ≤ 9 := by omega
  have hq : qc (i / 10) A ≤ BGS_NK ^ 4 := by
    unfold qc; split_ifs
    · exact Nat.zero_le _
    · calc A ^ (i / 10) ≤ BGS_NK ^ (i / 10) := Nat.pow_le_pow_left hA _
        _ ≤ BGS_NK ^ 4 := Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hw
  exact Nat.mul_le_mul hq (le_trans (Nat.pow_le_pow_left hD _)
    (Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hk))

theorem CF2_abs_le (i : Nat) (hi : i < 50) : |CF2 i| ≤ (BGS_NK * BGS_NK * 128 * M2 : Nat) := by
  unfold CF2
  calc |∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 7), _|
      ≤ ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 7), (M2 : Int) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r1 _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r2 _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun S _ => ?_)
        split_ifs
        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact_mod_cast f2coef_le _ _ i (cnt_le _) (Dsum_le _ _) hi
        · rw [abs_zero]; exact Nat.cast_nonneg _
    _ = (BGS_NK * BGS_NK * 128 * M2 : Nat) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, card_keptRanks,
          Fintype.card_finset, Fintype.card_fin]
        simp only [nsmul_eq_mul]; push_cast; ring

theorem bound_F2 : BGS_NK * BGS_NK * 128 * M2 < XB / 2 := by unfold M2 BGS_NK XB; decide

theorem CF2_eq_bal (i : Nat) (hi : i < 50) : CF2 i = balAt XB 50 (zv f2Top) i := by
  rw [zv_f2Top_flat]
  unfold balAt
  apply bal_extract XB (by unfold XB; positivity) CF2 50 _ i hi
  intro j hj
  have h1 := CF2_abs_le j hj
  have h2 := bound_F2
  rw [XB_half]
  generalize BGS_NK * BGS_NK * 128 * M2 = N0 at h1 h2
  generalize XB / 2 = K at h2 ⊢
  have h2' : (N0 : Int) < K := by exact_mod_cast h2
  have h3 := neg_abs_le (CF2 j)
  have h4 := le_abs_self (CF2 j)
  constructor <;> omega

theorem emx_fin (r1 r2 : Fin BGS_N) : ∀ i : Fin 7, emx r1.val r2.val i.val = emaxv r1 r2 i := by
  intro i; simp only [emx, emaxv, digv, digNat_fin]

theorem Ac_zero_of_not_okP (r1 r2 : Fin BGS_N) (S : Finset (Fin 7)) (h : ¬ okP r1.val r2.val S) :
    Ac (emaxv r1 r2) S = 0 := by
  simp only [okP, not_forall, not_le, Nat.lt_one_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  unfold Ac; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hy; have := hy i hi; rw [← emx_fin r1 r2 i, h0] at this; omega

theorem CF2_eq_ieF2Sum (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : v ≤ m) (hm10 : m - v ≤ 9) :
    CF2 (10 * v + (m - v)) = ieF2Sum m v := by
  unfold CF2 ieF2Sum
  apply Finset.sum_congr rfl; intro r1 _
  apply Finset.sum_congr rfl; intro r2 _
  apply Finset.sum_congr rfl; intro S _
  have e1 : (10 * v + (m - v)) / 10 = v := by omega
  have e2 : (10 * v + (m - v)) % 10 = m - v := by omega
  have hA : Ap r1.val r2.val S = Ac (emaxv r1 r2) S := cnt_aS _ _ (emx_fin r1 r2) S
  have hD : Dp r1.val r2.val S = Dc (emaxv r1 r2) S := Dsum_univ _ _ (emx_fin r1 r2) S
  simp only [f2coef, e1, e2, qc, show v ≠ 0 from by omega, if_false]
  rw [hA, hD]
  split_ifs with h
  · push_cast; ring
  · simp only [Ac_zero_of_not_okP r1 r2 S h, Nat.cast_zero, zero_pow (show v ≠ 0 by omega), mul_zero, zero_mul]

theorem ieF2Sum_eq_bal (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : v ≤ m) (hm10 : m ≤ 10) :
    ieF2Sum m v = balAt XB 50 (zv f2Top) (10 * v + (m - v)) := by
  rw [← CF2_eq_ieF2Sum m v hv hv4 hm (by omega)]
  exact CF2_eq_bal _ (by omega)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
