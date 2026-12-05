import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Bridge

/-!
# RHO-B1 · `J`, part 1: block extraction and the high half-sums

* `block_extract`: `(Σ_{i<F} c_i B^i) / B^a % B^b = Σ_{m<b} c_{a+m} B^m` (all `c_i < B`).
* `PhiH d r a D`: the semantic high half-sum of codeword `r` (coordinates `d+1 .. 6`, prescaled
  `pwsN`), `dfsH_spec`: the high single DFS of `leafJ` is `Σ_{r ∈ q} PhiH d r a D`.
* `PhiH_fields`: `PhiH = (Σ_f hP_f XH^f, Σ_f hN_f XH^f)` with explicit even / odd subset sums.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

attribute [local irreducible] XB XH

/-! ### Block extraction -/

theorem block_extract (B : Nat) (hB : 0 < B) (c : Nat → Nat) (a b r : Nat) (hc : ∀ i < a + b + r, c i < B) :
    (∑ i ∈ Finset.range (a + b + r), c i * B ^ i) / B ^ a % B ^ b = ∑ m ∈ Finset.range b, c (a + m) * B ^ m := by
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have hL : ∑ i ∈ Finset.range a, c i * B ^ i < B ^ a := digits_sum_lt B c a (fun i hi => hc i (by omega))
  have hM : ∑ m ∈ Finset.range b, c (a + m) * B ^ m < B ^ b :=
    digits_sum_lt B (fun m => c (a + m)) b (fun m hm => hc (a + m) (by omega))
  have e1 : ∑ x ∈ Finset.range b, c (a + x) * B ^ (a + x) = B ^ a * ∑ m ∈ Finset.range b, c (a + m) * B ^ m := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [pow_add]; ring
  have e2 : ∑ x ∈ Finset.range r, c (a + b + x) * B ^ (a + b + x) =
      B ^ a * (B ^ b * ∑ j ∈ Finset.range r, c (a + b + j) * B ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [pow_add, pow_add]; ring
  rw [e1, e2, add_assoc, ← mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hL, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]

/-! ### High half-sums -/

def LH (a : Nat → Bool) (D _fs : Nat) : Nat × Nat := (qaN (XH ^ 10) (cnt a) * pwsN XH D, 0)

theorem LH_zero (a : Nat → Bool) (D fs : Nat) (h : cnt a = 0) : LH a D fs = 0 := by
  simp only [LH, h, qaN_zero', Nat.zero_mul]; rfl

/-- Semantic high half-sum of codeword `r` (coordinates `d+1 .. 6`). -/
def PhiH (d r : Nat) (a : Nat → Bool) (D : Nat) : Nat × Nat := Phi LH (digs r) (d + 1) (6 - d) a D 0

theorem leafH_spec (a q : Nat → Bool) (D fs : Nat) (s : Bool) :
    leafH ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ = sg s (ksum q fun r => Phi LH (digs r) 6 1 a D fs) :=
  leaf1_spec (XH ^ 10) (fun D _ => pwsN XH D) a q D fs s

theorem dfsH_spec (d : Nat) (hd : d ≤ 5) (a q : Nat → Bool) (D : Nat) :
    dfs1 leafH (rows (d + 1) (5 - d)) (d + 1) ⟨bitsOf keptList a, bitsOf keptList q, D, 0, true⟩ =
      ksum q fun r => PhiH d r a D := by
  have hz : ∀ r a D fs, cnt a = 0 → Phi LH (digs r) 6 1 a D fs = 0 :=
    fun r a D fs h => Phi_zero LH LH_zero (digs r) 1 6 a D fs h
  rw [dfs1_spec leafH (fun r a D fs => Phi LH (digs r) 6 1 a D fs) leafH_spec hz (5 - d) (d + 1) (by omega) a q D 0 true]
  show ksum _ _ = _
  apply ksum_congr; intro r _
  have hc := Phi_comp LH (digs r) 1 (5 - d) (d + 1) a D 0
  rw [show d + 1 + (5 - d) = 6 from by omega, show 5 - d + 1 = 6 - d from by omega] at hc
  exact hc

/-! ### Fields of a half-sum -/

/-- Field `f` of the packed half-sum leaf value (`qaN · pwsN`). -/
def hcoef (A R f : Nat) : Nat := qc (f / 10) A * (Nat.factorial 9 / Nat.factorial (f % 10)) * R ^ (f % 10)

theorem pwsN_sum (B R : Nat) : pwsN B R = ∑ k ∈ Finset.range 10, (Nat.factorial 9 / Nat.factorial k) * R ^ k * B ^ k := by
  simp only [pwsN, Finset.sum_range_succ, Finset.sum_range_zero, nadd, nmul, Nat.factorial]; norm_num; ring

theorem h_flat (A R : Nat) : qaN (XH ^ 10) A * pwsN XH R = ∑ f ∈ Finset.range 50, hcoef A R f * XH ^ f := by
  have hq : qaN (XH ^ 10) A = ∑ w ∈ Finset.range 5, qc w A * XH ^ (10 * w) := by
    simp only [qaN, Finset.sum_range_succ, Finset.sum_range_zero, qc, nadd, nmul]; norm_num; ring
  rw [hq, pwsN_sum, Finset.sum_mul, show (50 : Nat) = 5 * 10 from rfl, sum_range_mul]
  apply Finset.sum_congr rfl; intro w hw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  simp only [Finset.mem_range] at hw hk
  have e1 : (w * 10 + k) / 10 = w := by omega
  have e2 : (w * 10 + k) % 10 = k := by omega
  simp only [hcoef, e1, e2]
  rw [show w * 10 + k = 10 * w + k from by ring, pow_add]; ring

/-- Coordinates of the high block. -/
abbrev Jh (d : Nat) : Finset (Fin 7) := Iv (d + 1) (6 - d)

abbrev okH (r : Nat) (S : Finset (Fin 7)) : Prop := ∀ i ∈ S, 1 ≤ digs r i.val

/-- Even / odd subset sums of field `f`. -/
def hP (d r : Nat) (a : Nat → Bool) (D f : Nat) : Nat :=
  ∑ S ∈ (Jh d).powerset, if okH r S ∧ Even S.card then
    hcoef (cnt (aS a (digs r) S)) (D + Dsum a (digs r) S (Jh d)) f else 0
def hN (d r : Nat) (a : Nat → Bool) (D f : Nat) : Nat :=
  ∑ S ∈ (Jh d).powerset, if okH r S ∧ ¬ Even S.card then
    hcoef (cnt (aS a (digs r) S)) (D + Dsum a (digs r) S (Jh d)) f else 0

theorem sgc_pair0 (m x : Nat) : sgc m (x, 0) = if Even m then (x, 0) else (0, x) := by
  induction m with
  | zero => simp [sgc]
  | succ m ih =>
    rw [sgc, ih]
    by_cases h : Even m
    · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr h)]; rfl
    · rw [if_neg h, if_pos (by rw [Nat.even_add_one]; exact h)]; rfl

theorem finset_sum_pair {ι : Type} (s : Finset ι) (f : ι → Nat × Nat) :
    ∑ i ∈ s, f i = (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]; rfl

theorem PhiH_fields (d : Nat) (hd : d ≤ 5) (r : Nat) (a : Nat → Bool) (D : Nat) :
    PhiH d r a D = (∑ f ∈ Finset.range 50, hP d r a D f * XH ^ f, ∑ f ∈ Finset.range 50, hN d r a D f * XH ^ f) := by
  unfold PhiH
  rw [Phi_unroll LH (digs r) (6 - d) (d + 1) (by omega), finset_sum_pair, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp only [hP, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    by_cases h : okH r S
    · rw [if_pos h]; simp only [LH, sgc_pair0]
      by_cases he : Even S.card
      · rw [if_pos he]; dsimp only; rw [h_flat]; apply Finset.sum_congr rfl; intro f _; rw [if_pos ⟨h, he⟩]
      · rw [if_neg he]; dsimp only; symm; apply Finset.sum_eq_zero; intro f _; rw [if_neg (fun hh => he hh.2), zero_mul]
    · rw [if_neg h, Prod.fst_zero]; symm; apply Finset.sum_eq_zero; intro f _
      rw [if_neg (fun hh => h hh.1), zero_mul]
  · simp only [hN, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    by_cases h : okH r S
    · rw [if_pos h]; simp only [LH, sgc_pair0]
      by_cases he : Even S.card
      · rw [if_pos he]; dsimp only; symm; apply Finset.sum_eq_zero; intro f _; rw [if_neg (fun hh => hh.2 he), zero_mul]
      · rw [if_neg he]; dsimp only; rw [h_flat]; apply Finset.sum_congr rfl; intro f _; rw [if_pos ⟨h, he⟩]
    · rw [if_neg h, Prod.snd_zero]; symm; apply Finset.sum_eq_zero; intro f _
      rw [if_neg (fun hh => h hh.1), zero_mul]

/-! ### Bounds on the fields -/

def MH : Nat := 128 * BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9

attribute [local irreducible] MH

theorem Dsum_le' (a : Nat → Bool) (t : Nat → Nat) (S J : Finset (Fin 7)) : Dsum a t S J ≤ 63 * BGS_NK := by
  unfold Dsum
  calc ∑ j ∈ J \ S, wt j.val * cnt (aS a t (S.filter fun i => i.val < j.val))
      ≤ ∑ j ∈ J \ S, wt j.val * BGS_NK := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (cnt_le _)
    _ ≤ ∑ j : Fin 7, wt j.val * BGS_NK := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 63 * BGS_NK := by rw [← Finset.sum_mul, wt_sum]

theorem hcoef_le (A R f : Nat) (hA : A ≤ BGS_NK) (hR : R ≤ 126 * BGS_NK) (hf : f < 50) :
    hcoef A R f ≤ BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 := by
  unfold hcoef
  have hw : f / 10 ≤ 4 := by omega
  have hk : f % 10 ≤ 9 := by omega
  have hq : qc (f / 10) A ≤ BGS_NK ^ 4 := by
    unfold qc; split_ifs
    · exact Nat.zero_le _
    · calc A ^ (f / 10) ≤ BGS_NK ^ (f / 10) := Nat.pow_le_pow_left hA _
        _ ≤ BGS_NK ^ 4 := Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hw
  have hfac : Nat.factorial 9 / Nat.factorial (f % 10) ≤ Nat.factorial 9 := Nat.div_le_self _ _
  have hp : R ^ (f % 10) ≤ (126 * BGS_NK) ^ 9 :=
    le_trans (Nat.pow_le_pow_left hR _) (Nat.pow_le_pow_right (by unfold BGS_NK; norm_num) hk)
  exact Nat.mul_le_mul (Nat.mul_le_mul hq hfac) hp

theorem hP_le (d : Nat) (r : Nat) (a : Nat → Bool) (D f : Nat) (hD : D ≤ 63 * BGS_NK) (hf : f < 50) :
    hP d r a D f ≤ BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 * 128 := by
  unfold hP
  calc _ ≤ ∑ S ∈ (Jh d).powerset, BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 := by
        apply Finset.sum_le_sum; intro S _; split_ifs
        · exact hcoef_le _ _ f (cnt_le _) (by have := Dsum_le' a (digs r) S (Jh d); omega) hf
        · exact Nat.zero_le _
    _ ≤ ∑ S : Finset (Fin 7), BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]; ring

theorem hN_le (d : Nat) (r : Nat) (a : Nat → Bool) (D f : Nat) (hD : D ≤ 63 * BGS_NK) (hf : f < 50) :
    hN d r a D f ≤ BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 * 128 := by
  unfold hN
  calc _ ≤ ∑ S ∈ (Jh d).powerset, BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 := by
        apply Finset.sum_le_sum; intro S _; split_ifs
        · exact hcoef_le _ _ f (cnt_le _) (by have := Dsum_le' a (digs r) S (Jh d); omega) hf
        · exact Nat.zero_le _
    _ ≤ ∑ S : Finset (Fin 7), BGS_NK ^ 4 * Nat.factorial 9 * (126 * BGS_NK) ^ 9 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]; ring

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
