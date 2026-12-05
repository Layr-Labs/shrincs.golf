import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Leaves

/-!
# RHO-B1 · unrolling the semantic recursion into inclusion–exclusion subset sums

`Phi L t k n a D fs = Σ_{S ⊆ [k, k+n)} [t ≥ 1 on S] · (−1)^|S| · L (a ∧ y<t on S) (D + Dsum) (fs + Fsum)`,
signs carried by `sgc |S|` on `(pos, neg)` pairs.  Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-- Coordinates `[k, k+n)` as a set of `Fin 7`. -/
def Iv (k n : Nat) : Finset (Fin 7) := Finset.univ.filter fun i => k ≤ i.val ∧ i.val < k + n

/-- `y_i < t_i` for all `i ∈ S`. -/
def blw (t : Nat → Nat) (S : Finset (Fin 7)) (y : Nat) : Bool := decide (∀ i ∈ S, digNat y i.val < t i.val)

/-- `a ∧ (y < t on S)`. -/
def aS (a : Nat → Bool) (t : Nat → Nat) (S : Finset (Fin 7)) : Nat → Bool := fun y => a y && blw t S y

/-- `D`-accumulation of the subset path `S` over the coordinate block `J`. -/
def Dsum (a : Nat → Bool) (t : Nat → Nat) (S J : Finset (Fin 7)) : Nat :=
  ∑ j ∈ J \ S, wt j.val * cnt (aS a t (S.filter fun i => i.val < j.val))

/-- `fs`-accumulation of the subset path. -/
def Fsum (a : Nat → Bool) (t : Nat → Nat) (S J : Finset (Fin 7)) : Nat :=
  ∑ j ∈ J \ S, cnt (aS a t (S.filter fun i => i.val < j.val)) * wf j.val

/-- Sign of a subset of size `m` on a `(pos, neg)` pair. -/
def sgc : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | m + 1, p => swp (sgc m p)

theorem sgc_add (m : Nat) (p q : Nat × Nat) : sgc m (p + q) = sgc m p + sgc m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sgc, ih, swp_add]

theorem sgc_zero (m : Nat) : sgc m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sgc, ih]; rfl

theorem aS_empty (a : Nat → Bool) (t : Nat → Nat) : aS a t ∅ = a := by
  funext y; simp [aS, blw]

theorem aS_insert (a : Nat → Bool) (t : Nat → Nat) (S : Finset (Fin 7)) (x : Fin 7) :
    aS a t (insert x S) = aS (andLt a x.val (t x.val)) t S := by
  funext y
  simp only [aS, blw, andLt, Finset.forall_mem_insert, Bool.decide_and, Bool.and_assoc]

theorem Iv_succ (k n : Nat) (hk : k < 7) :
    Iv k (n + 1) = insert (⟨k, hk⟩ : Fin 7) (Iv (k + 1) n) := by
  ext i; simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff] <;> omega

theorem not_mem_Iv (k n : Nat) (hk : k < 7) : (⟨k, hk⟩ : Fin 7) ∉ Iv (k + 1) n := by
  simp [Iv]

theorem Iv_zero (k : Nat) : Iv k 0 = ∅ := by
  ext i; simp [Iv]

theorem swp_finset_sum {ι : Type} (s : Finset ι) (f : ι → Nat × Nat) :
    swp (∑ i ∈ s, f i) = ∑ i ∈ s, swp (f i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, swp_add, ih]

theorem Phi_unroll (L : (Nat → Bool) → Nat → Nat → Nat × Nat) (t : Nat → Nat) :
    ∀ n k, k + n ≤ 7 → ∀ a D fs,
      Phi L t k n a D fs = ∑ S ∈ (Iv k n).powerset,
        if (∀ i ∈ S, 1 ≤ t i.val) then
          sgc S.card (L (aS a t S) (D + Dsum a t S (Iv k n)) (fs + Fsum a t S (Iv k n)))
        else 0
  | 0, k, _, a, D, fs => by
    rw [Iv_zero, Finset.powerset_empty, Finset.sum_singleton]
    simp [Phi, aS_empty, Dsum, Fsum, sgc]
  | n + 1, k, hkn, a, D, fs => by
    have hk : k < 7 := by omega
    rw [Phi.eq_2, Iv_succ k n hk, Finset.sum_powerset_insert (not_mem_Iv k n hk),
      Phi_unroll L t n (k + 1) (by omega), Phi_unroll L t n (k + 1) (by omega)]
    congr 1
    · -- `k ∉ S`
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hkS : (⟨k, hk⟩ : Fin 7) ∉ S := fun h => not_mem_Iv k n hk (hS h)
      have hlow : S.filter (fun i : Fin 7 => i.val < k) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hi; have := hS hi; simp only [Iv, Finset.mem_filter] at this; omega
      have hD : Dsum a t S (insert ⟨k, hk⟩ (Iv (k + 1) n)) = wt k * cnt a + Dsum a t S (Iv (k + 1) n) := by
        unfold Dsum
        rw [Finset.insert_sdiff_of_notMem _ hkS, Finset.sum_insert (fun h => not_mem_Iv k n hk (Finset.mem_sdiff.mp h).1)]
        simp only [hlow, aS_empty]
      have hF : Fsum a t S (insert ⟨k, hk⟩ (Iv (k + 1) n)) = cnt a * wf k + Fsum a t S (Iv (k + 1) n) := by
        unfold Fsum
        rw [Finset.insert_sdiff_of_notMem _ hkS, Finset.sum_insert (fun h => not_mem_Iv k n hk (Finset.mem_sdiff.mp h).1)]
        simp only [hlow, aS_empty]
      rw [hD, hF]; simp only [add_assoc]
    · -- `k ∈ S`
      split_ifs with htk
      · rw [swp_finset_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.mem_powerset] at hS
        have hkS : (⟨k, hk⟩ : Fin 7) ∉ S := fun h => not_mem_Iv k n hk (hS h)
        have hcond : (∀ i ∈ insert (⟨k, hk⟩ : Fin 7) S, 1 ≤ t i.val) ↔ (∀ i ∈ S, 1 ≤ t i.val) := by
          simp only [Finset.forall_mem_insert]; exact ⟨fun h => h.2, fun h => ⟨htk, h⟩⟩
        have hD : Dsum a t (insert ⟨k, hk⟩ S) (insert ⟨k, hk⟩ (Iv (k + 1) n)) =
            Dsum (andLt a k (t k)) t S (Iv (k + 1) n) := by
          unfold Dsum
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem
            (fun h => not_mem_Iv k n hk h) S]
          apply Finset.sum_congr rfl; intro j hj
          have hjk : k < j.val := by
            have := (Finset.mem_sdiff.mp hj).1; simp only [Iv, Finset.mem_filter] at this; omega
          rw [Finset.filter_insert, if_pos hjk, aS_insert]
        have hF : Fsum a t (insert ⟨k, hk⟩ S) (insert ⟨k, hk⟩ (Iv (k + 1) n)) =
            Fsum (andLt a k (t k)) t S (Iv (k + 1) n) := by
          unfold Fsum
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem
            (fun h => not_mem_Iv k n hk h) S]
          apply Finset.sum_congr rfl; intro j hj
          have hjk : k < j.val := by
            have := (Finset.mem_sdiff.mp hj).1; simp only [Iv, Finset.mem_filter] at this; omega
          rw [Finset.filter_insert, if_pos hjk, aS_insert]
        rw [Finset.card_insert_of_notMem hkS, aS_insert, hD, hF]
        by_cases hc : ∀ i ∈ S, 1 ≤ t i.val
        · rw [if_pos hc, if_pos (hcond.mpr hc)]; rfl
        · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]; rfl
      · rw [swp_zero]; symm
        apply Finset.sum_eq_zero; intro S _
        rw [if_neg]; simp only [Finset.forall_mem_insert, not_and]; intro h; exact absurd h htk

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
