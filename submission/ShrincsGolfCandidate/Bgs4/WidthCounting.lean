import ShrincsGolfCandidate.Bgs4.WidthBook


namespace ShrincsGolfCandidate.Bgs4.WidthBook
open scoped BigOperators
open Finset

/-- Above a threshold, counting exponents modulo B−1 recovers their number
because the whole family has fewer than B−1 terms. -/
theorem suffix_card {α : Type} [Fintype α] (w : α → Nat) (B k : Nat)
    (hB : 2 ≤ B) (hsize : Fintype.card α < B-1) :
    ((∑ x, B^(w x)) / B^k) % (B-1) = (univ.filter (fun x => k ≤ w x)).card := by
  classical
  let lo (x:α) := if w x < k then B^(w x) else 0
  let hi (x:α) := if k ≤ w x then B^(w x-k) else 0
  have hsum : (∑ x, B^(w x)) = (∑ x, lo x) + B^k * (∑ x, hi x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : k ≤ w x
    · simp [lo,hi,h,Nat.not_lt_of_ge h,←pow_add,Nat.add_sub_of_le h]
    · simp [lo,hi,h,Nat.lt_of_not_ge h]
  have hlo : (∑ x, lo x) < B^k := by
    cases k with
    | zero => simp [lo]
    | succ j =>
      calc
        _ ≤ ∑ _x : α, B^j := by
          apply Finset.sum_le_sum; intro x _
          dsimp [lo]; split_ifs with h
          · exact Nat.pow_le_pow_right (by omega) (by omega)
          · exact Nat.zero_le _
        _ = Fintype.card α * B^j := by simp
        _ < B * B^j := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = B^(j+1) := by rw [pow_succ, Nat.mul_comm]
  rw [hsum, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hbase : Nat.ModEq (B-1) B 1 := by
    change B % (B-1) = 1 % (B-1)
    calc B % (B-1) = (1+(B-1)) % (B-1) := congrArg (· % (B-1)) (by omega)
         _ = _ := Nat.add_mod_right ..
  have hmod : Nat.ModEq (B-1) (∑ x, hi x) (∑ x : α, if k ≤ w x then 1 else 0) := by
    change (∑ x, hi x) % (B-1) = (∑ x : α, if k ≤ w x then 1 else 0) % (B-1)
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod Finset.univ (B-1) (fun x : α => if k ≤ w x then 1 else 0)]
    apply congrArg (· % (B-1)); apply Finset.sum_congr rfl; intro x _
    by_cases h : k ≤ w x
    · simp only [hi, h, if_true]
      have h1 := hbase.pow (w x-k)
      rw [one_pow] at h1
      exact h1
    · simp [hi,h]
  rw [← Finset.card_filter] at hmod
  exact Eq.trans hmod (Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le ..) (by simpa using hsize)))

def digitWeight (L w d : Nat) := (L+1)*d + narrowCut w d

def weight (L w : Nat) (v : Fin L → Fin w) := ∑ i, digitWeight L w (v i).val

def powerSum (L w B : Nat) := (∑ d : Fin w, B^(digitWeight L w d.val))^L

theorem powerSum_eq (L w B : Nat) :
    powerSum L w B = ∑ v : Fin L → Fin w, B^(weight L w v) := by
  have h := Fintype.prod_sum (fun (_ : Fin L) (d : Fin w) => B^(digitWeight L w d.val))
  simpa [powerSum,weight,Finset.prod_pow_eq_pow_sum] using h

def B : Nat := 2^128

def upperCount (L w k : Nat) := powerSum L w B / B^k % (B-1)

def rangeCount (L w V K : Nat) :=
  upperCount L w ((L+1)*V+K) - upperCount L w ((L+1)*(V+1))

theorem upperCount_eq (L w k : Nat) (hsize : w^L < B-1) :
    upperCount L w k = (univ.filter fun x : Fin L → Fin w => k ≤ weight L w x).card := by
  unfold upperCount; rw [powerSum_eq]
  exact suffix_card _ _ _ (by decide) (by simpa using hsize)

theorem rangeCount_eq (L w V K : Nat) (hsize : w^L < B-1) (hK : K≤L) :
    rangeCount L w V K = (univ.filter fun x : Fin L → Fin w =>
      (∑ i, (x i).val) = V ∧ K ≤ ∑ i, narrowCut w (x i).val).card := by
  classical
  unfold rangeCount; rw [upperCount_eq _ _ _ hsize, upperCount_eq _ _ _ hsize]
  let a := (univ.filter fun x : Fin L → Fin w => (L+1)*V+K ≤ weight L w x)
  let b := (univ.filter fun x : Fin L → Fin w => (L+1)*(V+1) ≤ weight L w x)
  have hsub : b ⊆ a := by
    intro x hx; simp only [a,b,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [Nat.mul_add] at hx; omega
  change a.card - b.card = _
  rw [← Finset.card_sdiff_of_subset hsub]
  apply congrArg Finset.card; ext x
  simp only [Finset.mem_sdiff,a,b,Finset.mem_filter,Finset.mem_univ,true_and]
  have hc : ∑ i, narrowCut w (x i).val ≤ L := by
    calc _ ≤ ∑ _i : Fin L, 1 := by
            apply Finset.sum_le_sum; intro i _; unfold narrowCut; split <;> omega
         _ = L := by simp
  have hw : weight L w x = (L+1)*(∑ i, (x i).val) + ∑ i, narrowCut w (x i).val := by
    simp [weight,digitWeight,Finset.sum_add_distrib, Finset.mul_sum]
  rw [hw]
  constructor
  · rintro ⟨hl,hr⟩
    have he : (∑ i, (x i).val)=V := by
      by_contra h
      rcases lt_or_gt_of_ne h with ht|ht
      · have hle := Nat.mul_le_mul_left (L+1) (show (∑ i,(x i).val)+1≤V by omega)
        rw [Nat.mul_add] at hle; omega
      · have hle := Nat.mul_le_mul_left (L+1) (show V+1≤(∑ i,(x i).val) by omega)
        omega
    rw [he] at hl; exact ⟨he, by omega⟩
  · rintro ⟨he,hk⟩; rw [he,Nat.mul_add]; omega

end ShrincsGolfCandidate.Bgs4.WidthBook
