import ShrincsGolfCandidate.Sparse2928.Proof.SparseOwner

/-! From literal uniform digit assignments to a binomial convolution at an owner. -/
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average average_eq_sum_binom binomPmf)
open scoped BigOperators
set_option maxHeartbeats 400000

theorem card_otherLeaves {d : Nat} (target : Fin (d+1)) : (Finset.univ.erase target).card=d := by simp

theorem binomPmf_inv_eq (d n k : Nat) (hk : k ≤ n) :
    binomPmf (1 / ((d+1 : Nat) : ℚ)) n k = ((Nat.choose n k * d ^ (n-k) : Nat) : ℚ) / (((d+1)^n : Nat) : ℚ) := by
  unfold binomPmf
  have h1 : 1 - 1 / ((d+1 : Nat) : ℚ) = (d : ℚ) / ((d+1 : Nat) : ℚ) := by
    push_cast; field_simp; ring
  rw [h1,one_div,inv_pow,div_pow]
  have hpow : ((d:ℚ)+1)^k * ((d:ℚ)+1)^(n-k) = ((d:ℚ)+1)^n := by
    rw [← pow_add, show k + (n-k)=n by omega]
  push_cast
  field_simp
  rw [← hpow]; ring

theorem sum_leaves_by_hitSet (d : Nat) {ι : Type*} [Fintype ι] [DecidableEq ι] (target : Fin (d+1))
    (g : Finset ι → ℚ) :
    (((d+1 : Nat) : ℚ) ^ (Fintype.card ι))⁻¹ *
      (∑ f : ι → Fin (d+1), g (Finset.univ.filter fun a => f a = target)) =
    (((d+1 : Nat) : ℚ) ^ (Fintype.card ι))⁻¹ *
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k),
          (d : ℚ) ^ (Fintype.card ι - k) * g S := by
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : ι → Fin (d+1) => Finset.univ.filter fun a => f a = target)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι => S.card)
      (t := Finset.range (Fintype.card ι + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro S hS
  have hSk : S.card = k := (Finset.mem_filter.mp hS).2
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : ι → Fin (d+1) => Finset.univ.filter (fun a => f a = target) = S),
      g (Finset.univ.filter fun a => f a = target) = g S := by
    intro f hf; rw [(Finset.mem_filter.mp hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count `{f : ι → Fin (d+1) | {a | f a = target} = S}` = `d ^ (|ι| - |S|)`
  have hcard : (Finset.univ.filter fun f : ι → Fin (d+1) => Finset.univ.filter (fun a => f a = target) = S).card =
      d ^ (Fintype.card ι - k) := by
    rw [← Fintype.card_subtype]
    let e : {f : ι → Fin (d+1) // Finset.univ.filter (fun a => f a = target) = S} ≃
        ({a : ι // a ∉ S} → {ℓ // ℓ ∈ (Finset.univ.erase target)}) := {
      toFun := fun f a => ⟨f.1 a.1, Finset.mem_erase.mpr ⟨fun heq => a.2 (by
        have hmem : a.1 ∈ Finset.univ.filter (fun x => f.1 x = target) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rwa [f.2] at hmem), Finset.mem_univ _⟩⟩
      invFun := fun h => ⟨fun a => if ha : a ∈ S then target else (h ⟨a, ha⟩).1, by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a ∈ S
        · simp [ha]
        · simp only [ha, ↓reduceDIte]
          exact ⟨fun heq => absurd heq (Finset.mem_erase.mp (h ⟨a, ha⟩).2).1, False.elim⟩⟩
      left_inv := fun f => by
        apply Subtype.ext; funext a; dsimp only
        by_cases ha : a ∈ S
        · simp only [ha, ↓reduceDIte]
          rw [← f.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
        · simp [ha]
      right_inv := fun h => by
        funext a; apply Subtype.ext; simp [a.2]
    }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, card_otherLeaves]
    congr 1
    have hcomp : Fintype.card {a : ι // a ∉ S} = (Finset.univ \ S).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun a => by simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSk]
  exact_mod_cast hcard

/-- Exact Binomial average over `ι → Fin (d+1)` for a function depending only on `#{a | f a = target}`. -/
theorem sum_leaves_card_eq_average (d : Nat) {ι : Type*} [Fintype ι] [DecidableEq ι] (target : Fin (d+1))
    (h : Nat → ℚ) :
    (((d+1 : Nat) : ℚ) ^ (Fintype.card ι))⁻¹ *
      (∑ f : ι → Fin (d+1), h (Finset.univ.filter fun a => f a = target).card) =
    average (1 / ((d+1 : Nat) : ℚ)) (Fintype.card ι) h := by
  rw [sum_leaves_by_hitSet d target (fun S : Finset ι => h S.card), Finset.mul_sum, average_eq_sum_binom]
  apply Finset.sum_congr rfl; intro k hk
  have hkd : k ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∀ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k),
      (d : ℚ) ^ (Fintype.card ι - k) * h S.card = (d : ℚ) ^ (Fintype.card ι - k) * h k := by
    intro S hS; rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hpowCard : ((Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k)).card =
      Nat.choose (Fintype.card ι) k := by
    rw [show (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset ι) from by
      ext S; simp [Finset.mem_powersetCard]]
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hpowCard, binomPmf_inv_eq d (Fintype.card ι) k hkd]
  push_cast; ring

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.sum_leaves_card_eq_average
