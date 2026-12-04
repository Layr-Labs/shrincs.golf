import ShrincsGolfCandidate.Sparse2928.Proof.SparseRouteSampling

/-! One-row domination from a counted conditional local bound. Each of the three
history classes is sampled by a literal uniformly random function to `Fin 16`. -/
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy
  (average average_eq_sum_binom average_nonneg binomPmf)
open scoped BigOperators
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.decEq

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

noncomputable def digitMean (α : Type*) [Fintype α] (f : (α → Nibble) → ℚ) : ℚ :=
  (16 ^ Fintype.card α : ℚ)⁻¹ * ∑ x, f x

def hits (target : Nibble) (p : α → Nibble) : Nat := (hitSet p target).card

theorem digitMean_hits (α : Type*) [Fintype α] (t : Nibble) (f : Nat → ℚ) :
    digitMean α (fun x => f (hits t x)) = average (1/16) (Fintype.card α) f := by
  simpa [digitMean, hits,hitSet] using sum_leaves_card_eq_average 15 (ι:=α) t f

theorem digitMean_mul (α : Type*) [Fintype α] (c : ℚ) (f : (α → Nibble) → ℚ) :
    digitMean α (fun x => c * f x) = c * digitMean α f := by
  simp only [digitMean,← Finset.mul_sum]; ring

theorem digitMean_congr (α : Type*) [Fintype α] {f g : (α → Nibble) → ℚ}
    (e : ∀ x,f x=g x) : digitMean α f = digitMean α g := congrArg _ (funext e)

noncomputable def localFiber (t : Nibble) (localWeight : (α → Nibble) → ℚ) (v : Nat) : ℚ :=
  (16 ^ Fintype.card α : ℚ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : α → Nibble => hits t x = v),localWeight x

/-- Exact disintegration by the active histories' new branch matches, for a local
weight that may depend on their full vector. The later continuation only sees v. -/
theorem digitMean_weighted (t : Nibble) (localWeight : (α → Nibble) → ℚ) (g : Nat → ℚ) :
    digitMean α (fun x => localWeight x * g (hits t x)) =
      ∑ v ∈ Finset.range (Fintype.card α + 1), localFiber t localWeight v * g v := by
  classical
  unfold digitMean localFiber
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun p : α → Nibble => hits t p)
    (t:=Finset.range (Fintype.card α+1)) (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro x hx
  rw [(Finset.mem_filter.mp hx).2]

/-- The mathematical kernel implemented by the integer checker before ceiling.
The variables are total histories q, recent matches z and full owner matches m. -/
noncomputable def kernel (q z m : Nat) (cover : Nat → Nat → ℚ) (next : Nat → Nat → ℚ) : ℚ :=
  ∑ v ∈ Finset.range (m+1), binomPmf (1/16) m v * cover m v *
    average (1/16) (z-m) (fun a => average (1/16) (q-z) (fun b => next (v+a+b) (v+a)))

noncomputable def rawStep (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ]
    (t : Nibble) (localWeight : (α → Nibble) → ℚ) (next : Nat → Nat → ℚ) : ℚ :=
  digitMean α fun x => localWeight x * digitMean β fun y => digitMean γ fun w =>
    let v := hits t x; let a := hits t y; let b := hits t w
    next (v+a+b) (v+a)

/-- Domination needs a conditional local *sum*, not a pointwise bound on a fixed
leaf/word configuration. The other two classes' leaf symbols stay independent. -/
theorem rawStep_le_kernel (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ]
    (t : Nibble) (localWeight : (α → Nibble) → ℚ)
    (cover : Nat → Nat → ℚ) (next : Nat → Nat → ℚ) (hn : ∀ z m, 0≤next z m)
    (hloc : ∀ v ∈ Finset.range (Fintype.card α+1), localFiber t localWeight v ≤
      binomPmf (1/16) (Fintype.card α) v * cover (Fintype.card α) v) :
    rawStep α β γ t localWeight next ≤ kernel (Fintype.card α + Fintype.card β + Fintype.card γ)
       (Fintype.card α + Fintype.card β) (Fintype.card α) cover next := by
  classical
  unfold rawStep kernel
  simp only [Nat.add_sub_cancel_left]
  have red (x : α → Nibble) : (digitMean β fun y => digitMean γ fun w =>
      next (hits t x + hits t y + hits t w) (hits t x + hits t y)) =
      average (1/16) (Fintype.card β) (fun a => average (1/16) (Fintype.card γ)
        (fun b => next (hits t x+a+b) (hits t x+a))) := by
    calc
      _ = digitMean β (fun y => average (1/16) (Fintype.card γ)
            (fun b => next (hits t x+hits t y+b) (hits t x+hits t y))) := by
          apply digitMean_congr; intro y; exact digitMean_hits γ t (fun b => next (hits t x+hits t y+b) (hits t x+hits t y))
      _ = _ := digitMean_hits β t (fun a => average (1/16) (Fintype.card γ) (fun b => next (hits t x+a+b) (hits t x+a)))
  simp_rw [red]
  rw [digitMean_weighted t localWeight (fun v => average (1/16) (Fintype.card β)
       (fun a => average (1/16) (Fintype.card γ) (fun b => next (v+a+b) (v+a))))]
  apply Finset.sum_le_sum; intro v hv
  apply mul_le_mul_of_nonneg_right (hloc v hv)
  apply average_nonneg (by norm_num) (by norm_num); intro a
  apply average_nonneg (by norm_num) (by norm_num); intro b; exact hn _ _

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.rawStep_le_kernel
