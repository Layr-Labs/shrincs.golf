import ShrincsGolfCandidate.Sparse2928.Proof.SparsePartition

/-! Inductively apply the counted kernel to literal uniformly sampled fresh
routing nibbles. The current state's owner identities remain present in `history`.
Only `bound` compresses them to two cardinalities. -/
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average_nonneg binomPmf)
open scoped BigOperators
set_option linter.unusedSectionVars false
attribute [local instance] Classical.decEq

variable {ι : Type*} [Fintype ι]

structure LocalModel (ι : Type*) [Fintype ι] where
  weight : (M : Finset ι) → Nibble → (M → Nibble) → ℚ
  nonneg : ∀ M t x, 0 ≤ weight M t x
  upper : Nat → Nat → ℚ
  upper_nonneg : ∀ m v, 0 ≤ upper m v
  fiber : ∀ (M : Finset ι) t v, v ∈ Finset.range (Fintype.card M + 1) →
    localFiber t (weight M t) v ≤ binomPmf (1/16) (Fintype.card M) v * upper (Fintype.card M) v

noncomputable def nibbleMean (f : Nibble → ℚ) : ℚ := (16:ℚ)⁻¹ * ∑ t,f t

theorem digitMean_mono (α : Type*) [Fintype α] {f g : (α → Nibble) → ℚ} (le : ∀ x,f x≤g x) :
    digitMean α f≤digitMean α g := by
  unfold digitMean; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => le x)) (by positivity)

theorem kernel_nonneg (q z m : Nat) (F : Nat → Nat → ℚ) (U : Nat → Nat → ℚ)
    (hf : ∀ m v,0≤F m v) (hu : ∀ z m,0≤U z m) : 0≤kernel q z m F U := by
  unfold kernel;apply Finset.sum_nonneg;intro v _
  have hp : 0≤binomPmf (1/16) m v := by unfold binomPmf; positivity
  apply mul_nonneg (mul_nonneg hp (hf _ _))
  apply average_nonneg (by norm_num) (by norm_num);intro a
  apply average_nonneg (by norm_num) (by norm_num);intro b;exact hu _ _

/-- After integrating the present row words, retain literal owners through the
fresh route. Subsequent rows use independent digit assignments. -/
noncomputable def history (terminal : (ι→Owner)→Owner→ℚ) : List (LocalModel ι) → (ι → Owner) → Owner → ℚ
  | [],p,t => terminal p t
  | row :: rows, p, t =>
    nibbleMean fun e => digitMean ι fun r => row.weight (sameOwner p t) e (restrictTo (sameOwner p t) r) *
      history terminal rows (fun i => (p i).shift (r i)) (t.shift e)

noncomputable def bound (q : Nat) (endUpper : Nat→Nat→ℚ) : List (LocalModel ι) → Nat → Nat → ℚ
  | [],z,m => endUpper z m
  | row :: rows,z,m => kernel q z m row.upper (bound q endUpper rows)

theorem bound_nonneg (q : Nat) (endUpper : Nat→Nat→ℚ) (hn : ∀z m,0≤endUpper z m) (rows : List (LocalModel ι)) : ∀ z m,0≤bound q endUpper rows z m := by
  induction rows with
  | nil => exact hn
  | cons head tail ih => intro z m; exact kernel_nonneg _ _ _ _ _ head.upper_nonneg ih

/-- Uniform finite-history recurrence. No symmetry assumptions are required about
which named histories match; the conditional local fiber is the sole input. -/
theorem history_le_bound (terminal : (ι→Owner)→Owner→ℚ) (endUpper : Nat→Nat→ℚ)
    (hn : ∀ z m,0≤endUpper z m)
    (hb : ∀p t,terminal p t≤endUpper (sameRecent p t).card (sameOwner p t).card)
    (rows : List (LocalModel ι)) (p : ι → Owner) (t : Owner) :
    history terminal rows p t ≤ bound (Fintype.card ι) endUpper rows (sameRecent p t).card (sameOwner p t).card := by
  induction rows generalizing p t with
  | nil => exact hb p t
  | cons row rows ih =>
    let M := sameOwner p t; let Z := sameRecent p t
    let U := bound (Fintype.card ι) endUpper rows
    have hm : M ⊆ Z := sameOwner_subset p t
    have hstep (e : Nibble) :
        (digitMean ι fun r => row.weight M e (restrictTo M r) *
          history terminal rows (fun i => (p i).shift (r i)) (t.shift e)) ≤
            kernel (Fintype.card ι) Z.card M.card row.upper U := by
      calc
        _ ≤ digitMean ι (fun r => row.weight M e (restrictTo M r) * U (hitSet r e).card (Z ∩ hitSet r e).card) := by
          apply digitMean_mono;intro r;apply mul_le_mul_of_nonneg_left _ (row.nonneg _ _ _)
          simpa only [recent_shift,owner_shift,U,Z] using ih (fun i => (p i).shift (r i)) (t.shift e)
        _ = rawStep M ↥(Z \ M) ↥(Finset.univ \ Z) e (row.weight M e) U := globalStep_eq_rawStep M Z hm e _ _
        _ ≤ _ := by
          have h := rawStep_le_kernel M ↥(Z \ M) ↥(Finset.univ \ Z) e (row.weight M e) row.upper U
              (bound_nonneg _ endUpper hn rows) (row.fiber M e)
          simp only [Fintype.card_coe] at h
          have card := three_card M Z hm
          have hz : M.card+(Z \ M).card = Z.card := by rw [Finset.card_sdiff_of_subset hm];have := Finset.card_le_card hm;omega
          rwa [card,hz] at h
    have hp := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset Nibble)) => hstep e)
    have hn := mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (16:ℚ)⁻¹)
    simpa [history,nibbleMean,bound,M,Z,U] using hn

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.history_le_bound
