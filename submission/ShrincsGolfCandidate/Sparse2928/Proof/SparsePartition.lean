import ShrincsGolfCandidate.Sparse2928.Proof.SparseKernel

/-! Split the one actual vector of all histories' new symbols into the three
independent vectors in the numerical recurrence. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
set_option linter.unusedSectionVars false
attribute [local instance] Classical.decEq

variable {ι : Type*} [Fintype ι]

def restrictTo {α : Type*} (S : Finset ι) (f : ι → α) : S → α := fun i => f i.val

noncomputable def threeWay (M Z : Finset ι) (hM : M ⊆ Z) (alpha : Type*) : (ι → alpha) ≃
    (M → alpha) × (↥(Z \ M) → alpha) × (↥(Finset.univ \ Z) → alpha) := by
  classical
  exact {
    toFun := fun f => (restrictTo M f,restrictTo (Z \ M) f,restrictTo (Finset.univ \ Z) f)
    invFun := fun ⟨aa,bb,cc⟩ i => if hm : i ∈ M then aa ⟨i,hm⟩ else if hz : i ∈ Z then
      bb ⟨i,Finset.mem_sdiff.mpr ⟨hz,hm⟩⟩ else cc ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hz⟩⟩
    left_inv := by intro f; funext i; dsimp [restrictTo]; split_ifs <;> rfl
    right_inv := by
      rintro ⟨aa,bb,cc⟩; apply Prod.ext
      · funext i; simp [restrictTo,i.property]
      · apply Prod.ext
        · funext i; obtain ⟨hz,hm⟩ := Finset.mem_sdiff.mp i.property; simp [restrictTo,hm,hz]
        · funext i; have hz := (Finset.mem_sdiff.mp i.property).2
          have hm : i.val ∉ M := fun h => hz (hM h)
          simp [restrictTo,hz,hm]
  }

theorem hits_restrict (M : Finset ι) (t : Nibble) (f : ι → Nibble) :
    hits t (restrictTo M f) = (M ∩ hitSet f t).card := by
  classical
  let emb : M ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (hitSet (restrictTo M f) t).map emb = M ∩ hitSet f t := by
    ext i; simp only [Finset.mem_map, Finset.mem_inter,hitSet,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨a.property,ha⟩
    · rintro ⟨hm,hf⟩; exact ⟨⟨i,hm⟩,hf,rfl⟩
  rw [←eq,Finset.card_map];rfl

theorem three_card (M Z : Finset ι) (h : M ⊆ Z) :
    M.card + (Z \ M).card + ((Finset.univ : Finset ι) \ Z).card = Fintype.card ι := by
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_le_univ Z
  rw [Finset.card_sdiff_of_subset h,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  omega

private theorem sum_inst {A : Type*} (i j : Fintype A) (f g : A → ℚ) (e : ∀ a, f a=g a) :
    (∑ a ∈ @Finset.univ A i,f a) = (∑ a ∈ @Finset.univ A j,g a) := by
  obtain rfl := Subsingleton.elim i j
  exact Finset.sum_congr rfl (fun a _ => e a)

theorem digitMean_split (M Z : Finset ι) (h : M ⊆ Z)
    (f : (M → Nibble) → (↥(Z \ M) → Nibble) → (↥(Finset.univ \ Z) → Nibble) → ℚ) :
    digitMean ι (fun x => f (restrictTo M x) (restrictTo (Z \ M) x) (restrictTo (Finset.univ \ Z) x)) =
    digitMean M (fun a => digitMean ↥(Z \ M) (fun b => digitMean ↥(Finset.univ \ Z) (fun c => f a b c))) := by
  classical
  let e := threeWay M Z h Nibble
  have hr : (∑ x : ι → Nibble, f (restrictTo M x) (restrictTo (Z \ M) x) (restrictTo (Finset.univ \ Z) x)) =
      ∑ a, ∑ b, ∑ c, f a b c := by
    have eq := Fintype.sum_equiv e (fun x => f (restrictTo M x) (restrictTo (Z \ M) x) (restrictTo (Finset.univ \ Z) x)) (fun x => f x.1 x.2.1 x.2.2) (fun _ => rfl)
    simpa only [Fintype.sum_prod_type] using eq
  simp only [digitMean,hr]
  have card:=three_card M Z h
  simp only [Fintype.card_coe,← Finset.mul_sum,← mul_assoc,← mul_inv,← pow_add,← Nat.add_assoc,card]
  apply congrArg (fun s : ℚ => (16 ^ Fintype.card ι : ℚ)⁻¹ * s)
  apply sum_inst; intro a
  apply sum_inst; intro b
  apply sum_inst; intro c; rfl

/-- The independent coordinate vectors of `rawStep` are exactly a reindexing of
one vector of fresh nibbles, one per previous signature at the chosen position. -/
theorem globalStep_eq_rawStep (M Z : Finset ι) (h : M ⊆ Z) (t : Nibble)
    (localWeight : (M → Nibble) → ℚ) (next : Nat → Nat → ℚ) :
    digitMean ι (fun x => localWeight (restrictTo M x) * next (hitSet x t).card (Z ∩ hitSet x t).card) =
      rawStep M ↥(Z \ M) ↥(Finset.univ \ Z) t localWeight next := by
  let fun3 := fun a : M → Nibble => fun b : ↥(Z \ M) → Nibble => fun c : ↥(Finset.univ \ Z) → Nibble =>
    localWeight a * next (hits t a+hits t b+hits t c) (hits t a+hits t b)
  calc
    _ = digitMean ι (fun x => fun3 (restrictTo M x) (restrictTo (Z \ M) x) (restrictTo (Finset.univ \ Z) x)) := by
      apply digitMean_congr; intro x
      have hcard := hit_partition M Z (hitSet x t) h
      simp only [fun3,hits_restrict];rw [hcard.1,hcard.2]
    _ = _ := by
      rw [digitMean_split M Z h fun3]
      unfold rawStep; apply digitMean_congr; intro x
      simp only [fun3, digitMean_mul]

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.globalStep_eq_rawStep
