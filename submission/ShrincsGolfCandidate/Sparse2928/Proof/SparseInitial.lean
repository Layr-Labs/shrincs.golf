import ShrincsGolfCandidate.Sparse2928.Proof.SparseHistory
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average)
open scoped BigOperators
attribute [local instance] Classical.decEq
set_option linter.unusedSectionVars false

noncomputable def umean (A : Type*) [Fintype A] (f : A→ℚ) : ℚ :=
  (Fintype.card A:ℚ)⁻¹ * ∑a,f a

theorem umean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (f : B→ℚ) :
    umean A (fun x=>f (e x))=umean B f := by
  unfold umean;rw [Fintype.card_congr e,Fintype.sum_equiv e (fun x=>f (e x)) f (fun _=>rfl)]

theorem umean_fst (A B : Type*) [Fintype A] [Fintype B] [Nonempty B] (f : A→ℚ) :
    umean (A×B) (fun x=>f x.1)=umean A f := by
  have h : (Fintype.card B:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [umean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum,mul_inv_rev]
  field_simp

theorem umean_inst {A : Type*} (i j : Fintype A) {f g : A→ℚ} (h : ∀a,f a=g a) : @umean A i f=@umean A j g := by
  obtain rfl:=Subsingleton.elim i j;rw [funext h]

theorem umean_mono {A : Type*} [Fintype A] {f g : A→ℚ} (h : ∀x,f x≤g x) : umean A f ≤ umean A g := by
  unfold umean;apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _=>h x));positivity

theorem umean_const {A : Type*} [Fintype A] [Nonempty A] (x : ℚ) : umean A (fun _=>x)=x := by
  have h : (Fintype.card A:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [umean,Finset.sum_const,nsmul_eq_mul,h]

variable {ι : Type*} [Fintype ι]

theorem restrict_four (Z : Finset ι) (f : (Z→Fin 4)→ℚ) :
    umean (ι→Fin 4) (fun x=>f (restrictTo Z x))=umean (Z→Fin 4) f := by
  let e:=Equiv.piEquivPiSubtypeProd (fun i=>i∈Z) (fun _=>Fin 4)
  exact (umean_equiv e (fun x=>f x.1)).trans (umean_fst _ _ _)

theorem uniform_digit {d : Nat} (t : Fin (d+1)) (f : Nat→ℚ) :
    umean (ι→Fin (d+1)) (fun x=>f ((Finset.univ.filter fun i=>x i=t).card)) =
    average (1/((d+1:Nat):ℚ)) (Fintype.card ι) f := by
  simpa only [umean,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using sum_leaves_card_eq_average d t f

theorem nibble_uniform (f : (ι→Nibble)→ℚ) : umean (ι→Nibble) f=digitMean ι f := by simp [umean,digitMean]

theorem initial_owner_card (r : ι→Nibble) (e : Nibble) (x : ι→Fin 4) (t : Fin 4) :
    (sameOwner (fun i=>Owner.initial (x i) (r i)) (Owner.initial t e)).card =
      (Finset.univ.filter fun i : hitSet r e=> (restrictTo (hitSet r e) x i)=t).card := by
  classical
  let Z:=hitSet r e
  let E : Z ↪ ι:=⟨Subtype.val,Subtype.val_injective⟩
  let U:=Finset.univ.filter fun i : Z => restrictTo Z x i=t
  have he : U.map E=sameOwner (fun i=>Owner.initial (x i) (r i)) (Owner.initial t e) := by
    ext i
    simp only [U,Finset.mem_map,Finset.mem_univ,Finset.mem_filter,true_and,sameOwner]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hr : r a.val=e:=(Finset.mem_filter.mp a.property).2
      simp only [restrictTo] at ha;simp [E,Owner.initial,hr,ha]
    · intro h
      have hr:=congrArg Owner.recent h
      let a:Z:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hr⟩⟩
      refine ⟨a,?_,rfl⟩
      exact Fin.ext (congrArg (fun o : Owner=>o.older.val) h)
  rw [←he,Finset.card_map]

/-- Starting 6-bit owner on each independent history: all histories match the
recent 4 bits with law Bin(q,1/16); within the resulting actual subset the
older 2-bit symbols match with law Bin(z,1/4). -/
theorem mean_initial (t : Fin 4) (e : Nibble) (f : Nat→Nat→ℚ) :
    umean (ι→Nibble) (fun r=>umean (ι→Fin 4) (fun x=>f (sameRecent (fun i=>Owner.initial (x i) (r i)) (Owner.initial t e)).card
       (sameOwner (fun i=>Owner.initial (x i) (r i)) (Owner.initial t e)).card)) =
    average (1/16) (Fintype.card ι) (fun z=>average (1/4) z (f z)) := by
  have row (r : ι→Nibble) :
      umean (ι→Fin 4) (fun x=>f (hitSet r e).card (sameOwner (fun i=>Owner.initial (x i) (r i)) (Owner.initial t e)).card) =
      average (1/4) (hitSet r e).card (f (hitSet r e).card) := by
    simp_rw [initial_owner_card]
    let Z:=hitSet r e
    have h:=restrict_four Z (fun y=>f Z.card ((Finset.univ.filter fun i:Z=>y i=t).card))
    have u:=uniform_digit (ι:=Z) (d:=3) t (f Z.card)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Fintype.card_coe] at u
    exact h.trans ((umean_inst _ _ (fun _=>rfl)).trans u)
  change umean (ι→Nibble) (fun r=>umean (ι→Fin 4) (fun x=>f (hitSet r e).card _))=_
  simp_rw [row];simpa [hitSet] using uniform_digit (ι:=ι) (d:=15) e (fun z=>average (1/4) z (f z))

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.mean_initial
