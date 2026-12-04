import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalFiber

/-! Conditional probability for a uniformly acquired target word and all prior
words in the active owner. Numeric IE verification can be done separately. -/
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf)
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
set_option linter.unusedSectionVars false

variable {I : Type*} [Fintype I] {s : GuardShape} [Small s]

def referencePoint (s : GuardShape) (t : Edge s) (e : Exponents s) : OpenRow s := ⟨0,Owner.initial 0 0,t,e⟩

noncomputable def wordMass (t : OpenRow s) (r : I → Edge s) : Nat :=
  Fintype.card {x : I → Exponents s // allRegistered t (r,x)}

theorem mass_on_matching (J : Finset I) (t : OpenRow s) :
    (↑(∑ r : {r : I → Edge s // matching r t.edge=J},wordMass t r.val) : Int) = numerator t (Fintype.card I) J.card := by
  classical
  let e : (Σ r : {r : I → Edge s // matching r t.edge=J}, {x : I → Exponents s // allRegistered t (r.val,x)}) ≃
      {p : {p : (I → Edge s) × (I → Exponents s) // matching p.1 t.edge=J} // allRegistered t p.val} := {
    toFun := fun p => ⟨⟨(p.1.val,p.2.val),p.1.property⟩,p.2.property⟩
    invFun := fun p => ⟨⟨p.val.val.1,p.val.property⟩,⟨p.val.val.2,p.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [show (∑ r : {r : I → Edge s // matching r t.edge=J},wordMass t r.val) = Fintype.card (Σ r : {r : I → Edge s // matching r t.edge=J}, {x : I → Exponents s // allRegistered t (r.val,x)}) from Fintype.card_sigma.symm,
    Fintype.card_congr e]
  exact fixed_hits_numerator J t

theorem mass_on_count (t : OpenRow s) (v : Nat) :
    (↑(∑ r ∈ Finset.univ.filter (fun r : I → Edge s => (matching r t.edge).card=v),wordMass t r) : Int) =
      (Fintype.card I).choose v * numerator t (Fintype.card I) v := by
  classical
  let S := Finset.univ.filter (fun r : I→Edge s => (matching r t.edge).card=v)
  let T := Finset.powersetCard v (Finset.univ : Finset I)
  have into (r) (hr : r∈S) : matching r t.edge∈T := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hr).2⟩
  change ((∑ r ∈ S,wordMass t r : Nat) : Int) = _
  rw [← Finset.sum_fiberwise_of_maps_to into,Nat.cast_sum]
  have each (J : Finset I) (hj : J∈T) :
      (↑(∑ r ∈ S.filter (fun r => matching r t.edge=J),wordMass t r) : Int) = numerator t (Fintype.card I) v := by
    have hv := (Finset.mem_powersetCard.mp hj).2
    have iffJ (r : I → Edge s) : r∈S.filter (fun r => matching r t.edge=J) ↔ matching r t.edge=J := by
      constructor
      · intro h;exact (Finset.mem_filter.mp h).2
      · intro h;apply Finset.mem_filter.mpr;refine ⟨?_,h⟩
        apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
        change (matching r t.edge).card=v;rw [h,hv]
    rw [Finset.sum_subtype _ iffJ,←hv]
    exact mass_on_matching J t
  rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul]
  simp [T,Finset.card_powersetCard]

noncomputable def rowNumerator (s : GuardShape) (t : Edge s) (m v : Nat) : Int :=
  ∑ e : Exponents s, numerator (localRow t e) m v

noncomputable def wordCard (s : GuardShape) : Nat := Fintype.card (Exponents s)

theorem word_mass_mean (s : GuardShape) (e : Edge s) (r : I→Edge s) :
    rowWeight e r = ((wordCard s:ℚ)^(Fintype.card I+1))⁻¹ *
      ∑w:Exponents s,(wordMass (localRow e w) r:ℚ) := by
  unfold rowWeight umean wordCard
  have each (w : Exponents s) :
      (∑ x : I→Exponents s,(if localPass e r w x then 1 else 0:ℚ)) =
        (wordMass (localRow e w) r:ℚ) := by
    rw [Finset.sum_boole,wordMass,Fintype.card_subtype]
    rfl
  simp_rw [each]
  simp only [Fintype.card_fun,Nat.cast_pow,←Finset.mul_sum,pow_succ,mul_inv_rev]
  ring

theorem weighted_fiber (s : GuardShape) [Small s] (t : Edge s) (v : Nat) :
    (∑r∈Finset.univ.filter (fun r : I→Edge s=>(matching r t).card=v),rowWeight t r)=
      ((wordCard s:ℚ)^(Fintype.card I+1))⁻¹ * ((Fintype.card I).choose v:ℚ)*rowNumerator s t (Fintype.card I) v := by
  let m:=Fintype.card I
  have byword (e : Exponents s) :
      (∑r∈Finset.univ.filter (fun r : I→Edge s=>(matching r t).card=v), (wordMass (localRow t e) r:ℚ))=
        (m.choose v:ℚ)*(numerator (localRow t e) m v:ℚ) := by
    exact_mod_cast mass_on_count (I:=I) (localRow t e) v
  simp_rw [word_mass_mean]
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp_rw [byword]
  rw [←Finset.mul_sum,rowNumerator,Int.cast_sum]
  ring

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.weighted_fiber
