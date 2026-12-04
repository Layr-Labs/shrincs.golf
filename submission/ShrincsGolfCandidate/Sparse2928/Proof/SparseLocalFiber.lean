import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalCounts

/-! Reindex concrete active-history inputs by the exact set of prior branches
hitting the target leaf. All other branches remain explicitly in `Other`. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
set_option linter.unusedSectionVars false

variable {I : Type*} [Fintype I]
abbrev Outside (J : Finset I) := {i : I // i∉J}

def matching {E : Type*} [DecidableEq E] (r : I→E) (t : E) : Finset I := Finset.univ.filter fun i=>r i=t
variable {E : Type*} [DecidableEq E]
theorem mem_hit_iff {r : I → E} {t : E} {J : Finset I} (h : matching r t=J) (i : I) :
    i∈J ↔ r i=t := by rw [←h];simp [matching]

noncomputable def hitInputEquiv (J : Finset I) (t : E) (W : Type*) :
    {p : (I → E) × (I → W) // matching p.1 t=J} ≃ (J → W) × (Outside J → Other t × W) where
  toFun p := (fun j => p.val.2 j.val,fun j => (⟨p.val.1 j.val,fun he => j.property ((mem_hit_iff p.property _).2 he)⟩,p.val.2 j.val))
  invFun x := ⟨(fun i => if hi : i∈J then t else (x.2 ⟨i,hi⟩).1.val,fun i => if hi : i∈J then x.1 ⟨i,hi⟩ else (x.2 ⟨i,hi⟩).2),by
    ext i;by_cases hi : i∈J
    · simp [matching,hi]
    · simp [matching,hi,(x.2 ⟨i,hi⟩).1.property]⟩
  left_inv p := by
    apply Subtype.ext;apply Prod.ext
    · funext i;by_cases hi : i∈J
      · simpa [hi] using ((mem_hit_iff p.property i).1 hi).symm
      · simp [hi]
    · funext i;by_cases hi : i∈J <;> simp [hi]
  right_inv x := by
    apply Prod.ext
    · funext i;simp [i.property]
    · funext i;apply Prod.ext
      · apply Subtype.ext;simp [i.property]
      · simp [i.property]

variable {s : GuardShape} [Small s]

def allRegistered (t : OpenRow s) (p : (I → Edge s) × (I → Exponents s)) : Prop :=
  ∀ j,∃ i, priorMeets t (localPoint t (p.1 i) (p.2 i)) j

theorem hitInput_covered (J : Finset I) (t : OpenRow s)
    (p : {p : (I → Edge s) × (I → Exponents s) // matching p.1 t.edge=J}) :
    allRegistered t p.val ↔ (hitInputEquiv J t.edge (Exponents s) p) ∈
      jointGames J (Outside J) (Exponents s) (Other t.edge × Exponents s) (chosen t) (offpath t) := by
  classical
  simp only [allRegistered,jointGames,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'; intro j;constructor
  · rintro ⟨i,hi⟩;by_cases hmem : i∈J
    · left;refine ⟨⟨i,hmem⟩,?_⟩
      have eq:=(mem_hit_iff p.property i).1 hmem
      simpa [hitInputEquiv,chosen,eq] using hi
    · right;exact ⟨⟨i,hmem⟩,hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · refine ⟨i.val,?_⟩; have eq:=(mem_hit_iff p.property i.val).1 i.property
      simpa [hitInputEquiv,chosen,eq] using hi
    · exact ⟨i.val,hi⟩

/-- Number of all complete branch/exponent assignments with a fixed physical
hit set and successful coordinate coverage, as an exact integer. -/
theorem fixed_hits_numerator (J : Finset I) (t : OpenRow s) :
    (Fintype.card {p : {p : (I → Edge s) × (I → Exponents s) // matching p.1 t.edge=J} // allRegistered t p.val} : Int) =
      numerator t (Fintype.card I) J.card := by
  classical
  let e := hitInputEquiv J t.edge (Exponents s)
  let g:=jointGames J (Outside J) (Exponents s) (Other t.edge × Exponents s) (chosen t) (offpath t)
  let ef : {p : {p : (I → Edge s) × (I → Exponents s) // matching p.1 t.edge=J} // allRegistered t p.val} ≃ ↥g :=
    e.subtypeEquiv (fun p => hitInput_covered J t p)
  rw [Fintype.card_congr ef,Fintype.card_coe]
  have h := numeric_local_correspondence J (Outside J) t
  have size : Fintype.card (Outside J) = Fintype.card I-J.card := by
    change Fintype.card {i : I // i∉J} = _
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fintype.card_coe,size,Nat.add_sub_of_le (Finset.card_le_univ _)] at h
  exact h

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.fixed_hits_numerator
