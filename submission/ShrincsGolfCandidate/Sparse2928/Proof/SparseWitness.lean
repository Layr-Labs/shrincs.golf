import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Thinning

variable {I J : Type*} [Fintype J] [DecidableEq I]

def covers (rel : I→J→Prop) (s : Finset I) := ∀j,∃i∈s,rel i j

theorem witnesses {rel : I→J→Prop} {u : Finset I} (hu : covers rel u) :
    ∃ w⊆u, w.card≤Fintype.card J ∧ covers rel w := by
  classical
  choose f hf hr using hu
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
    exact hf j
  · simpa using Finset.card_image_le (s:=Finset.univ (α:=J)) (f:=f)
  · intro j
    exact ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hr j⟩

theorem covered_subsets (rel : I→J→Prop) (u : Finset I) (n : Nat) (hj : Fintype.card J≤n)
    (hn : n≤u.card) (hu : covers rel u) [DecidablePred (covers rel)] :
    (u.card-Fintype.card J).choose (n-Fintype.card J) ≤
      ((u.powersetCard n).filter (covers rel)).card := by
  classical
  obtain ⟨w,hwu,hwj,hw⟩:=witnesses hu
  obtain ⟨v,hwv,hvu,hv⟩:=Finset.exists_subsuperset_card_eq hwu hwj (hj.trans hn)
  have hcard:=Finset.card_filter_powersetCard_subset v u n hvu (hv.le.trans hj)
  rw [hv] at hcard
  rw [←hcard]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hn',hvs⟩:=Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨hn',?_⟩
  intro j
  obtain ⟨i,hi,hr⟩:=hw j
  exact ⟨i,hvs (hwv hi),hr⟩

end ShrincsGolfCandidate.Sparse2928.Numeric.Thinning
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Thinning.covered_subsets
