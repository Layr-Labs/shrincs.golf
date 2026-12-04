import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalIE

/-! The concrete conditional numerator, with both the same-leaf class and the
15 other leaves evaluated by coefficients of products of digit polynomials. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Other {E : Type*} (l : E) := {a : E // a≠l}
variable {s : GuardShape} [Small s]

def chosen (t : OpenRow s) (e : Exponents s) : Coordinate s → Prop := priorMeets t (localPoint t t.edge e)
def offpath (t : OpenRow s) (p : Other t.edge × Exponents s) : Coordinate s → Prop :=
  priorMeets t (localPoint t p.1.val p.2)

noncomputable def otherCount (t : OpenRow s) (S : Finset (Coordinate s)) : Nat := ∑ l : Other t.edge,countMiss t l.val S

theorem otherCount_eq (t : OpenRow s) (S : Finset (Coordinate s)) :
    (allMiss (offpath t) S).card=otherCount t S := by
  classical
  unfold allMiss otherCount
  rw [Finset.card_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro l _
  rw [←countMiss_eq,allMiss,Finset.card_filter];rfl

noncomputable def numerator (t : OpenRow s) (m v : Nat) : Int :=
  ∑ S ∈ (Finset.univ : Finset (Coordinate s)).powerset,(-1 : Int)^S.card *
    ((countMiss t t.edge S : Int)^v * (otherCount t S : Int)^(m-v))

theorem numeric_local_correspondence (H O : Type*) [Fintype H] [Fintype O] (t : OpenRow s) :
    ((jointGames H O (Exponents s) (Other t.edge × Exponents s) (chosen t) (offpath t)).card : Int) =
      numerator t (Fintype.card H+Fintype.card O) (Fintype.card H) := by
  rw [jointGames_card];unfold numerator
  simp only [Nat.add_sub_cancel_left,otherCount_eq]
  apply Finset.sum_congr rfl;intro S _
  have hw : (allMiss (chosen t) S).card = countMiss t t.edge S := countMiss_eq t t.edge S
  rw [hw]

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.numeric_local_correspondence
