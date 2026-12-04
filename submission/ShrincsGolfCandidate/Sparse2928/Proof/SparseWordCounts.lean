import ShrincsGolfCandidate.Sparse2928.Proof.SparseRowMeans
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoefficients

/-! The two exact rank-space sizes, and all restricted coordinate counts needed
by the local inclusion–exclusion fill, are counts of the actual word subtype. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators

abbrev Box {n : Nat} (r : Fin n → Nat) (v : Nat) :=
  {a : (i : Fin n) → Fin (r i) // ∑ i,(a i).val = v}

def radix (s : GuardShape) (i : Coordinate s) := s.caps i+1

def wordEquiv (s : GuardShape) : Exponents s ≃ Box (radix s) s.weight where
  toFun e := ⟨fun i => ⟨e.val i,Nat.lt_succ_of_le (e.property.1 i)⟩,e.property.2⟩
  invFun e := ⟨fun i => (e.val i).val,fun i => Nat.le_of_lt_succ (e.val i).isLt,e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem box_card {n : Nat} (r : Fin n → Nat) (v : Nat) (hr : ∏ i,r i < Coeff.base) :
    Fintype.card (Box r v) = Coeff.coeff v (∏ i,Coeff.geom (r i)) := by
  rw [Coeff.coeff_geom_prod r v hr,← Fintype.card_subtype]

class Small (s : GuardShape) : Prop where
  small : ∏i,radix s i<Coeff.base

instance : Small middleShape := ⟨by decide +kernel⟩
instance : Small terminalShape := ⟨by decide +kernel⟩

theorem card_word (s : GuardShape) [Small s] : Fintype.card (Exponents s)=Coeff.coeff s.weight (∏i,Coeff.geom (radix s i)) := by
  rw [Fintype.card_congr (wordEquiv s),box_card _ _ (Small.small (s:=s))]

noncomputable def boundedWords (s : GuardShape) (r : Coordinate s → Nat) : Finset (Exponents s) :=
  Finset.univ.filter fun e => ∀ i,e.val i<r i

theorem card_boundedWords (s : GuardShape) [Small s] (r : Coordinate s → Nat) (hr : ∀ i,r i≤radix s i) :
    (boundedWords s r).card=Coeff.coeff s.weight (∏ i,Coeff.geom (r i)) := by
  classical
  have small : ∏ i,r i<Coeff.base := lt_of_le_of_lt (Finset.prod_le_prod' (fun i _ => hr i)) (Small.small (s:=s))
  rw [← box_card r _ small,← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun e => ⟨fun i => ⟨e.val.val i,(Finset.mem_filter.mp e.property).2 i⟩,e.val.property.2⟩
    invFun := fun e => ⟨⟨fun i => (e.val i).val,fun i => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (e.val i).isLt (hr i)),e.property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (e.val i).isLt⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.card_word
#print axioms ShrincsGolfCandidate.Sparse2928.card_boundedWords
