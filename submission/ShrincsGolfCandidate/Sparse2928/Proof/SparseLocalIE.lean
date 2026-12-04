import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordCounts
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Exact signed sum for any split of the previous disclosures into full-leaf
hits and leaves outside the target. The interface counts ordered, repeatable inputs. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
set_option linter.unusedSectionVars false
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem mem_inf {α ι : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α] (s : Finset ι) (f : ι → Finset α) (x : α) :
    x∈s.inf f ↔ ∀ i∈s,x∈f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert,ih]

variable {K : Type*} [Fintype K] [DecidableEq K]
noncomputable def allMiss {α : Type*} [Fintype α] (p : α → K → Prop) (S : Finset K) : Finset α :=
  Finset.univ.filter fun a => ∀ i∈S,¬p a i

theorem mem_allMiss {α : Type*} [Fintype α] (p : α→K→Prop) (S : Finset K) (a : α) :
    a∈allMiss p S ↔ ∀i∈S,¬p a i := by simp [allMiss]

noncomputable def jointGames (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) : Finset ((H → A) × (O → D)) :=
  Finset.univ.filter fun p => ∀ i, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i)

/-- Inclusion–exclusion over the five individual requests. Both populations of
old signatures remain ordered, so repeated prior symbols are counted correctly. -/
theorem jointGames_card (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) :
    ((jointGames H O A D a d).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int)^S.card * (((allMiss a S).card : Int)^Fintype.card H * ((allMiss d S).card : Int)^Fintype.card O) := by
  classical
  let bad (i : K) : Finset ((H → A) × (O → D)) :=
    Finset.univ.filter fun x => (∀ h,¬ a (x.1 h) i) ∧ (∀ o,¬ d (x.2 o) i)
  have hgame : jointGames H O A D a d = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p;simp only [jointGames,mem_inf,bad,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_and_or,not_forall,not_not];simp
  rw [hgame,Finset.inclusion_exclusion_card_inf_compl];apply Finset.sum_congr rfl;intro S _
  have groups : S.inf bad = (Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ (Fintype.piFinset (fun _ : O => allMiss d S)) := by
    ext p;simp only [mem_inf,bad,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      allMiss,Fintype.mem_piFinset]
    constructor
    · intro h;exact ⟨fun j i hi => (h i hi).1 j,fun j i hi => (h i hi).2 j⟩
    · rintro ⟨x,y⟩ i hi;exact ⟨fun j => x j i hi,fun j => y j i hi⟩
  simp [groups,Finset.card_product,Fintype.card_piFinset]

variable {s : GuardShape} [Small s]

def localPoint (t : OpenRow s) (l : Edge s) (e : Exponents s) : OpenRow s := {t with edge:=l,word:=e}

def whole (t l : Edge s) (i : Coordinate s) : Prop := i.val≠s.depth ∧ pathChild i l=pathChild i t ^^^ 1

def partialGuard (t l : Edge s) (i : Coordinate s) : Prop :=
  if i.val=s.depth then t=l else pathChild i t=pathChild i l

theorem priorMeets_iff (t : OpenRow s) (l : Edge s) (e : Exponents s) (i : Coordinate s) :
    priorMeets t (localPoint t l e) i ↔ whole t.edge l i ∨ (partialGuard t.edge l i ∧ t.word.val i≤e.val i) := by
  by_cases h : i.val=s.depth <;> simp [priorMeets,localPoint,whole,partialGuard,h,eq_comm]

noncomputable def restrictedRadix (t : OpenRow s) (l : Edge s) (S : Finset (Coordinate s)) (i : Coordinate s) : Nat :=
  if i∈S ∧ partialGuard t.edge l i then t.word.val i else radix s i

noncomputable def countMiss (t : OpenRow s) (l : Edge s) (S : Finset (Coordinate s)) : Nat :=
  if ∃ j∈S,whole t.edge l j then 0 else Coeff.coeff s.weight (∏ i,Coeff.geom (restrictedRadix t l S i))

theorem countMiss_eq (t : OpenRow s) (l : Edge s) (S : Finset (Coordinate s)) :
    (allMiss (fun e => priorMeets t (localPoint t l e)) S).card=countMiss t l S := by
  classical
  by_cases h : ∃ j∈S,whole t.edge l j
  · rw [countMiss,if_pos h];apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro e he;obtain ⟨j,hj,hwhole⟩:=h
    exact ((mem_allMiss _ _ _).1 he) j hj ((priorMeets_iff _ _ _ _).2 (Or.inl hwhole))
  · rw [countMiss,if_neg h,←card_boundedWords]
    · congr 1;ext e;simp only [mem_allMiss,boundedWords,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro he i;by_cases hi : i∈S ∧ partialGuard t.edge l i
        · rw [restrictedRadix,if_pos hi];exact Nat.lt_of_not_ge (fun bad => he i hi.1 ((priorMeets_iff _ _ _ _).2 (Or.inr ⟨hi.2,bad⟩)))
        · rw [restrictedRadix,if_neg hi];exact Nat.lt_succ_of_le (e.property.1 i)
      · intro he i hi hit
        rcases (priorMeets_iff _ _ _ _).1 hit with hw|⟨hp,hd⟩
        · exact h ⟨i,hi,hw⟩
        · have hh:=he i;rw [restrictedRadix,if_pos ⟨hi,hp⟩] at hh;omega
    · intro i;unfold restrictedRadix;split
      · exact Nat.le_succ_of_le (t.word.property.1 i)
      · rfl

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.jointGames_card
#print axioms ShrincsGolfCandidate.Sparse2928.countMiss_eq
