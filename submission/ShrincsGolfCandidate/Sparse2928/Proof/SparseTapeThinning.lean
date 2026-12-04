import ShrincsGolfCandidate.Sparse2928.Proof.SparseInitialBody
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWitness
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open Numeric.Thinning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I J A : Type*} [Fintype I] [Fintype A]

def selectPass (pos : Position) (u : Finset I) (rs : List Rounds) (p : I→Owner) (t : Owner)
    (k : Tape rs) (h : I→Tape rs) := pass pos rs (fun i:u=>p i.val) t k (fun i:u=>h i.val)

abbrev TapeDemand : List Rounds → Type
  | []=>Coordinate terminalShape
  | _::rs=>Coordinate middleShape ⊕ TapeDemand rs

noncomputable instance demandFinite : (rs : List Rounds) → Fintype (TapeDemand rs)
  | []=>inferInstanceAs (Fintype (Fin 4))
  | _::rs=>letI := demandFinite rs;inferInstanceAs (Fintype (Fin 5 ⊕ TapeDemand rs))

def demandCount (rs : List Rounds) := rs.length*5+4

theorem tape_card (rs : List Rounds) : Fintype.card (TapeDemand rs)=demandCount rs := by
  induction rs with
  | nil=>rfl
  | cons s rs ih=>
    change Fintype.card (Fin 5 ⊕ TapeDemand rs)=_
    rw [Fintype.card_sum,Fintype.card_fin,ih];simp [demandCount,Nat.add_mul];omega

def relation (pos : Position) : (rs : List Rounds) → (p : I→Owner) → Owner → Tape rs → (I→Tape rs) → I → TapeDemand rs → Prop
  | [],p,t,k,h,i,j=>registered (Fin.last 10) (atSite (g:=terminalShape) pos (p i) (h i).1 (h i).2)
    (requestedAddr (Fin.last 10) (atSite (g:=terminalShape) pos t k.1 k.2) j) (terminalShape.caps j-k.2.val j)
  | s::rs,p,t,k,h,i,.inl j=>registered s (atSite (g:=middleShape) pos (p i) (h i).1.1 (h i).1.2)
    (requestedAddr s (atSite (g:=middleShape) pos t k.1.1 k.1.2) j) (middleShape.caps j-k.1.2.val j)
  | _::rs,p,t,k,h,i,.inr j=>relation pos rs (fun a=>(p a).shift (h a).1.1) (t.shift k.1.1) k.2 (fun a=>(h a).2) i j

theorem selected_iff (pos : Position) (u : Finset I) (rs : List Rounds) (p : I→Owner) (t : Owner)
    (k : Tape rs) (h : I→Tape rs) : selectPass pos u rs p t k h ↔ covers (relation pos rs p t k h) u := by
  induction rs generalizing p t with
  | nil=>
    constructor
    · intro z j;obtain ⟨i,hi⟩:=z j;exact ⟨i.val,i.property,hi⟩
    · intro z j;obtain ⟨i,hi,hh⟩:=z j;exact ⟨⟨i,hi⟩,hh⟩
  | cons s rs ih=>
    constructor
    · rintro ⟨a,b⟩ (j|j)
      · obtain ⟨i,hi⟩:=a j;exact ⟨i.val,i.property,hi⟩
      · exact (ih (fun i=>(p i).shift (h i).1.1) (t.shift k.1.1) k.2 (fun i=>(h i).2)).1 b j
    · intro z;constructor
      · intro j;obtain ⟨i,hi,hh⟩:=z (.inl j);exact ⟨⟨i,hi⟩,hh⟩
      · apply (ih (fun i=>(p i).shift (h i).1.1) (t.shift k.1.1) k.2 (fun i=>(h i).2)).2;intro j;exact z (.inr j)

theorem pass_price (pos : Position) (u : Finset I) (rs : List Rounds) (n : Nat)
    (p : I→Owner) (t : Owner) (k : Tape rs) (h : I→Tape rs)
    (hj : demandCount rs≤n) (hn : n≤u.card) (cover : selectPass pos u rs p t k h) :
    (u.card-demandCount rs).choose (n-demandCount rs)≤((u.powersetCard n).filter (fun v=>selectPass pos v rs p t k h)).card := by
  have x:=covered_subsets (relation pos rs p t k h) u n ((tape_card rs).trans_le hj) hn ((selected_iff ..).1 cover)
  rw [tape_card] at x
  simpa only [selected_iff] using x

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.pass_price
