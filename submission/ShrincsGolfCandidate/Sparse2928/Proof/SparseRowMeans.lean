import ShrincsGolfCandidate.Sparse2928.Proof.SparseInitial
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTranscript

/-! Separate the current guard words from later, independent oracle coordinates.
Every prior history keeps its full position and owner until its opening is matched. -/
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] {g : GuardShape}

noncomputable instance (g : GuardShape) : Fintype (Exponents g) :=
  Fintype.ofEquiv (Fin (RankedWords.enumerate g.caps g.weight).length) (RankedWords.rank _ _ rfl)

instance : Nonempty (Exponents middleShape) := ⟨RankedWords.middle 0⟩
instance : Nonempty (Exponents terminalShape) := ⟨RankedWords.terminal 0⟩

def atSite (pos : Position) (owner : Owner) (e : Edge g) (w : Exponents g) : OpenRow g :=
  ⟨pos,owner,e,w⟩

def CoveredRow (s : Rounds) (pos : Position) (p : I→Owner) (t : Owner) (e : Edge g)
    (r : I→Edge g) (w : Exponents g) (x : I→Exponents g) : Prop :=
  ∀j,∃i, registered s (atSite pos (p i) (r i) (x i))
    (requestedAddr s (atSite pos t e w) j) (g.caps j-w.val j)

def localRow (e : Edge g) (w : Exponents g) : OpenRow g := ⟨0,⟨0,0⟩,e,w⟩

def localPass (e : Edge g) (r : I→Edge g) (w : Exponents g) (x : I→Exponents g) : Prop :=
  ∀j,∃i,priorMeets (localRow e w) (localRow (r i) (x i)) j

theorem covered_iff (s : Rounds) (pos : Position) (p : I→Owner) (t : Owner) (e : Edge g)
    (r : I→Edge g) (w : Exponents g) (x : I→Exponents g) :
    CoveredRow s pos p t e r w x ↔ localPass e (restrictTo (sameOwner p t) r) w (restrictTo (sameOwner p t) x) := by
  unfold CoveredRow
  change (∀j,∃i,registered s (atSite pos (p i) (r i) (x i)) (requestedAddr s (atSite pos t e w) j)
      (g.caps j-(atSite pos t e w).word.val j)) ↔ _
  rw [all_registered_iff]
  constructor
  · intro h j
    obtain ⟨i,_,ht,ho⟩:=h j
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩,ho⟩
  · intro h j
    obtain ⟨i,hi⟩:=h j
    exact ⟨i.val,rfl,(Finset.mem_filter.mp i.property).2,hi⟩

noncomputable def rowWeight (e : Edge g) (r : I→Edge g) : ℚ :=
  umean (Exponents g) fun w=>umean (I→Exponents g) fun x=>if localPass e r w x then 1 else 0

theorem restrictMean {A : Type*} [Fintype A] [Nonempty A] (M : Finset I) (f : (M→A)→ℚ) :
    umean (I→A) (fun x=>f (restrictTo M x))=umean (M→A) f := by
  let e:=Equiv.piEquivPiSubtypeProd (fun i=>i∈M) (fun _=>A)
  exact (umean_equiv e (fun x=>f x.1)).trans (umean_fst _ _ _)

theorem meanMul {A : Type*} [Fintype A] (f : A→ℚ) (k : ℚ) :
    umean A (fun x=>f x*k)=umean A f*k := by
  unfold umean; rw [←Finset.sum_mul]; ring

theorem word_cut [Nonempty (Exponents g)] (s : Rounds) (pos : Position) (p : I→Owner) (t : Owner)
    (e : Edge g) (r : I→Edge g) (K : ℚ) :
    umean (Exponents g) (fun w=>umean (I→Exponents g) (fun x=>if CoveredRow s pos p t e r w x then K else 0)) =
      rowWeight e (restrictTo (sameOwner p t) r)*K := by
  classical
  let M:=sameOwner p t
  letI : DecidableEq (↥(sameOwner p t)) := Classical.decEq _
  rw [rowWeight,←meanMul]
  apply congrArg (umean (Exponents g))
  funext w
  rw [←meanMul]
  have h := restrictMean M (fun y=>if localPass e (restrictTo M r) w y then K else 0)
  simp only [covered_iff,ite_mul,one_mul,zero_mul]
  exact h.trans (umean_inst _ _ fun _=>rfl)

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.word_cut
