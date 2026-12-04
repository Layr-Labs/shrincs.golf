import ShrincsGolfCandidate.Sparse2928.Proof.SparseDivergence
import ShrincsGolfCandidate.Sparse2928.Proof.SparseRowProbability
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators

/-- The inclusion–exclusion pair for one target and one missing-coordinate mask. -/
def pairAD (s : GuardShape) (e : Coordinate s→Nat) (S : Finset (Coordinate s)) : Nat×Nat :=
  (shapeMiss s e S (s.depth+1),∑j:Fin s.depth,2^(s.depth-1-j.val)*shapeMiss s e S j.val)

def signedMoment (neg : Bool) (a d m v : Nat) : Int :=
  (if neg then -1 else 1)*(a:Int)^v*(d:Int)^(m-v)

def termIE (s : GuardShape) (e : Coordinate s→Nat) (m v : Nat) : Int :=
  ∑S∈(Finset.univ : Finset (Coordinate s)).powerset,
    let ad:=pairAD s e S
    (-1:Int)^S.card*(ad.1^v*ad.2^(m-v) : Nat)

def directIE (s : GuardShape) (m v : Nat) : Int := ((RankedWords.enumerate s.caps s.weight).map fun e=>termIE s e m v).sum

theorem numerator_eq_term {s : GuardShape} [Divergence s] (t : OpenRow s) (m v : Nat) :
    numerator t m v=termIE s t.word.val m v := by
  unfold numerator termIE
  apply Finset.sum_congr rfl;intro S _
  rw [countMiss_shape,diverge_self,otherCount_shape]
  simp only [pairAD,Nat.cast_mul,Nat.cast_pow]

theorem word_sum_list (s : GuardShape) (f : (Coordinate s→Nat)→Int) :
    (∑e:Exponents s,f e.val)=((RankedWords.enumerate s.caps s.weight).map f).sum := by
  classical
  let W:=RankedWords.enumerate s.caps s.weight
  have nd : W.Nodup := (List.Nat.nodup_antidiagonalTuple (s.depth+1) _).filter _
  have h (e : Coordinate s→Nat) : e∈W.toFinset ↔ (∀j,e j≤s.caps j) ∧ ∑j,e j=s.weight := by
    rw [List.mem_toFinset];exact RankedWords.valid _ _ _
  rw [←Finset.sum_subtype W.toFinset h f,List.sum_toFinset f nd]

theorem rowNumerator_eq_directIE (s : GuardShape) [Divergence s] (t : Edge s) (m v : Nat) :
    rowNumerator s t m v=directIE s m v := by
  unfold rowNumerator directIE
  simp_rw [numerator_eq_term]
  exact word_sum_list s fun e=>termIE s e m v

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.rowNumerator_eq_directIE
