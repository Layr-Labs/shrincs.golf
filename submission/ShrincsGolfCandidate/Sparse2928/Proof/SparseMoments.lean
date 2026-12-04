import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalSums
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators

abbrev Cell := Nat × Nat

def placeBase := 2^256
def schedule : List Cell := [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (3, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (13, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 5), (10, 5), (11, 5), (12, 5), (13, 5), (6, 6), (7, 6), (8, 6), (9, 6), (10, 6), (11, 6), (12, 6), (13, 6), (7, 7), (8, 7), (9, 7), (10, 7), (11, 7), (12, 7), (13, 7), (8, 8), (9, 8), (10, 8), (11, 8), (12, 8), (13, 8)]

def place : List Cell → (Cell → Int) → Int
  | [],_ => 0
  | c::cs,f => f c + (placeBase : Int)*place cs f

theorem place_add (cs : List Cell) (f g : Cell → Int) :
    place cs (fun c => f c+g c)=place cs f+place cs g := by
  induction cs with
  | nil => simp [place]
  | cons c cs h => simp only [place,h];ring

theorem place_lmul (cs : List Cell) (a : Int) (f : Cell → Int) :
    place cs (fun c => a*f c)=a*place cs f := by
  induction cs with
  | nil => simp [place]
  | cons c cs h => simp only [place,h];ring

theorem place_zero (cs : List Cell) : place cs (fun _ => 0)=0 := by
  induction cs with
  | nil => rfl
  | cons c cs h => simp [place,h]

theorem place_sum {α : Type*} (cs : List Cell) (xs : List α) (f : α → Cell → Int) :
    place cs (fun c=>(xs.map (fun x=>f x c)).sum)=(xs.map (fun x=>place cs (f x))).sum := by
  induction xs with
  | nil => simp [place_zero]
  | cons x xs h => simp only [List.map_cons,List.sum_cons,place_add,h]

theorem place_fsum {A : Type*} [DecidableEq A] (cs : List Cell) (U : Finset A) (f : A→Cell→Int) :
    place cs (fun c=>∑x∈U,f x c)=∑x∈U,place cs (f x) := by
  induction U using Finset.induction_on with
  | empty => simp [place_zero]
  | insert x u h ih => simp only [Finset.sum_insert h,place_add,ih]

def packTerm (s : GuardShape) (e : Coordinate s→Nat) : Int :=
  ∑S∈(Finset.univ : Finset (Coordinate s)).powerset,
    let ad:=pairAD s e S
    (-1:Int)^S.card * place schedule (fun c=>((ad.1^c.2 * ad.2^(c.1-c.2) : Nat):Int))

def packBatch (s : GuardShape) (ws : List (Coordinate s→Nat)) := (ws.map (packTerm s)).sum

theorem packTerm_eq (s : GuardShape) (e : Coordinate s→Nat) :
    packTerm s e=place schedule (fun c=>termIE s e c.1 c.2) := by
  unfold packTerm termIE
  rw [place_fsum]
  apply Finset.sum_congr rfl;intro S _
  exact (place_lmul _ _ _).symm

theorem packed_list (s : GuardShape) : packBatch s (RankedWords.enumerate s.caps s.weight)=
    place schedule (fun c=>directIE s c.1 c.2) := by
  unfold packBatch directIE
  rw [place_sum]
  apply congrArg List.sum;apply List.map_congr_left;intro e _
  exact packTerm_eq s e

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.packed_list
