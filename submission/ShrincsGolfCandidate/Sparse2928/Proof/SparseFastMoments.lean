import ShrincsGolfCandidate.Sparse2928.Proof.SparseLiteralWords
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrankLists
namespace ShrincsGolfCandidate.Sparse2928
set_option maxRecDepth 9000

/-- One Horner series uses a single multiply by the common off-edge multiplicity. -/
def series (x : Nat) : Nat → Nat
  | 0=>0
  | n+1=>1+x*series x n

def indices (v start n : Nat) : List Cell := (List.range' start n).map fun j=>(v+j,v)

def bands (vs : List Nat) : List Cell := vs.flatMap fun v=>indices v 0 (14-v)

def monomial (a d : Nat) (c : Cell) : Int := (a^c.2*d^(c.1-c.2):Nat)

theorem place_cat (xs ys : List Cell) (f : Cell→Int) :
    place (xs++ys) f=place xs f+(placeBase:Int)^xs.length*place ys f := by
  induction xs with
  | nil => simp [place]
  | cons x xs ih => simp only [List.cons_append,place,List.length_cons,ih,pow_succ];ring

theorem block_horner (a d v start n : Nat) : place (indices v start n) (monomial a d)=
    ((a^v*d^start*series (placeBase*d) n:Nat):Int) := by
  induction n generalizing start with
  | zero => simp [indices,List.range',place,series]
  | succ n ih =>
    rw [show indices v start (n+1)=(v+start,v)::indices v (start+1) n by simp [indices,List.range'_succ]]
    simp only [place,ih,monomial,Nat.add_sub_cancel_left,series,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

def bandHorner (a d : Nat) : List Nat → Nat
  | []=>0
  | v::vs=>a^v*series (placeBase*d) (14-v)+placeBase^(14-v)*bandHorner a d vs

theorem band_horner (a d : Nat) (vs : List Nat) :
    place (bands vs) (monomial a d)=(bandHorner a d vs : Int) := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
    simp only [bands,List.flatMap_cons] at ih ⊢
    rw [place_cat,block_horner,ih]
    simp only [indices,List.length_map,List.length_range',bandHorner,pow_zero,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]

theorem fast_moments (a d : Nat) : place schedule (monomial a d)=(bandHorner a d [1,2,3,4,5,6,7,8]:Int) := by
  rw [show schedule=bands [1,2,3,4,5,6,7,8] by decide +kernel]
  exact band_horner a d _

def fastTerm (s : GuardShape) (e : Coordinate s→Nat) : Int :=
  ∑ S∈(Finset.univ : Finset (Coordinate s)).powerset,
    let ad:=pairAD s e S
    (-1:Int)^S.card*(bandHorner ad.1 ad.2 [1,2,3,4,5,6,7,8]:Int)

theorem packTerm_fast (s : GuardShape) (e : Coordinate s→Nat) : packTerm s e=fastTerm s e := by
  unfold packTerm fastTerm
  apply Finset.sum_congr rfl;intro S _
  exact congrArg ((-1:Int)^S.card*·) (fast_moments _ _)

def fastBatch (s : GuardShape) (words : List (List Nat)) : Int :=
  (words.map fun w=>fastTerm s fun j=>w.getD j.val 0).sum

theorem literal_fast (s : GuardShape) (words : List (List Nat)) : literalBatch s words=fastBatch s words := by
  simp only [literalBatch,fastBatch,packTerm_fast]

theorem slice_mid (start count : Nat) : wordSlice middleShape start count =
    ((((List.range 1190).drop start).take count).map RankedWords.middleDigits) := by
  unfold wordSlice;simp only [List.map_take,List.map_drop,middleShape];rw [RankedWords.middle_list]

theorem slice_end (start count : Nat) : wordSlice terminalShape start count =
    ((((List.range 442).drop start).take count).map RankedWords.terminalDigits) := by
  unfold wordSlice;simp only [List.map_take,List.map_drop,terminalShape];rw [RankedWords.terminal_list]
end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.literal_fast
