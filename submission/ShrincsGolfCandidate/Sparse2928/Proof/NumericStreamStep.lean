import ShrincsGolfCandidate.Sparse2928.Proof.NumericListStep
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

def diagonalList : Nat→Nat→List Nat→Nat
  | 0,_,_=>0
  | _+1,_,[]=>0
  | n+1,i,x::xs=>(qword x i <<< (832*i))+diagonalList n (i+1) xs

theorem enc_dot (n : Nat) (f : Nat→Nat) :
    qenc n f = dot n (fun _=>1) (fun i=>f i <<< (832*i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qenc,dot,ih]

theorem diagonal_list_eq (n a : Nat) (l : List Nat) : diagonalList n a l =
    dot n (fun _=>1) (fun j=>qword (l[j]?.getD 0) (a+j) <<< (832*(a+j))) := by
  induction n generalizing a l with
  | zero => rfl
  | succ n ih =>
    rw [dot_head]
    cases l with
    | nil =>
      have e:=ih (a+1) []
      cases n <;> simpa [diagonalList,dot,qword,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
    | cons x xs =>
      simp only [diagonalList,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,List.getElem?_cons_succ,Nat.one_mul]
      rw [ih]
      simp only [Nat.add_assoc,Nat.add_comm 1]

def streamDiag (q b : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (diagonalList (q-b+1) 0 (rows.toList.drop b) = out &&& quickMask 832 256 (q-b+1))

theorem stream_diag_eq (q b : Nat) (a : Vec) (out : Nat) : qdiag q b a out=streamDiag q b a out := by
  simp only [qdiag,streamDiag,diagonal_list_eq,enc_dot,List.getElem?_drop,Nat.zero_add,array_get,Nat.add_comm b]

def streamI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  streamDiag q z rows (ds.getD z 0) &&
  listBand (q-z+1) (z+1) (pw.getD (q-z) 0) ds (tmp.getD z 0) &&
  listBand (z+1) (z+1) (tmp.getD z 0) (cols.getD z #[]) (output.getD z 0)

theorem stream_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) :
    checkI q pw rows ds tmp output cols z=streamI q pw rows ds tmp output cols z := by
  rw [list_correct]
  simp only [listI,streamI,stream_diag_eq]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
