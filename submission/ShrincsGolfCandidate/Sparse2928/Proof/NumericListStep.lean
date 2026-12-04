import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickStep
import ShrincsGolfCandidate.Sparse2928.Proof.NumericChunks
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

theorem dot_head (n : Nat) (w f : Nat→Nat) : dot (n+1) w f =
    w 0*f 0+dot n (fun j=>w (j+1)) (fun j=>f (j+1)) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot] at ih ⊢;omega

def seqDot : Nat→Nat→Nat→Nat→List Nat→Nat
  | 0,_,_,_,_ => 0
  | _+1,_,_,_,[] => 0
  | t+1,i,w,m,x::xs => qword w i*(x &&& m)+seqDot t (i+1) w m xs

theorem seqDot_eq (t i w m : Nat) (l : List Nat) : seqDot t i w m l =
    dot t (fun j=>qword w (i+j)) (fun j=>(l[j]?.getD 0) &&& m) := by
  induction t generalizing i l with
  | zero => rfl
  | succ t ih =>
    rw [dot_head]
    cases l with
    | nil =>
      simp only [List.getElem?_nil,Option.getD_none,Nat.zero_and,Nat.mul_zero,Nat.zero_add,seqDot]
      have e:=ih (i+1) []
      cases t <;> simpa [seqDot,dot,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
    | cons x xs =>
      simp only [seqDot,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,List.getElem?_cons_succ]
      rw [ih]
      simp only [Nat.add_assoc,Nat.add_comm 1]

theorem array_get (a : Vec) (i : Nat) : a.getD i 0 = a.toList[i]?.getD 0 := by
  by_cases hi : i<a.size <;> simp [Array.getD,hi]

def listBand (t n w : Nat) (a : Vec) (out : Nat) : Bool :=
  let m:=quickMask 832 256 n
  let x:=seqDot t 0 w m a.toList+(unit-1)*quickMask 832 1 n
  decide (x=unit*(out &&& m)+(x &&& quickMask 832 224 n))

theorem listBand_eq (t n w : Nat) (a : Vec) (out : Nat) :
    qband t n w (a.getD · 0) out = listBand t n w a out := by
  simp only [qband,listBand,seqDot_eq,Nat.zero_add,array_get]

def listI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  qdiag q z rows (ds.getD z 0) &&
  listBand (q-z+1) (z+1) (pw.getD (q-z) 0) ds (tmp.getD z 0) &&
  listBand (z+1) (z+1) (tmp.getD z 0) (cols.getD z #[]) (output.getD z 0)

theorem list_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) :
    checkI q pw rows ds tmp output cols z=listI q pw rows ds tmp output cols z := by
  rw [quickI_correct]
  have col : read cols z=(fun j=>(cols.getD z #[]).getD j 0) := rfl
  simp only [quickI,listI,col,listBand_eq]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
