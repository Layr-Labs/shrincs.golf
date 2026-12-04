import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuick
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

theorem enc_succ_tail (b n : Nat) (f : Nat→Nat) :
    enc b (n+1) f = enc b n f + b^n*f n := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    change f 0+b*enc b (n+1) (fun i=>f (i+1))=_
    rw [ih,Nat.mul_add,Nat.pow_succ]
    change f 0+(b*enc b n (fun i=>f (i+1))+b*(b^n*f (n+1)))=_
    rw [←Nat.add_assoc]
    congr 1
    ac_rfl

def qword (x i : Nat) := (x >>> (832*i)) &&& ((1 <<< 256)-1)
def qenc : Nat→(Nat→Nat)→Nat
  | 0,_=>0
  | n+1,f=>qenc n f+(f n <<< (832*n))

theorem word_fast (r i : Nat) : word r i=qword r i := slice_fast .. 
theorem enc_fast (n : Nat) (f : Nat→Nat) : enc base n f=qenc n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enc_succ_tail,ih,qenc,Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm (f n)]
    rfl

theorem width_fast (w n x : Nat) : atWidth w n x=x &&& quickMask 832 w n := by
  unfold atWidth
  rw [quickMask_eq _ _ _ (by decide)]
  rfl

theorem ones_fast (n : Nat) : allOne n=quickMask 832 1 n := by
  exact quickMask_eq stride 1 n (by decide)

def qdiag (q b : Nat) (rows : Vec) (v : Nat) : Bool :=
  decide (qenc (q-b+1) (fun j=>qword (rows.getD (j+b) 0) j) =
    v &&& quickMask 832 256 (q-b+1))

def qband (t n w : Nat) (c : Nat→Nat) (out : Nat) : Bool :=
  let m:=quickMask 832 256 n
  let x:=dot t (qword w) (fun j=>c j &&& m)+(unit-1)*quickMask 832 1 n
  decide (x=unit*(out &&& m)+(x &&& quickMask 832 224 n))

theorem qdiag_eq (q b : Nat) (rs : Vec) (d : Nat) : diagOK q b rs d=qdiag q b rs d := by
  simp only [diagOK,qdiag,enc_fast,word_fast,width_fast]
theorem qband_eq (t n w : Nat) (c : Nat→Nat) (o : Nat) : bandOK t n w c o=qband t n w c o := by
  simp only [bandOK,dotBand,qband,width_fast,ones_fast,funext (word_fast w)]

def quickI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  qdiag q z rows (ds.getD z 0) &&
  qband (q-z+1) (z+1) (pw.getD (q-z) 0) (ds.getD · 0) (tmp.getD z 0) &&
  qband (z+1) (z+1) (tmp.getD z 0) (read cols z) (output.getD z 0)

theorem quickI_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) :
    checkI q pw rows ds tmp output cols z=quickI q pw rows ds tmp output cols z := by
  simp only [checkI,quickI,qdiag_eq,qband_eq]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
