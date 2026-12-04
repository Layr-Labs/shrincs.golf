import ShrincsGolfCandidate.Sparse2928.Proof.NumericMatrixReplay
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

def diagOK (q b : Nat) (rows : Vec) (d : Nat) : Bool :=
  decide (enc base (q-b+1) (fun j=>word (rows.getD (j+b) 0) j)=atWidth 256 (q-b+1) d)

def bandOK (t n w : Nat) (c : Nat→Nat) (y : Nat) : Bool :=
  let x:=dotBand t n w c
  decide (x=unit*atWidth 256 n y+atWidth 224 n x)

def checkI (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) (z : Nat) : Bool :=
  diagOK q z rows (ds.getD z 0) &&
  bandOK (q-z+1) (z+1) (pw.getD (q-z) 0) (ds.getD · 0) (tmp.getD z 0) &&
  bandOK (z+1) (z+1) (tmp.getD z 0) (read cols z) (output.getD z 0)

theorem checkI_correct (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat)
    (all : ∀z≤q, checkI q pw rows ds tmp output cols z=true) :
    StepInput q pw rows ds tmp output cols := by
  have h (z : Nat) (hz : z≤q) := all z hz
  simp only [checkI,diagOK,bandOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun z hz=>(h z hz).1.1,fun z hz=>(h z hz).1.2,fun z hz=>(h z hz).2⟩

def rangeCheck (a n : Nat) (f : Nat→Bool) := (List.range n).all (fun i=>f (a+i))

theorem checked_range {a n : Nat} {f : Nat→Bool} (h : rangeCheck a n f=true) {i : Nat}
    (lo : a≤i) (hi : i<a+n) : f i=true := by
  have e:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using e

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
