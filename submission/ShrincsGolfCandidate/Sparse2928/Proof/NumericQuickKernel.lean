import ShrincsGolfCandidate.Sparse2928.Proof.NumericQuickStep
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobalReplay
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

def fastKernel (z m wm pm out : Nat) : Bool :=
  let n:=z+1;let mask256:=quickMask 832 256 n
  let x:=dot (m+1) (fun v=>qword wm v*localHi false m v)
    (fun v=>(pm <<< (832*v)) &&& mask256)+(unit*unit-1)*quickMask 832 1 n
  decide (x=unit*unit*(out &&& mask256)+(x &&& quickMask 832 448 n))

def fastTranspose (z j : Nat) (rows : Vec) (out : Nat) : Bool :=
  decide (qenc (z+1) (fun m=>qword (rows.getD m 0) j)=out &&& quickMask 832 256 (z+1))

def fastK (z i : Nat) (p rows cols : Vec) :=
  fastKernel z i (p.getD i 0) (p.getD (z-i) 0) (rows.getD i 0) && fastTranspose z i rows (cols.getD i 0)

theorem shift_fast (r v : Nat) : shifted r v=r <<< (832*v) := by
  simp only [shifted,Nat.shiftLeft_eq,Nat.pow_mul]
  rfl

theorem kernel_fast (z i : Nat) (p r c : Vec) : kernelOK z i p r c=fastK z i p r c := by
  simp only [kernelOK,KernelBandOK,kernelBand,transposeOK,fastK,fastKernel,fastTranspose,
    width_fast,word_fast,shift_fast,ones_fast,enc_fast]
  have hw (m wm:Nat) : KernelWeights m wm=(fun v=>qword wm v*localHi false m v) := by
    funext v; simp only [KernelWeights,word_fast]
  rw [hw]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
