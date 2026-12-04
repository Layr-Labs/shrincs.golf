import ShrincsGolfCandidate.Sparse2928.Proof.NumericDP
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Packed
open ShrincsGolfCandidate.Sparse2928.Numeric

/-- A 512-bit radix separates sums of at most 114 products of 225-bit weights. -/
def digit (v i : Nat) := (v >>> (512*i)) &&& (2^512-1)

def pack (n : Nat) (f : Nat→Nat) : Nat := sum n (fun i=>f i <<< (512*i))

def fetch (v : Vec) (i : Nat) := v.getD i 0

def mask (n : Nat) := pack n (fun _=>1)

/-- Simultaneously round all lanes from 448 fraction bits back to 224. -/
def rounded (u ones : Nat) :=
  (((u+(2^224-1)*ones) >>> 224) &&& ((2^256-1)*ones))

def kt (q : Nat) (p : Mat) : Mat := tab (q+1) fun z=>
  tab (z+1) (fun j=>pack (z+1) (fun m=>kernelCell p z m j))

def step (q : Nat) (p : Mat) (cols : Mat) (old : Vec) : Vec :=
  let diag:=tab (q+1) fun b=>pack (q-b+1) (fun j=>digit (fetch old (j+b)) j)
  tab (q+1) fun z=>
    let ones:=mask (z+1)
    let tmp:=rounded (sum (q-z+1) (fun b=>read p (q-z) b*fetch diag b)) ones
    rounded (sum (z+1) (fun j=>read cols z j*digit tmp j)) ones

def iterate (q : Nat) (p cols : Mat) : Nat → Vec → Vec
  | 0, old => old
  | n+1, old => iterate q p cols n (step q p cols old)

def inside (q : Nat) : Nat :=
  let p:=bins 16 q;let cols:=kt q p
  let tv:=tab (q+1) (terminal p)
  let a:=bins 8 q
  let v:=iterate q p cols 10 (tab (q+1) (fun z=>pack (z+1) (fetch tv)))
  round2 (sum (q+1) (fun z=>sum (z+1) (fun m=>read p q z*read a z m*digit (fetch v z) m)))

end ShrincsGolfCandidate.Sparse2928.Numeric.Packed
