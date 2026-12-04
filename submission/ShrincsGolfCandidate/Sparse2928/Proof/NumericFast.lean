import ShrincsGolfCandidate.Sparse2928.Proof.NumericPacked
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Fast
open ShrincsGolfCandidate.Sparse2928.Numeric

def dig (s x i : Nat) := (x >>> (s*i)) &&& (2^s-1)
def ones (s n : Nat) := (2^(s*n)-1)/(2^s-1)
def pack (s n : Nat) (f : Nat→Nat) := sum n (fun i=>f i <<< (s*i))
def bins (d q : Nat) : Vec := tab (q+1) fun n=>pack 704 (n+1) (bin d n)
def wgt (p : Vec) (q : Nat) : Vec := tab (q+1) fun m=>
  pack 704 (m+1) (fun v=>dig 704 (p.getD m 0) v*localHi false m v)

def krow (p e : Vec) (z m : Nat) :=
  let u:=ones 704 (z+1)
  (((p.getD (z-m) 0*e.getD m 0+(2^448-1)*u) >>> 448) &&& ((2^256-1)*u))

def cols (q : Nat) (p e : Vec) : Mat := tab (q+1) fun z=>
  let bym:=tab (z+1) (krow p e z)
  tab (z+1) fun j=>pack 512 (z+1) (fun m=>dig 704 (bym.getD m 0) j)

def roundpack (x u : Nat) := (((x+(2^224-1)*u) >>> 224) &&& ((2^256-1)*u))

def step (q : Nat) (p : Vec) (k : Mat) (old : Vec) : Vec :=
  let diag:=tab (q+1) fun b=>pack 512 (q-b+1) (fun j=>dig 512 (old.getD (j+b) 0) j)
  tab (q+1) fun z=>
    let u:=ones 512 (z+1);let bins:=p.getD (q-z) 0
    let tmp:=roundpack (sum (q-z+1) (fun b=>dig 704 bins b*diag.getD b 0)) u
    let cm:=k.getD z #[]
    roundpack (sum (z+1) (fun j=>cm.getD j 0*dig 512 tmp j)) u

def iter (q : Nat) (p : Vec) (k : Mat) : Nat → Vec → Vec
  | 0, v => v
  | n+1, v => iter q p k n (step q p k v)

def inside (q : Nat) : Nat :=
  let p:=bins 16 q;let a:=bins 4 q;let terminal:=bins 8 q;let k:=cols q p (wgt p q)
  let tv:=tab (q+1) (fun m=>round (sum (m+1) (fun v=>dig 704 (terminal.getD m 0) v*localHi true m v)))
  let roots:=iter q p k 10 (tab (q+1) (fun z=>pack 512 (z+1) (tv.getD · 0)))
  round2 (sum (q+1) (fun z=>sum (z+1) (fun m=>
    dig 704 (p.getD q 0) z * dig 704 (a.getD z 0) m * dig 512 (roots.getD z 0) m)))

end ShrincsGolfCandidate.Sparse2928.Numeric.Fast
