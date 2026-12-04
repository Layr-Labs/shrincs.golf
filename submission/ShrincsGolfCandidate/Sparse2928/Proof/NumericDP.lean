import ShrincsGolfCandidate.Sparse2928.Proof.NumericLocal
namespace ShrincsGolfCandidate.Sparse2928.Numeric

/-- The numerator of the ordinary binomial coefficient, iterated without a Pascal tree. -/
def chooseFast (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseFast n k * (n-k)/(k+1)

def bin (d n k : Nat) := if n<k then 0 else ceilDiv (unit*chooseFast n k*(d-1)^(n-k)) (d^n)

abbrev Vec := Array Nat
abbrev Mat := Array Vec
abbrev Tensor := Array Mat

def tab {α : Type} (n : Nat) (f : Nat→α) : Array α := ((List.range n).map f).toArray

def sum (n : Nat) (f : Nat→Nat) := (List.range n).foldl (fun t i=>t+f i) 0

def read (a : Mat) (i j : Nat) := (a.getD i #[]).getD j 0

def bins (d q : Nat) : Mat := tab (q+1) (fun i=>tab (i+1) (bin d i))

def kernelCell (p : Mat) (z m j : Nat) := round2 (sum (m+1) (fun v=>
  if v≤j then read p m v * localHi false m v * read p (z-m) (j-v) else 0))

def kernels (p : Mat) (q : Nat) : Tensor := tab (q+1) fun z=>tab (z+1) fun m=>tab (z+1) (kernelCell p z m)

def terminal (p : Mat) (m : Nat) := round (sum (m+1) (fun v=>read p m v * localHi true m v))

def termRows (p : Mat) (q : Nat) : Mat := tab (q+1) (fun z=>tab (z+1) (terminal p))

def step (q : Nat) (p : Mat) (k : Tensor) (old : Mat) : Mat :=
  tab (q+1) fun z =>
    let tmp:=tab (z+1) fun j=>round (sum (q-z+1) (fun b=>read p (q-z) b * read old (j+b) j))
    tab (z+1) fun m=>round (sum (z+1) (fun j=>read (k.getD z #[]) m j * tmp.getD j 0))

def iterate (q : Nat) (p : Mat) (k : Tensor) : Nat → Mat → Mat
  | 0, old => old
  | n+1, old => iterate q p k n (step q p k old)

def initial (q : Nat) (p a : Mat) (v : Mat) : Nat := round2
  (sum (q+1) (fun z=>sum (z+1) (fun m=>read p q z*read a z m*read v z m)))

def inside (q : Nat) : Nat :=
  let p:=bins 16 q;let k:=kernels p q
  initial q p (bins 4 q) (iterate q p k 10 (termRows (bins 8 q) q))

def initMass : Nat := Nat.iterate (fun x=>round (x*x)) 40 (ceilDiv (unit*(2^36-1)) (2^36))
def mass : Nat → Nat
  | 0 => initMass
  | q+1 => ceilDiv (mass q*(2^40-q)) ((q+1)*(2^36-1))

def add (q : Nat) := round (mass q*inside q)
def total := sum 114 add
def tail := 2 * ceilDiv (mass 113*(2^40-113)) (114*(2^36-1))
end ShrincsGolfCandidate.Sparse2928.Numeric
