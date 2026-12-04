import ShrincsGolfCandidate.Sparse2928.Proof.NumericWire
import ShrincsGolfCandidate.Sparse2928.Proof.NumericDotReplay
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

def stride := 832
def base : Nat := 2^stride
def word (r i : Nat) := slice stride 256 r i
def atWidth (w n r : Nat) := r &&& mask stride w n
def allOne (n : Nat) := enc base n (fun _=>1)
def dotBand (t n w : Nat) (c : Nat→Nat) :=
  dot t (word w) (fun j=>atWidth 256 n (c j))+(unit-1)*allOne n

def BandCorrect (t n w : Nat) (c : Nat→Nat) (out : Nat) : Prop :=
  let x:=dotBand t n w c
  x=unit*atWidth 256 n out+atWidth 224 n x

theorem checked_band {t n w : Nat} (ht : t≤114) (c : Nat→Nat) (out : Nat)
    (h : BandCorrect t n w c out) : ∀ i<n,
    round (sum t (fun j=>word w j * word (c j) i)) = word out i := by
  let r:=dotBand t n w c
  have ec (u : Nat) : enc base n (word u)=atWidth 256 n u := read_mask _ _ _ _ (by decide)
  have er : enc base n (slice stride 224 r)=atWidth 224 n r := read_mask _ _ _ _ (by decide)
  have cap : t*(2^256*2^256)+unit≤base :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans (by decide)
  apply dot_replay (S:=unit) (W:=2^256) (F:=2^256) (Y:=2^256) (by decide) (by decide)
    (word w) (fun j=>word (c j)) (word out) (slice stride 224 r)
    (fun _ _=>(slice_lt ..).le) (fun _ _ _ _=>(slice_lt ..).le)
    (fun _ _=>(slice_lt ..).le) (fun _ _=>slice_lt ..) cap (by decide)
  simp only [ec,er]
  exact h

def matrix (q : Nat) (rows : Vec) : Mat :=
  tab (q+1) (fun z=>tab (z+1) (word (rows.getD z 0)))

theorem read_matrix (q : Nat) (rows : Vec) {z i : Nat} (hz : z≤q) (hi : i≤z) :
    read (matrix q rows) z i = word (rows.getD z 0) i := by
  have h1 : z < q+1:=by omega
  have h2 : i < z+1:=by omega
  simp [read,matrix,tab,Array.getD,h1,h2]

def DiagonalCorrect (q b : Nat) (rows : Vec) (diag : Nat) :=
  enc base (q-b+1) (fun j=>word (rows.getD (j+b) 0) j)=atWidth 256 (q-b+1) diag

theorem diagonal {q b : Nat} (rows : Vec) (d : Nat) (h : DiagonalCorrect q b rows d) :
    ∀j<q-b+1,word (rows.getD (j+b) 0) j = word d j := by
  have e:=read_mask stride 256 (q-b+1) d (by decide)
  apply inject (B:=base) (by decide) _ _ (h.trans e.symm)
  all_goals
    intro i hi
    exact (slice_lt ..).trans_le (by decide : 2^256≤base)

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.checked_band
