import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobalReplay
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

def termRaw (m : Nat) := round (sum (m+1) fun v=>bin 8 m v*localHi true m v)
def TermOK (m ends : Nat) := decide (termRaw m=word ends m)
def StartOK (z : Nat) (r e : Nat) := decide (atWidth 256 (z+1) r=atWidth 256 (z+1) e)

theorem start_correct (q : Nat) (s : Vec) (ends : Nat) (he : ∀m≤q,TermOK m ends=true)
    (hs : ∀z≤q, StartOK z (s.getD z 0) ends=true) :
    termRows (bins 8 q) q=matrix q s := by
  unfold termRows matrix
  apply tab_pair
  intro z hz
  apply tab_pair
  intro m hm
  have hze : z≤q := by omega
  have hme : m≤q := by omega
  have e : enc base (z+1) (word (s.getD z 0))=enc base (z+1) (word ends) := by
    exact (read_mask stride 256 (z+1) _ (by decide)).trans
      ((of_decide_eq_true (hs z hze)).trans (read_mask stride 256 (z+1) _ (by decide)).symm)
  have ee:=inject (by decide :0<base) (fun i _=>(slice_lt ..).trans_le (by decide : 2^256≤base))
    (fun i _=>(slice_lt ..).trans_le (by decide : 2^256≤base)) e m hm
  change word (s.getD z 0) m=word ends m at ee
  have te : termRaw m=word ends m:=of_decide_eq_true (he m hme)
  rw [ee,←te]
  unfold terminal termRaw
  congr 1
  apply list_sum_congr
  intro v _
  rw [read_bins_full _ _ _ _ hme]

def rootRaw (q : Nat) (p a out : Vec) := round2 (dot (q+1) (word (p.getD q 0))
  (fun z=>dot (z+1) (word (a.getD z 0)) (word (out.getD z 0))))

theorem root_correct {q : Nat} (p a out : Vec) (hp : ∀z≤q,WeightOK 16 z (p.getD z 0)=true)
    (ha : ∀z≤q,WeightOK 4 z (a.getD z 0)=true) :
    initial q (bins 16 q) (bins 4 q) (matrix q out)=rootRaw q p a out := by
  unfold initial rootRaw
  congr 1
  rw [dot_numeric]
  apply list_sum_congr
  intro z hz
  have hzs:=List.mem_range.mp hz
  have hz' : z≤q := by omega
  rw [dot_numeric]
  have factor (n c : Nat) (f : Nat→Nat) :
      sum n (fun j=>c*f j) = c * sum n f := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      simp only [sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
      rw [ih,Nat.mul_add]
  rw [←factor]
  apply list_sum_congr
  intro m hm
  have hms:=List.mem_range.mp hm
  rw [read_matrix _ _ hz' (by omega),weights_full p hp _ (by omega),weights_full a ha _ hz',Nat.mul_assoc]
end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.root_correct
