import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerWidth
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open UpperSecurity (fullLabel fieldWide fields_step)
set_option maxHeartbeats 800000
set_option maxRecDepth 7500
variable {I : Type}

theorem row_depth (r : RowRef) : 3≤r.shape.depth ∧ r.shape.depth≤4 := by cases r <;> decide +revert

/-- Coordinate at an arbitrary genuine forward chain position. At zero, an intermediate
guard is the child subtree below that edge. Only the last guard has a keyed seed. -/
def chainAt (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Nat) : Site :=
  if k=0 then
    if j.val=r.shape.depth then .seed r.number t i
    else if j.val+1=r.shape.depth then .mix r.number t i
    else .localTree r.number t i ⟨(j.val+1)%4,Nat.mod_lt _ (by decide)⟩
  else .step r.number t i ⟨j.val%5,Nat.mod_lt _ (by decide)⟩ ⟨(k-1)%12,Nat.mod_lt _ (by decide)⟩

theorem chain_known (prior : I→SampleTape.Fields) (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape)
    (k : Nat) (hk : k≤r.shape.caps j) :
    Visible prior (chainAt r t i j k) ↔ ChainVisible prior r t i.val j.val k := by
  have cap:=shape_bounds r j
  have depth:=row_depth r
  have jmax:j.val≤r.shape.depth:=by have:=j.isLt;omega
  by_cases zero:k=0
  · subst k
    by_cases terminal:j.val=r.shape.depth
    · simp only [chainAt,if_true,if_pos terminal,Visible,RowRef.restore,terminal]
    · by_cases bottom:j.val+1=r.shape.depth
      · simp only [chainAt,if_true,if_neg terminal,if_pos bottom,Visible,RowRef.restore,
          show r.shape.depth-1=j.val by omega]
      · have small:j.val+1<4:=by omega
        simp only [chainAt,if_true,if_neg terminal,if_neg bottom,Visible,RowRef.restore,Nat.mod_eq_of_lt small,
          show j.val+1≠0 by omega,if_false,Nat.add_one_sub_one]
  · simp only [chainAt,if_neg zero,Visible,RowRef.restore,Nat.mod_eq_of_lt cap.1,
      Nat.mod_eq_of_lt (show k-1<12 by omega),show k-1+1=k by omega]

def stepFrame (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Fin 12) (x : Node129) : Frame Site :=
  ⟨.step r.number t i ⟨j.val%5,Nat.mod_lt _ (by decide)⟩ k,[(chainAt r t i j k,fullLabel x)]⟩

theorem step_ready (seen : V3.BlindCore.Record Site) (r : RowRef) (t : Word) (i : Fin 16)
    (j : Coordinate r.shape) (k : Fin 12) (x : Node129) :
    BindingReady (Frames.stepRequest 3 r.number i j k t x) seen (stepFrame r t i j k x) := by
  have hj:=(shape_bounds r j).1
  have h:=fields_step 3 r.number i j k t x (by decide) (by omega) (by omega) (by omega) (by omega)
  apply BindingReady.of_wide (actual_width _ _ _ h rfl)
  intro p m
  change p∈[_] at m
  obtain rfl:=List.mem_singleton.mp m
  exact ⟨_,rfl⟩

theorem step_closed (prior : I→SampleTape.Fields) (r : RowRef) (t : Word) (i : Fin 16)
    (j : Coordinate r.shape) (k : Fin 12) (x : Node129) (before : k.val<r.shape.caps j)
    (known : ∀p∈(stepFrame r t i j k x).inputs,Visible prior p.1) :
    Visible prior (stepFrame r t i j k x).site := by
  have start := (chain_known prior r t i j k (by omega)).mp (known _ (List.mem_singleton_self _))
  change ChainVisible prior (RowRef.fromNumber r.number) t i.val (j.val%5) (k.val+1)
  rw [RowRef.restore,Nat.mod_eq_of_lt (shape_bounds r j).1]
  exact visible_forward _ _ _ _ _ _ _ start (by omega)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.chain_known
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.step_ready
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.step_closed
