import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalCounts
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators
set_option maxRecDepth 12000

instance {s : GuardShape} (x y : Edge s) (j : Coordinate s) : Decidable (whole x y j) := by unfold whole;infer_instance
instance {s : GuardShape} (x y : Edge s) (j : Coordinate s) : Decidable (partialGuard x y j) := by unfold partialGuard;split <;> infer_instance

def diverge (s : GuardShape) (t l : Edge s) :=
  let x:=t.val ^^^ l.val
  if x=0 then s.depth+1 else s.depth-1-Nat.log2 x

class Divergence (s : GuardShape) where
  whole_iff : ∀ (t l : Edge s) (i : Coordinate s),whole t l i ↔ i.val=diverge s t l
  partial_iff : ∀ (t l : Edge s) (i : Coordinate s),partialGuard t l i ↔ i.val<diverge s t l
  other_lt : ∀(t : Edge s) (l : Other t),diverge s t l.val<s.depth
  depth_count : ∀(t : Edge s) (j : Fin s.depth),
    (Finset.univ.filter fun l : Other t=>diverge s t l.val=j.val).card=2^(s.depth-1-j.val)

instance : Divergence middleShape := by constructor <;> decide +kernel
instance : Divergence terminalShape := by constructor <;> decide +kernel

@[simp] theorem diverge_self (s : GuardShape) (t : Edge s) : diverge s t t=s.depth+1 := by simp [diverge]

def shapeMiss (s : GuardShape) (e : Coordinate s→Nat) (S : Finset (Coordinate s)) (d : Nat) : Nat :=
  if ∃ i∈S,i.val=d then 0 else Coeff.coeff s.weight (∏i,Coeff.geom (if i∈S ∧ i.val<d then e i else radix s i))

theorem countMiss_shape {s : GuardShape} [Divergence s] (t : OpenRow s) (l : Edge s) (S : Finset (Coordinate s)) :
    countMiss t l S=shapeMiss s t.word.val S (diverge s t.edge l) := by
  classical
  simp only [countMiss,shapeMiss,restrictedRadix,Divergence.whole_iff,Divergence.partial_iff]

def offDepth {s : GuardShape} [Divergence s] (t : Edge s) (l : Other t) : Fin s.depth :=
  ⟨diverge s t l.val,Divergence.other_lt t l⟩

theorem off_fiber {s : GuardShape} [Divergence s] (t : Edge s) (j : Fin s.depth) :
    (Finset.univ.filter fun l : Other t=>offDepth t l=j).card=2^(s.depth-1-j.val) := by
  simpa only [←Fin.val_inj,offDepth] using Divergence.depth_count t j

theorem off_sum {s : GuardShape} [Divergence s] (t : Edge s) (f : Nat→Nat) :
    (∑l:Other t,f (diverge s t l.val))=∑j:Fin s.depth,2^(s.depth-1-j.val)*f j.val := by
  rw [←Finset.sum_fiberwise_of_maps_to (g:=offDepth t) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  apply Finset.sum_congr rfl;intro j _
  have eq (l) (h : l∈Finset.univ.filter (fun l:Other t=>offDepth t l=j)) : f (diverge s t l.val)=f j.val :=
    congrArg f (congrArg Fin.val (Finset.mem_filter.mp h).2)
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,off_fiber];simp

theorem otherCount_shape {s : GuardShape} [Divergence s] (t : OpenRow s) (S : Finset (Coordinate s)) :
    otherCount t S= ∑j:Fin s.depth,2^(s.depth-1-j.val)*shapeMiss s t.word.val S j.val := by
  unfold otherCount;simp_rw [countMiss_shape];exact off_sum t.edge _

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.otherCount_shape
