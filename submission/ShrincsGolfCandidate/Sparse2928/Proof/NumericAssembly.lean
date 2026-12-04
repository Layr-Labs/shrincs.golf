import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

theorem upto_zero {p : Nat→Prop} : ∀i<0,p i := by omega
theorem upto_next {n : Nat} {p : Nat→Prop} (prev : ∀i<n,p i) (last : p n) : ∀i<n+1,p i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (show i≤n by omega) with h|h
  · exact prev i h
  · simpa [h] using last

structure ParamsOK (u : Nat) (p a : Vec) (e : Nat) (r c : Mat) : Prop where
  weights : ∀ z≤u,WeightOK 16 z (p.getD z 0)=true
  initial : ∀ z≤u,WeightOK 4 z (a.getD z 0)=true
  term : ∀ z≤u,TermOK z e=true
  kernel : ∀z≤u,∀i≤z,kernelOK z i p (r.getD z #[]) (c.getD z #[])=true

theorem ParamsOK.down {u q : Nat} {p a : Vec} {e : Nat} {r c : Mat}
    (h : ParamsOK u p a e r c) (hq : q≤u) :
    ParamsOK q p a e r c :=
  ⟨fun _ hz=>h.weights _ (hz.trans hq),fun _ hz=>h.initial _ (hz.trans hq),
   fun _ hz=>h.term _ (hz.trans hq),fun _ hz=>h.kernel _ (hz.trans hq)⟩

theorem sum_up (u : Nat) {p : Nat→Prop} (hs : ∀i<u+1,p i) : ∀i≤u,p i :=
  fun i hi=>hs i (by omega)

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
