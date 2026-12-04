import ShrincsGolfCandidate.Sparse2928.Proof.NumericDP
namespace ShrincsGolfCandidate.Sparse2928.Numeric

theorem tab_next {α : Type} (f : Nat → α) (n : Nat) :
    tab (n+1) f = (tab n f).push (f n) := by
  apply Array.toList_inj.mp
  simp [tab, List.range_succ]

theorem tab_join {α : Type} (f : Nat → α) (n : Nat) {a : Array α} {x : α}
    (prev : tab n f = a) (last : f n = x) :
    tab (n+1) f = a.push x := by rw [tab_next, prev, last]

theorem tab_pair {α : Type} {f g : Nat → α} (n : Nat) (h : ∀ i < n, f i = g i) :
    tab n f = tab n g := by
  unfold tab
  congr 1
  apply List.map_congr_left
  simpa using h

end ShrincsGolfCandidate.Sparse2928.Numeric
