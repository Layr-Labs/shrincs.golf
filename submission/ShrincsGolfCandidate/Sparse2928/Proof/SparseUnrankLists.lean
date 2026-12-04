import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrank
namespace ShrincsGolfCandidate.Sparse2928.RankedWords
set_option maxRecDepth 160000
set_option maxHeartbeats 4000000

private abbrev left := (List.range 1190).map middleDigits
private abbrev right := (enumerate middleCaps 12).map List.ofFn
private theorem join (x y : List (List Nat)) (n : Nat) (h : x.take n=y.take n) (t : x.drop n=y.drop n) : x=y := by
  rw [←List.take_append_drop n x,←List.take_append_drop n y,h,t]
private theorem piece0 : (left |>.take 200)=(right |>.take 200) := by decide +kernel
private theorem piece1 : ((left.drop 200) |>.take 200)=((right.drop 200) |>.take 200) := by decide +kernel
private theorem piece2 : (((left.drop 200).drop 200) |>.take 200)=(((right.drop 200).drop 200) |>.take 200) := by decide +kernel
private theorem piece3 : ((((left.drop 200).drop 200).drop 200) |>.take 200)=((((right.drop 200).drop 200).drop 200) |>.take 200) := by decide +kernel
private theorem piece4 : (((((left.drop 200).drop 200).drop 200).drop 200) |>.take 200)=(((((right.drop 200).drop 200).drop 200).drop 200) |>.take 200) := by decide +kernel
private theorem piece5 : (((((left.drop 200).drop 200).drop 200).drop 200).drop 200)=(((((right.drop 200).drop 200).drop 200).drop 200).drop 200) := by decide +kernel
theorem middle_list : (List.range 1190).map middleDigits=(enumerate middleCaps 12).map List.ofFn := by
  apply join _ _ 200 piece0
  apply join _ _ 200 piece1
  apply join _ _ 200 piece2
  apply join _ _ 200 piece3
  apply join _ _ 200 piece4
  exact piece5
theorem terminal_list : (List.range 442).map terminalDigits=(enumerate terminalCaps 16).map List.ofFn := by decide +kernel

end ShrincsGolfCandidate.Sparse2928.RankedWords
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.middle_list
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.terminal_list
