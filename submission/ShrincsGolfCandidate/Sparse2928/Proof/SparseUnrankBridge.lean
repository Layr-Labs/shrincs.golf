import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrankLists
namespace ShrincsGolfCandidate.Sparse2928.RankedWords
set_option maxRecDepth 5000

theorem middle_unrank (r : Fin 1190) : middleDigits r.val=List.ofFn (middle r).val := by
  have l : r.val < (List.range 1190).length := by simpa using r.isLt
  have k : r.val < (enumerate middleCaps 12).length := by rw [middleCount];exact r.isLt
  have h := congrArg (fun xs : List (List Nat)=>xs[r.val]?) middle_list
  simp only [List.getElem?_map,List.getElem?_eq_getElem l,List.getElem?_eq_getElem k,List.getElem_range,
    Option.map_some,Option.some.injEq] at h
  exact h

theorem terminal_unrank (r : Fin 442) : terminalDigits r.val=List.ofFn (terminal r).val := by
  have l : r.val < (List.range 442).length := by simpa using r.isLt
  have k : r.val < (enumerate terminalCaps 16).length := by rw [terminalCount];exact r.isLt
  have h := congrArg (fun xs : List (List Nat)=>xs[r.val]?) terminal_list
  simp only [List.getElem?_map,List.getElem?_eq_getElem l,List.getElem?_eq_getElem k,List.getElem_range,
    Option.map_some,Option.some.injEq] at h
  exact h

end ShrincsGolfCandidate.Sparse2928.RankedWords
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.middle_unrank
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.terminal_unrank
