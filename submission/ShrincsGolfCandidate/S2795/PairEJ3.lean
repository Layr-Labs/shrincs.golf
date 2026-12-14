import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Two owners, round 0 (`PairEJ3.lean`) -/
/-! Two owners of one group, round 0 -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 4000000
clit WXa := wL 0 1024 1434 1024
theorem WXa_eq : WXa = wL 0 1024 1434 1024 := by decide +kernel
clit tX15 := exJ 8 B560 PI R01 WXa 15
-- Check each outer row in a fresh kernel reduction.
private theorem rows_eq {f : ℕ → List (List (List ℕ))} {xs : T4} (len : xs.length = 8)
    (h : ∀ i < 8, e3 (f i) (get [] xs i) = true) : tab 8 f = xs := by
  rw [tab, mp_eq]
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have he := e3_eq _ _ (h i (by simpa [len] using hj))
  rw [get_eq] at he
  simpa [hj, List.getElem_range] using he

set_option maxHeartbeats 16000000 in
theorem tX15_eq : exJ 8 B560 PI R01 (wL 0 1024 1434 1024) 15 = tX15 := by
  rw [← WXa_eq]
  unfold exJ
  rw [fL_eq, fL_eq, fL3_eq, fL3_eq, f4_eq]
  refine rows_eq (by decide +kernel) ?_
  intro i hi
  interval_cases i <;> decide +kernel
end P512G
