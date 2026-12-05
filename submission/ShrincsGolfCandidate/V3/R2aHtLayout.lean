import ShrincsGolfCandidate.R2a.Digits

namespace ShrincsGolfCandidate.V3.R2aHtLayout

open ShrincsGolfCandidate.R2a.Digits

def htSigOffR2a : Fin 4 → Nat
  | ⟨0, _⟩ => 960
  | ⟨1, _⟩ => 1424
  | ⟨2, _⟩ => 1936
  | ⟨3, _⟩ => 2400

abbrev htSignatureBaseR2a (l : Fin 4) : Nat := 128 + htSigOffR2a l

theorem htSignatureBaseR2a_bounds (l : Fin 4) :
    htSignatureBaseR2a l % 8 = 0 ∧ 16 ≤ htSignatureBaseR2a l ∧
      128 ≤ htSignatureBaseR2a l ∧ htSignatureBaseR2a l + 16 * (htL l + htH l) ≤ 0xbe0 := by
  fin_cases l <;> decide

end ShrincsGolfCandidate.V3.R2aHtLayout
