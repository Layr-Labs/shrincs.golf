/-
COVER stream, K1 on EXT's concrete instance: the parser of `schemeOf frozen ...` (SPEC-B's `Gen.parseDigest`
and `Gen.unrankCodeword`, converted to `Cover.Codeword` by EXT's parameter `conv`) is SPEC-A's, provided `conv`
inverts SPEC-B's list form of a codeword (EXT's open item V2). With it, `covered_bridge` /
`freshCovered_bridge` apply to `schemeOf frozen hash sk conv octr`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Cover.Bridge
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecInstance
import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.Sec.Cover

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec hiding unrankCodeword Selection
open ShrincsGolfCandidate.BigRung.Sec.Extract (Shape Scheme)
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge (schemeOf shapeOf)

theorem shapeOf_frozen_kt : (shapeOf frozen).kt = FOREST_TREES := rfl

theorem shapeOf_frozen_a : (shapeOf frozen).a = FOREST_HEIGHT := rfl

/-- **The concrete parser is SPEC-A's**, given V2 for `conv`. -/
theorem frozenSelect_schemeOf (hash : Hash) (sk : SecretKey)
    (conv : List GroupW → Cover.Codeword frozen.child) (octr : ℕ → ℕ → ℕ)
    (hconv : ∀ c : Cover.Codeword child, conv (List.ofFn fun g => groupWOf (c.1 g)) = c) :
    FrozenSelect shapeOf_frozen_kt (schemeOf frozen hash sk conv octr) := by
  intro d
  show (frozen.parseDigest d).map _ = _
  rw [parseDigest_bridge]
  by_cases h : Admissible d
  · rw [if_pos h, dif_pos h, Option.map_some]
    congr 1
    simp only [selOfDigest]
    congr 1
    · funext t
      simp [List.getD_eq_getElem?_getD]
      rw [dif_pos (show (t : ℕ) < FOREST_TREES from t.isLt)]
      rfl
    · funext t
      have ht : (List.ofFn (digestRank d)).getD t.val 0 = digestRank d t := by
        simp [List.getD_eq_getElem?_getD]
        rw [dif_pos (show (t : ℕ) < FOREST_TREES from t.isLt)]
        rfl
      rw [ht, unrankCodeword_bridge _ (h.2 t), hconv]
      rfl
  · rw [if_neg h, dif_neg h, Option.map_none]
    rfl

end ShrincsGolfCandidate.BigRung.Sec.Cover

#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.frozenSelect_schemeOf
