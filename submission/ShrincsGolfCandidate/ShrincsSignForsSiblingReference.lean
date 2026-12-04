import ShrincsGolfCandidate.ShrincsSignForsSiblingArguments
import ShrincsGolfCandidate.ShrincsSignForsTreeRefinement
/-! The reference FORS signature selects the addressed sibling node at each level. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingReference
open ShrincsGolfCandidate.ShrincsSignForsSiblingArguments (siblingIndex)
theorem auth_get {Y : Type} (leafFn : Nat → Y) (hashFn : Nat → Nat → Y → Y → Y)
    (selected height k : Nat) (hk : k < height) :
    (PerfectMerkleTree.intrinsicAuthPath leafFn hashFn selected height)[k] =
      PerfectMerkleTree.merkleRoot leafFn hashFn k (siblingIndex selected k) := by
  induction height with
  | zero => omega
  | succ h ih =>
    rw [PerfectMerkleTree.intrinsicAuthPath]
    by_cases hlt : k < h
    · rw [Vector.getElem_push_lt hlt]; exact ih hlt
    · have he : k = h := by omega
      subst k
      rw [Vector.getElem_push_eq]
      rfl

def globalIndex (md : List SLHDSA.Byte) (j : Fin 10) : Nat :=
  j.val * 2^ShrincsSha2.params.a + SLHDSA.forsIdx ShrincsSha2.params md j.val

theorem global_bound (md : List SLHDSA.Byte) (j : Fin 10) : globalIndex md j < 2^17 := by
  have hidx := SLHDSA.forsIdx_lt ShrincsSha2.params md j.val
  change SLHDSA.forsIdx ShrincsSha2.params md j.val < 8192 at hidx
  have hj := j.isLt
  change j.val*8192+SLHDSA.forsIdx ShrincsSha2.params md j.val < 131072
  omega

end ShrincsGolfCandidate.ShrincsSignForsSiblingReference
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingReference.auth_get
