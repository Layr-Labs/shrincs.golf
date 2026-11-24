import ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath
import ShrincsGolfCandidate.ShrincsSecurityClimbProgram
/-! Actual oracle queries on every WOTS recovery chain and its final compression. -/
namespace ShrincsGolfCandidate.ShrincsSecurityWotsQueryPath
open ShrincsGolf SLHDSA OracleComp OracleSpec ShrincsSecurityQueryPath
variable {p : Params}

theorem chain_mem (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (x : prims.Y) (first n k : Nat) (hk : k<n) :
    let q := PublicHashQuery.thash pk (prims.adrsToKey (adrs.setHashAddress (first+k))) [chain prims pk adrs x first k]
    q ∈ path (PublicHash.impl prims) (chainM prims.core pk adrs x first n : OracleComp (publicHashSpec prims.core) prims.Y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ path (PublicHash.impl prims) ((chainM prims.core pk adrs x first n : OracleComp (publicHashSpec prims.core) _) >>= _)
    rw [bind_path]; by_cases eq : k=n
    · subst k; apply List.mem_append_right
      change _ ∈ [PublicHashQuery.thash pk (prims.adrsToKey (adrs.setHashAddress (first+n))) [chain prims pk adrs x first n]]
      exact List.mem_singleton_self _
    · exact List.mem_append_left _ (ih (by omega))

def localQuery (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (s : WotsSig p prims.core) (m : prims.Y) (q : (publicHashSpec prims.core).Domain) : Prop :=
  q = .thash pk (prims.adrsToKey (wotsPkAdrs adrs)) (wotsPkFromSigTops prims s m pk adrs).toList ∨
    ∃ i : Fin p.len, ∃ j, chainStepsCore prims.core m i.val ≤ j ∧ j < p.w-1 ∧
      q = .thash pk (prims.adrsToKey ((wotsChainAdrs adrs i.val).setHashAddress j))
        [chain prims pk (wotsChainAdrs adrs i.val) s[i.val] (chainStepsCore prims.core m i.val) (j-chainStepsCore prims.core m i.val)]

theorem wots_mem (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (s : WotsSig p prims.core) (m : prims.Y) (q : (publicHashSpec prims.core).Domain)
    (hq : localQuery prims pk adrs s m q) : q ∈ path (PublicHash.impl prims) (wotsPkFromSigM prims.core s m pk adrs : OracleComp _ _) := by
  change q ∈ path _ ((wotsPkFromSigTopsM prims.core s m pk adrs : OracleComp (publicHashSpec prims.core) _) >>= _)
  rw [bind_path]; rcases hq with rfl | ⟨i,j,lo,hi,rfl⟩
  · apply List.mem_append_right
    exact List.mem_singleton_self _
  · apply List.mem_append_left
    apply ofFn_mem (PublicHash.impl prims) _ i
    let first := chainStepsCore prims.core m i.val
    have hj : j-first < p.w-1-first := by dsimp [first]; omega
    have hm := chain_mem prims pk (wotsChainAdrs adrs i.val) s[i.val] first (p.w-1-first) (j-first) hj
    rw [Nat.add_sub_of_le lo] at hm
    exact hm
end ShrincsGolfCandidate.ShrincsSecurityWotsQueryPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityWotsQueryPath.wots_mem
