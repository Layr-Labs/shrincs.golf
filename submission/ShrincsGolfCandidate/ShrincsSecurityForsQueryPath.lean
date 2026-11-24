import ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath
import ShrincsGolfCandidate.ShrincsSecurityClimbProgram
/-! Membership of each FORS compression, leaf, and traversed internal-node query in the effectful public verifier. -/
namespace ShrincsGolfCandidate.ShrincsSecurityForsQueryPath
open ShrincsGolf SLHDSA OracleComp OracleSpec ShrincsSecurityQueryPath ShrincsSecurityClimbQueries ShrincsForsSecurity
variable {p : Params}

private theorem ofFn_eval {ι α : Type} {spec : OracleSpec ι} {n : Nat} (ans : QueryImpl spec Id) (f : Fin n → OracleComp spec α) :
    evalWithAnswerFn ans (Vector.ofFnM f) = Vector.ofFn fun i => evalWithAnswerFn ans (f i) := by
  have h {k : Nat} (g : Fin k → OracleComp spec α) : simulateQ ans (Vector.ofFnM g) = Vector.ofFnM (fun i => simulateQ ans (g i)) := by
    induction k with
    | zero => simp [simulateQ_pure]
    | succ k ih => rw [Vector.ofFnM_succ,Vector.ofFnM_succ,simulateQ_bind,ih]; simp only [simulateQ_bind,simulateQ_pure]
  exact (h f).trans Vector.idRun_ofFnM

def component (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p prims.core) (i : Fin p.k) : OracleComp (publicHashSpec prims.core) prims.Y := do
  let x ← PublicHash.f prims.core pk (forsNodeAdrs a 0 (index md i)) s[i.val].sk
  PerfectMerkleTree.climbM (forsNodeHashM prims.core pk a) (index md i) x s[i.val].auth.toList

private theorem eval_component (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p prims.core) :
    evalWithAnswerFn (PublicHash.impl prims) (Vector.ofFnM (component prims pk a md s)) = recoveredRoots prims pk a md s := by
  rw [ofFn_eval]; apply congrArg Vector.ofFn; funext i
  simp only [component,evalWithAnswerFn,simulateQ_bind,PerfectMerkleTree.simulateQ_climbM]
  rfl

def localQuery (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p prims.core) (q : (publicHashSpec prims.core).Domain) : Prop :=
  q = .thash pk (prims.adrsToKey (forsPkAdrs a)) (recoveredRoots prims pk a md s).toList ∨
  (∃ i : Fin p.k, q = .thash pk (prims.adrsToKey (forsNodeAdrs a 0 (index md i))) [s[i.val].sk]) ∨
  ∃ i : Fin p.k, ∃ c ∈ ShrincsSecurityForsEndpoint.pathCalls prims pk a md s i, q = .thash pk (prims.adrsToKey (forsNodeAdrs a c.height c.index)) [c.left,c.right]

theorem fors_mem (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p prims.core)
    (q : (publicHashSpec prims.core).Domain) (hq : localQuery prims pk a md s q) : q ∈ path (PublicHash.impl prims) (forsPkFromSigM prims.core s md pk a : OracleComp _ _) := by
  change q ∈ path (PublicHash.impl prims) (Vector.ofFnM (component prims pk a md s) >>= fun roots => PublicHash.tl prims.core pk (forsPkAdrs a) roots.toList)
  rw [bind_path,eval_component]; rcases hq with rfl | ⟨i,rfl⟩ | ⟨i,c,hc,rfl⟩
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · apply List.mem_append_left; apply ofFn_mem (PublicHash.impl prims) _ i; rw [component,bind_path]; exact List.mem_append_left _ (List.mem_singleton_self _)
  · apply List.mem_append_left; apply ofFn_mem (PublicHash.impl prims) _ i; rw [component,bind_path]; apply List.mem_append_right
    apply ShrincsSecurityClimbProgram.reached _ _ _ _ _ c _ hc
    exact List.mem_singleton_self _
end ShrincsGolfCandidate.ShrincsSecurityForsQueryPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityForsQueryPath.fors_mem
