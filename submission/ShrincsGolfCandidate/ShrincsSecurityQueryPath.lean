import ShrincsGolfCandidate.ShrincsRawOracleCorrectness
import ShrincsGolfCandidate.ShrincsMachine
/-! The exact raw query coordinates along the execution selected by one fixed answer function. -/
namespace ShrincsGolfCandidate.ShrincsSecurityQueryPath
open ShrincsGolf OracleComp OracleSpec
variable {ι α β : Type} {spec : OracleSpec ι}

def path (h : QueryImpl spec Id) (p : OracleComp spec α) : List ι :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

theorem bind_path (h : QueryImpl spec Id) (p : OracleComp spec α) (k : α → OracleComp spec β) :
    path h (p >>= k) = path h p ++ path h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure v => simp [path]
  | query_bind q f ih =>
    rw [bind_assoc,evalWithAnswerFn_bind]
    change q :: path h (f (h q) >>= k) = (q :: path h (f (h q))) ++ _
    rw [ih]; rfl

theorem map_path (h : QueryImpl spec Id) (f : α → β) (p : OracleComp spec α) : path h (f <$> p) = path h p := by
  rw [map_eq_pure_bind,bind_path]; simp [path]

theorem query_path (h : QueryImpl spec Id) (q : ι) : path h (query (spec:=spec) q : OracleComp spec _) = [q] := rfl

theorem ofFn_mem (h : QueryImpl spec Id) {n : Nat} (f : Fin n → OracleComp spec α) (i : Fin n) {q : ι}
    (hm : q ∈ path h (f i)) : q ∈ path h (Vector.ofFnM f) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ,bind_path]
    by_cases last : i.val=n
    · have eq : i=Fin.last n := Fin.ext last
      subst i
      apply List.mem_append_right
      rw [bind_path]; exact List.mem_append_left _ hm
    · exact List.mem_append_left _ (ih (fun k => f k.castSucc) ⟨i.val,by omega⟩ hm)

theorem lower_path (hash : Hash) (p : OracleComp ShrincsRawOracle.TypedSpec α) :
    path hash (ShrincsRawOracle.lower p) = (path (ShrincsRawOracle.answers hash) p).map ShrincsRawOracle.request := by
  induction p using OracleComp.inductionOn with
  | pure v => simp [ShrincsRawOracle.lower,path,simulateQ_pure]
  | query_bind q k ih =>
    change path hash (simulateQ ShrincsRawOracle.handler ((query (spec:=ShrincsRawOracle.TypedSpec) q : OracleComp _ _) >>= k)) = _
    rw [simulateQ_bind,simulateQ_HasQuery_query,bind_path]
    have hs : path hash (ShrincsRawOracle.handler q) = [ShrincsRawOracle.request q] := map_path _ _ _
    rw [hs]
    exact congrArg (List.cons (ShrincsRawOracle.request q)) (ih (ShrincsRawOracle.answers hash q))

def VerifiedQuery (hash : Hash) (m : Message) (pk : PublicKey) (sig : Bytes 5776) (q : Query) : Prop :=
  q ∈ path hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pk sig)
end ShrincsGolfCandidate.ShrincsSecurityQueryPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityQueryPath.lower_path
