import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordTranscriptPrice

namespace ShrincsGolfCandidate.Sparse2928.WordSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests
open scoped ENNReal
set_option maxHeartbeats 410000
set_option maxRecDepth 7500
attribute [local instance] Classical.propDecidable

noncomputable def prefixVisit {α : Type} (h : Hash) (p : OracleComp World α) (n : Nat) (q : Query) : ENNReal :=
  Pr[fun z=>q∈z.2.take n | trace h p]

theorem unchanged_prefix {α : Type} (h : Hash) (p : OracleComp World α) (q : Query) (v : BitVec 256) (n : Nat) :
    prefixVisit (Function.update h q v) p n q=prefixVisit h p n q := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a=>rfl
  | query_bind next f ih=>
    rcases next with coin|read
    · simp only [prefixVisit,trace,construct_query_bind,V3.SecTransfer.fixed,probEvent_bind_eq_expectedValue,probEvent_map]
      apply congrArg (expectedValue _);funext x;exact ih x n
    · cases n with
      | zero=>simp [prefixVisit]
      | succ n=>
        simp only [prefixVisit,trace,construct_query_bind,V3.SecTransfer.fixed,pure_bind,probEvent_map,Function.comp_def,
            prepend,List.take_succ_cons]
        by_cases eq:q=read
        · subst read;simp
        · simp only [List.mem_cons,eq,false_or,Function.update_of_ne (Ne.symm eq)]
          exact ih (h read) n

noncomputable def flagged {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp World α) (n : Nat) (q : Query) : ENNReal :=
  if UpperSecurity.WordThreat h sk q then prefixVisit h p n q else 0

theorem prefix_one {α : Type} (E : Finset Query) (sk : SecretKey) (p : OracleComp World α) (n : Nat) (q : E) :
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>flagged (eager E w) sk p n q.val) ≤
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>prefixVisit (eager E w) p n q.val * rate q.val) := by
  classical
  rw [mean_repaint q];apply expectedValue_mono;intro w
  let h:=eager E w
  have changed (v : BitVec 256) : flagged (eager E (Function.update w q v)) sk p n q.val=
      (if UpperSecurity.WordThreat (Function.update h q.val v) sk q.val then (1:ENNReal) else 0)*prefixVisit h p n q.val := by
    unfold flagged eager;rw [eager_update]
    change (if UpperSecurity.WordThreat (Function.update h q.val v) sk q.val then prefixVisit (Function.update h q.val v) p n q.val else 0)=_
    rw [unchanged_prefix]
    split <;> simp
  simp_rw [changed]
  rw [expectedValue_mul_const,expectedValue_ite_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (UpperSecurity.word_threat_price h sk q.val) zero_le

private theorem prefix_flagged {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp World α) (n : Nat) (q : Query) :
    Pr[fun z=>q∈z.2.take n ∧ UpperSecurity.WordThreat h sk q | trace h p]=flagged h sk p n q := by
  by_cases hit:UpperSecurity.WordThreat h sk q <;> simp [flagged,hit,prefixVisit]

private theorem bill_prefix {α : Type} (h : Hash) (p : OracleComp World α) (n : Nat) (q : Query) :
    prefixVisit h p n q*rate q=expectedValue (trace h p) (fun z=>if q∈z.2.take n then rate q else 0) := by
  unfold prefixVisit
  rw [←expectedValue_ite_one (trace h p) (fun z=>q∈z.2.take n),←expectedValue_mul_const]
  apply congrArg (expectedValue _);funext z
  split <;> simp

theorem distinct_prefix {α : Type} (E : Finset Query) (sk : SecretKey) (p : OracleComp World α) (n : Nat) :
    Pr[fun z=>∃q:E,q.val∈z.2.2.take n ∧ UpperSecurity.WordThreat z.1 sk q.val | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>∑q:E,if q.val∈z.2.2.take n then rate q.val else 0) := by
  classical
  let table:=($ᵗ (E→BitVec 256))
  have per (h : Hash) :
      Pr[fun z=>∃q:E,q.val∈z.2.take n ∧ UpperSecurity.WordThreat h sk q.val | trace h p] ≤ ∑q:E,flagged h sk p n q.val := by
    simpa only [Finset.mem_univ,true_and,prefix_flagged] using probEvent_exists_finset_le_sum (Finset.univ:Finset E)
      (trace h p) (fun q z=>q.val∈z.2.take n ∧ UpperSecurity.WordThreat h sk q.val)
  simp only [eagerTrace,probEvent_bind_eq_expectedValue,probEvent_map,Function.comp_def,expectedValue_bind,expectedValue_map]
  refine (expectedValue_mono table (fun w=>per (eager E w))).trans ?_
  rw [expectedValue_finsetSum]
  refine (Finset.sum_le_sum (fun q _=>prefix_one E sk p n q)).trans_eq ?_
  simp_rw [bill_prefix];rw [←expectedValue_finsetSum]
  apply congrArg (expectedValue table);funext w;exact (expectedValue_finsetSum _ _ _).symm

end ShrincsGolfCandidate.Sparse2928.WordSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.distinct_prefix
