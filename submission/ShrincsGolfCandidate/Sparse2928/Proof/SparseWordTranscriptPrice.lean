import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordFirstVisit

namespace ShrincsGolfCandidate.Sparse2928.WordSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests
open scoped ENNReal
set_option maxHeartbeats 400000
set_option maxRecDepth 7000
attribute [local instance] Classical.propDecidable

noncomputable def rate (q : Query) : ENNReal := if _root_.Sparse2928.tag q=4 then V3.BlindCore.risk else 0
noncomputable def hazard {α : Type} (sk : SecretKey) (p : OracleComp World α) (h : Hash) (q : Query) : ENNReal :=
  if UpperSecurity.WordThreat h sk q then visit h p q else 0

noncomputable def eager (E : Finset Query) (w : E→BitVec 256) : Hash := V3.SecTransfer.extend E ∅ w

/-- A canonical word selected by an adaptive first-success search may use q itself.
The erased-cell theorem controls that dependence, while first-visit invariance
separates it from the transcript's decision to reach q. -/
theorem one_price {α : Type} (E : Finset Query) (sk : SecretKey) (p : OracleComp World α) (q : E) :
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>hazard sk p (eager E w) q.val) ≤
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>visit (eager E w) p q.val * rate q.val) := by
  classical
  rw [mean_repaint q]
  apply expectedValue_mono;intro w
  let h:=eager E w
  have changeCell (v : BitVec 256) : hazard sk p (eager E (Function.update w q v)) q.val=
      (if UpperSecurity.WordThreat (Function.update h q.val v) sk q.val then (1:ENNReal) else 0) * visit h p q.val := by
    unfold hazard eager
    rw [eager_update]
    change (if UpperSecurity.WordThreat (Function.update h q.val v) sk q.val then visit (Function.update h q.val v) p q.val else 0)=_
    rw [unchanged_first_visit]
    split <;> simp
  simp_rw [changeCell]
  rw [expectedValue_mul_const,expectedValue_ite_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (UpperSecurity.word_threat_price h sk q.val) zero_le

theorem visit_hazard {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp World α) (q : Query) :
    Pr[fun z=>q∈z.2 ∧ UpperSecurity.WordThreat h sk q | trace h p]=hazard sk p h q := by
  by_cases hit:UpperSecurity.WordThreat h sk q <;> simp only [hazard,hit,if_true,if_false,and_true,and_false,visit] <;> simp

theorem bill_one {α : Type} (h : Hash) (p : OracleComp World α) (q : Query) :
    visit h p q * rate q =
    expectedValue (trace h p) (fun z=>if q∈z.2 then rate q else 0) := by
  unfold visit
  rw [←expectedValue_ite_one (trace h p) (fun z=>q∈z.2),←expectedValue_mul_const]
  apply congrArg (expectedValue _);funext z
  split <;> simp

noncomputable def eagerTrace {α : Type} (E : Finset Query) (p : OracleComp World α) :
    ProbComp (Hash×(α×List Query)) := do
  let w←$ᵗ (E→BitVec 256)
  let h:=eager E w
  (fun z=>(h,z)) <$> trace h p

/-- An adaptive transcript pays once for each *distinct* queried input. This holds
before any query-count simplification and allows arbitrary independent private coin draws. -/
theorem distinct_price {α : Type} (E : Finset Query) (sk : SecretKey) (p : OracleComp World α) :
    Pr[fun z=>∃q:E,q.val∈z.2.2 ∧ UpperSecurity.WordThreat z.1 sk q.val | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>∑q:E,if q.val∈z.2.2 then rate q.val else 0) := by
  classical
  let table:=($ᵗ (E→BitVec 256))
  have per (w : E→BitVec 256) (h : Hash) :
      Pr[fun z=>∃q:E,q.val∈z.2 ∧ UpperSecurity.WordThreat h sk q.val | trace h p] ≤ ∑q:E,hazard sk p h q.val := by
    simpa only [Finset.mem_univ,true_and,visit_hazard] using probEvent_exists_finset_le_sum (Finset.univ:Finset E)
      (trace h p) (fun q z=>q.val∈z.2 ∧ UpperSecurity.WordThreat h sk q.val)
  simp only [eagerTrace,probEvent_bind_eq_expectedValue,probEvent_map,Function.comp_def,expectedValue_bind,expectedValue_map]
  refine (expectedValue_mono table (fun w=>per w (eager E w))).trans ?_
  rw [expectedValue_finsetSum]
  refine (Finset.sum_le_sum (fun q _=>one_price E sk p q)).trans_eq ?_
  simp_rw [bill_one]
  rw [←expectedValue_finsetSum]
  apply congrArg (expectedValue table);funext w
  exact (expectedValue_finsetSum _ _ _).symm

end ShrincsGolfCandidate.Sparse2928.WordSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.one_price
#print axioms ShrincsGolfCandidate.Sparse2928.WordSecurity.distinct_price
