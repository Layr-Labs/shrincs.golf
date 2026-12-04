import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSecret
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWordBudget
namespace ShrincsGolfCandidate.Sparse2928.JointWord
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests WordSecurity JointSecurity
open scoped ENNReal
set_option maxHeartbeats 320000
set_option maxRecDepth 6500
attribute [local instance] Classical.propDecidable
noncomputable def flaggedThrough {α : Type} (h : Hash) (test : Hash→Query→Prop) (p : OracleComp World α) (n : Nat) (q : Query) : ENNReal :=
  if test h q then prefixVisit h p n q else 0

theorem through_one {α : Type} (E : Finset Query) (test : Hash→Query→Prop) (priced : ∀h q,Pr[fun v : BitVec 256=>test (Function.update h q v) q | $ᵗ BitVec 256]≤rate q) (p : OracleComp World α) (n : Nat) (q : E) :
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>flaggedThrough (eager E w) test p n q.val) ≤
    expectedValue ($ᵗ (E→BitVec 256)) (fun w=>prefixVisit (eager E w) p n q.val * rate q.val) := by
  classical
  rw [mean_repaint q];apply expectedValue_mono;intro w
  let h:=eager E w
  have changed (v : BitVec 256) : flaggedThrough (eager E (Function.update w q v)) test p n q.val=
      (if test (Function.update h q.val v) q.val then (1:ENNReal) else 0)*prefixVisit h p n q.val := by
    unfold flaggedThrough eager;rw [eager_update]
    change (if test (Function.update h q.val v) q.val then prefixVisit (Function.update h q.val v) p n q.val else 0)=_
    rw [unchanged_prefix]
    split <;> simp
  simp_rw [changed]
  rw [expectedValue_mul_const,expectedValue_ite_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (priced h q.val) zero_le

private theorem prefix_flaggedThrough {α : Type} (h : Hash) (test : Hash→Query→Prop) (p : OracleComp World α) (n : Nat) (q : Query) :
    Pr[fun z=>q∈z.2.take n ∧ test h q | trace h p]=flaggedThrough h test p n q := by
  by_cases hit:test h q <;> simp [flaggedThrough,hit,prefixVisit]

private theorem bill_prefix {α : Type} (h : Hash) (p : OracleComp World α) (n : Nat) (q : Query) :
    prefixVisit h p n q*rate q=expectedValue (trace h p) (fun z=>if q∈z.2.take n then rate q else 0) := by
  unfold prefixVisit
  rw [←expectedValue_ite_one (trace h p) (fun z=>q∈z.2.take n),←expectedValue_mul_const]
  apply congrArg (expectedValue _);funext z
  split <;> simp

theorem distinct_through {α : Type} (E : Finset Query) (test : Hash→Query→Prop) (priced : ∀h q,Pr[fun v : BitVec 256=>test (Function.update h q v) q | $ᵗ BitVec 256]≤rate q) (p : OracleComp World α) (n : Nat) :
    Pr[fun z=>∃q:E,q.val∈z.2.2.take n ∧ test z.1 q.val | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>∑q:E,if q.val∈z.2.2.take n then rate q.val else 0) := by
  classical
  let table:=($ᵗ (E→BitVec 256))
  have per (h : Hash) :
      Pr[fun z=>∃q:E,q.val∈z.2.take n ∧ test h q.val | trace h p] ≤ ∑q:E,flaggedThrough h test p n q.val := by
    simpa only [Finset.mem_univ,true_and,prefix_flaggedThrough] using probEvent_exists_finset_le_sum (Finset.univ:Finset E)
      (trace h p) (fun q z=>q.val∈z.2.take n ∧ test h q.val)
  simp only [eagerTrace,probEvent_bind_eq_expectedValue,probEvent_map,Function.comp_def,expectedValue_bind,expectedValue_map]
  refine (expectedValue_mono table (fun w=>per (eager E w))).trans ?_
  rw [expectedValue_finsetSum]
  refine (Finset.sum_le_sum (fun q _=>through_one E test priced p n q)).trans_eq ?_
  simp_rw [bill_prefix];rw [←expectedValue_finsetSum]
  apply congrArg (expectedValue table);funext w;exact (expectedValue_finsetSum _ _ _).symm


theorem transformed_price (T : Hash→Hash)
    (honors : ∀ (h : Hash) (q : Query) (v : BitVec 256),_root_.Sparse2928.tag q=4→T (Function.update h q v)=Function.update (T h) q v)
    (sk : SecretKey) (h : Hash) (q : Query) :
    Pr[fun v : BitVec 256=>UpperSecurity.WordThreat (T (Function.update h q v)) sk q | $ᵗ BitVec 256]≤rate q := by
  by_cases use:_root_.Sparse2928.tag q=4
  · simp_rw [fun v=>honors h q v use]
    exact UpperSecurity.word_threat_price (T h) sk q
  · apply (le_of_eq (probEvent_eq_zero_iff.mpr ?_)).trans zero_le
    rintro v _ ⟨l,t,i,c,x,_,_,eq,_⟩
    exact use (eq ▸ (_root_.Sparse2928.word_domain l i c t x).1)

theorem ordinary_honors (sk : SecretKey) (l : LowerWords) (u : UpperWords) (dig h : Hash)
    (q : Query) (v : BitVec 256) (tag : _root_.Sparse2928.tag q=4) :
    splitHash sk (hybrid (Frames.seed sk) l u (Function.update h q v)) dig=
      Function.update (splitHash sk (hybrid (Frames.seed sk) l u h) dig) q v := by
  classical
  funext z
  by_cases same:z=q
  · subst z
    have outside : ¬V3.SparseSignedCache.DigestRegion sk q := by
      rintro (eq|⟨m,eq⟩)
      · omega
      · have h2:=V3.SparseSignedCache.private_tag sk m;rw [eq] at h2;omega
    rw [Function.update_self,splitHash,if_neg outside,hybrid_off _ _ _ _ _ (by omega) (by omega),Function.update_self]
  · have eq:=hybrid_local (Frames.seed sk) l u (Function.update h q v) h z (Function.update_of_ne same v h)
    rw [Function.update_of_ne same]
    simp only [splitHash,eq]

theorem ordinary_word_budget {α : Type} (E : Finset Query) (p : OracleComp World α) (sk : SecretKey)
    (l : LowerWords) (u : UpperWords) (digest : Hash) (n : Nat) (scope : V3.SecTransfer.footprint p⊆E) :
    let T:=fun h=>splitHash sk (hybrid (Frames.seed sk) l u h) digest
    Pr[fun z=>∃q∈z.2.2.take n,UpperSecurity.WordThreat (T z.1) sk q | eagerTrace E p] ≤
      expectedValue (eagerTrace E p) (fun z=>(tag4count (z.2.2.take n):ENNReal)*V3.BlindCore.risk) := by
  intro T
  let test:=fun (h : Hash) q=>UpperSecurity.WordThreat (T h) sk q
  have priced:=transformed_price T (ordinary_honors sk l u digest) sk
  refine (probEvent_mono (fun z hz hit=>?_)).trans ((distinct_through E test priced p n).trans ?_)
  · obtain ⟨q,mem,hit⟩:=hit
    exact ⟨⟨q,support_scoped E p scope z hz q (List.mem_of_mem_take mem)⟩,mem,hit⟩
  · apply expectedValue_mono;intro z;exact (fee_le_trace E _).trans_eq (by_tag _)

end ShrincsGolfCandidate.Sparse2928.JointWord
#print axioms ShrincsGolfCandidate.Sparse2928.JointWord.ordinary_word_budget
