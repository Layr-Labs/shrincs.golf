import ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
import ShrincsGolfCandidate.ShrincsRawEncoding

/-! Prior-query cost at the first signing of a message, after replacing the
keyed randomizer functions by independent inputs in the candidate's ideal game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestPrior
open ShrincsGolf OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

/-- Exact raw H_msg coordinate that the signer asks once its internal PRF
has returned the full `answer` for `message`. -/
def request (root : ShrincsSha2.Node) (message : Message) (answer : BitVec 256) : Query :=
  ShrincsRawOracle.request (.publicHash (.hmsg (ShrincsBytes.unpack (answer.extractLsb' 0 128))
    ShrincsMachine.publicSeed root (ShrincsBytes.unpack message).toList))

theorem same_message {root root' : ShrincsSha2.Node} {m m' : Message} {a b : BitVec 256}
    (h : request root m a = request root' m' b) : m = m' := by
  have he := (ShrincsRawEncoding.hmsg_injective h).2.2.2
  have hv' : ShrincsBytes.unpack m = ShrincsBytes.unpack m' := Vector.toList_inj.mp he
  simpa only [ShrincsBytes.pack_unpack] using congrArg (@ShrincsBytes.pack 32) hv'


theorem same_randomizer {root root' : ShrincsSha2.Node} {m m' : Message} {a b : BitVec 256}
    (h : request root m a = request root' m' b) : a.extractLsb' 0 128 = b.extractLsb' 0 128 := by
  have he := (ShrincsRawEncoding.hmsg_injective h).1
  simpa only [ShrincsBytes.pack_unpack] using congrArg (@ShrincsBytes.pack 16) he

/-- A single earlier raw request has at most one matching randomizer. The
bound applies even when the request has a malformed frame or a different tag. -/
theorem prior_one (root : ShrincsSha2.Node) (m : Message) (q : Query) :
    Pr[fun a => request root m a = q | $ᵗ BitVec 256] ≤ ((2 : ENNReal)^128)⁻¹ := by
  classical
  by_cases h : ∃ a, request root m a = q
  · obtain ⟨v,hv⟩ := h
    rw [← ShrincsRawSecurity.uniform_low_answer (v.extractLsb' 0 128)]
    exact probEvent_mono fun a _ ha => same_randomizer (ha.trans hv.symm)
  · have hz : ∀ a, request root m a ≠ q := not_exists.mp h
    simp [hz]

/-- Only prior calls encoding this very message are charged. Consequently
histories for distinct first-time signing messages can use disjoint query counts. -/
def relevant (root : ShrincsSha2.Node) (m : Message) (q : Query) : Prop :=
  ∃ a, request root m a = q

theorem disjoint {root root' : ShrincsSha2.Node} {m m' : Message} (hm : m ≠ m')
    (q : Query) (h : relevant root m q) : ¬ relevant root' m' q := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ha⟩ := h
  exact hm (same_message (ha.trans hb.symm))

noncomputable def priorCount (root : ShrincsSha2.Node) (m : Message) (queries : List Query) : Nat :=
  (queries.filter fun q => @decide (relevant root m q) (Classical.propDecidable _)).length

theorem prior_history (root : ShrincsSha2.Node) (m : Message) (queries : List Query) :
    Pr[fun a => request root m a ∈ queries | $ᵗ BitVec 256] ≤
      (priorCount root m queries : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  classical
  induction queries with
  | nil => simp [priorCount]
  | cons q qs ih =>
    by_cases h : relevant root m q
    · have hc : priorCount root m (q :: qs) = priorCount root m qs + 1 := by
        unfold priorCount
        rw [List.filter_cons]
        simp only [h, decide_true, if_true, List.length_cons]
      rw [hc, Nat.cast_add_one, add_mul, one_mul]
      simp only [List.mem_cons]
      exact (probEvent_or_le _ _ _).trans ((add_le_add (prior_one root m q) ih).trans_eq (add_comm _ _))
    · have hn : ∀ a, request root m a ≠ q := not_exists.mp h
      have hc : priorCount root m (q :: qs) = priorCount root m qs := by
        unfold priorCount
        rw [List.filter_cons]
        simp only [h, decide_false, Bool.false_eq_true, if_false]
      simpa only [hc, List.mem_cons, hn, false_or] using ih

/-- Across any distinct signable messages, each earlier raw call can account
for at most one randomizer guess, even when the list contains repeated calls. -/
theorem total_count (root : ShrincsSha2.Node) (messages : Finset Message) (queries : List Query) :
    (∑ m ∈ messages, priorCount root m queries) ≤ queries.length := by
  classical
  induction queries with
  | nil => simp [priorCount]
  | cons q qs ih =>
    have one : (messages.filter fun m => relevant root m q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro m hm m' hm'
      by_contra hne
      exact disjoint hne q (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm').2
    have hc (m : Message) : priorCount root m (q :: qs) =
        (if relevant root m q then 1 else 0) + priorCount root m qs := by
      by_cases he : relevant root m q <;> simp [priorCount, he, Nat.add_comm]
    simp only [hc, Finset.sum_add_distrib, List.length_cons]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact (Nat.add_le_add one ih).trans_eq (Nat.add_comm _ _)

end ShrincsGolfCandidate.ShrincsSecurityDigestPrior
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestPrior.prior_history
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestPrior.disjoint
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestPrior.total_count
