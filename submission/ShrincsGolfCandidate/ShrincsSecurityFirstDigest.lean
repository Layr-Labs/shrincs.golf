import ShrincsGolfCandidate.ShrincsSecurityDigestPrior
import ShrincsGolfCandidate.ShrincsPrivateCoupling

/-! Exact local game comparison at the first signing of a message. The
candidate's idealized PRF is still run through its actual separate cache. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFirstDigest
open ShrincsGolf OracleSpec OracleComp ShrincsSecurityDigestPrior ShrincsPrivateCoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Both queries at the signing boundary, preserving every reply and cache update. -/
noncomputable def first {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) : ProbComp α := do
  let (r,c) ← (ordinary false 0 (.inr (.inr (.inr m)))).run cache
  let (d,c') ← (ordinary false 0 (.inr (.inl (request root m r)))).run c
  k r d c'

/-- Independently preassign a fresh H_msg row and program it in the public cache. -/
noncomputable def programmed {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) : ProbComp α := do
  let r ← $ᵗ BitVec 256
  let d ← $ᵗ BitVec 256
  k r d ((cache.cacheQuery (.inr (.inr m)) r).cacheQuery (.inl (request root m r)) d)

private theorem new_message {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) (fresh : cache (.inr (.inr m)) = none) :
    first root m cache k = (($ᵗ BitVec 256) >>= fun r =>
      (SplitSpec.randomOracle (.inl (request root m r))).run (cache.cacheQuery (.inr (.inr m)) r) >>=
        fun step => k r step.1 step.2) := by
  have public_ideal (input : ShrincsPrivateEncoding.Input) :
      ordinary false 0 (.inr input) = SplitSpec.randomOracle input := rfl
  unfold first
  simp only [public_ideal, randomOracle.run_eq, fresh, bind_assoc, pure_bind]
  rfl

/-- If a query was cached, its raw coordinate appears among `prior`. This
comparison works for any adaptive continuation, including the rest of the
signing and verification computations. -/
theorem first_le_programmed_at {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (prior : List Query) (fresh : cache (.inr (.inr m)) = none)
    (logged : ∀ r, cache (.inl (request root m r)) ≠ none → request root m r ∈ prior)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) (event : α → Prop) :
    Pr[event | first root m cache k] ≤ Pr[event | programmed root m cache k] +
      (priorCount root m prior : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  classical
  apply le_trans _ (add_le_add le_rfl (prior_history root m prior))
  rw [new_message _ _ _ _ fresh, programmed, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro r
  by_cases h : request root m r ∈ prior
  · rw [if_pos h]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_add_self
  · have hc : cache (.inl (request root m r)) = none := by
      by_contra he
      exact h (logged _ he)
    have hv : (cache.cacheQuery (.inr (.inr m)) r) (.inl (request root m r)) = none := by
      simpa only [QueryCache.cacheQuery, Function.update_of_ne (by simp :
        (Sum.inl (request root m r) : ShrincsPrivateEncoding.Input) ≠ .inr (.inr m))] using hc
    rw [if_neg h, add_zero, randomOracle.run_eq, hv]
    simp only [bind_assoc, pure_bind, le_rfl]

/-- A complete raw-query log supplies the address-specific lookup hypothesis. -/
theorem first_le_programmed {α : Type} (root : ShrincsSha2.Node) (m : Message) (cache : Cache)
    (prior : List Query) (fresh : cache (.inr (.inr m)) = none)
    (logged : ∀ q, cache (.inl q) ≠ none → q ∈ prior)
    (k : BitVec 256 → BitVec 256 → Cache → ProbComp α) (event : α → Prop) :
    Pr[event | first root m cache k] ≤ Pr[event | programmed root m cache k] +
      (priorCount root m prior : ENNReal) * ((2 : ENNReal)^128)⁻¹ :=
  first_le_programmed_at root m cache prior fresh (fun r => logged (request root m r)) k event

end ShrincsGolfCandidate.ShrincsSecurityFirstDigest
#print axioms ShrincsGolfCandidate.ShrincsSecurityFirstDigest.first_le_programmed
