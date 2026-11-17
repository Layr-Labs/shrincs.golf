import ShrincsGolfCandidate.ShrincsRawOracle
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Fresh-target bounds for the raw oracle

These are probability lemmas about the actual 256-bit contest oracle and its
128-bit node projection. They do not assert signature unforgeability. A signature
reduction still has to identify a fresh target hit (or another explicitly bounded
event) from a successful forgery.
-/

namespace ShrincsGolfCandidate.ShrincsRawSecurity

open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Split an answer without hiding the unused high bits from an adversary. -/
def splitAnswer : BitVec 256 ≃ BitVec 128 × BitVec 128 where
  toFun value := (value.extractLsb' 0 128, value.extractLsb' 128 128)
  invFun pair := pair.2 ++ pair.1
  left_inv value := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all
    omega
  right_inv pair := by
    dsimp
    apply Prod.ext
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      exact BitVec.extractLsb'_eq_self
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      exact BitVec.extractLsb'_eq_self

theorem uniform_low_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 128 = target |
      ($ᵗ BitVec 256)] = ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have hsplit := evalSPMF_map_bijective_uniform_cross (BitVec 256)
    splitAnswer splitAnswer.bijective
  have hlow := congrArg (fun distribution => Prod.fst <$> distribution) hsplit
  have heval :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 0 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitAnswer <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map, splitAnswer, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using hlow
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map]
  rw [probOutput_def, heval]
  change Pr[= target | ($ᵗ BitVec 128)] = _
  norm_num [probOutput_uniformSample]

/-- The target is chosen before this query returns. All 256 answer bits remain
available to later adaptive choices. -/
abbrev ProbeSpec := (Query × BitVec 128) →ₒ BitVec 256
abbrev ProbeWorld := unifSpec + ProbeSpec

structure ProbeState where
  cache : QueryCache HashSpec
  hit : Bool
  calls : Nat

def monitored : QueryImpl ProbeWorld (StateT ProbeState ProbComp)
  | .inl coin => fun state => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, state)
  | .inr (request, target) => fun state =>
      (match state.cache request with
      | some answer => pure (answer, { state with calls := state.calls + 1 })
      | none => do
          let answer ← $ᵗ BitVec 256
          pure (answer, {
            cache := state.cache.cacheQuery request answer
            hit := state.hit || decide (answer.extractLsb' 0 128 = target)
            calls := state.calls + 1 }))

theorem monitored_coin (coin : unifSpec.Domain) (state : ProbeState) :
    (monitored (.inl coin)).run state =
      (do let answer ← query (spec := unifSpec) coin; pure (answer, state)) := rfl

theorem monitored_hash (request : Query) (target : BitVec 128) (state : ProbeState) :
    (monitored (.inr (request, target))).run state =
      (match state.cache request with
      | some answer => pure (answer, { state with calls := state.calls + 1 })
      | none => do
          let answer ← $ᵗ BitVec 256
          pure (answer, {
            cache := state.cache.cacheQuery request answer
            hit := state.hit || decide (answer.extractLsb' 0 128 = target)
            calls := state.calls + 1 })) := rfl

theorem calls_nondecreasing {α : Type} (program : OracleComp ProbeWorld α)
    (state : ProbeState) :
    ∀ result ∈ support ((simulateQ monitored program).run state),
      state.calls ≤ result.2.calls := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro result h
      subst result
      exact le_rfl
  | query_bind q next ih =>
      rw [simulateQ_query_bind]
      change ∀ result ∈ support ((monitored q).run state >>= fun result =>
        (simulateQ monitored (next result.1)).run result.2), _
      intro result hr
      rw [mem_support_bind_iff] at hr
      obtain ⟨step, hstep, hrest⟩ := hr
      have hmono := ih step.1 step.2 result hrest
      apply le_trans _ hmono
      cases q with
      | inl coin =>
          rw [monitored_coin, mem_support_bind_iff] at hstep
          obtain ⟨answer, _, ha⟩ := hstep
          simp only [support_pure, Set.mem_singleton_iff] at ha
          subst step
          exact le_rfl
      | inr probe =>
          rcases probe with ⟨request, target⟩
          rw [monitored_hash] at hstep
          cases hc : state.cache request with
          | some answer =>
              simp only [hc, support_pure, Set.mem_singleton_iff] at hstep
              subst step
              exact Nat.le_succ _
          | none =>
              simp only [hc, mem_support_bind_iff] at hstep
              obtain ⟨answer, _, ha⟩ := hstep
              simp only [support_pure, Set.mem_singleton_iff] at ha
              subst step
              exact Nat.le_succ _

/-- A preselected 128-bit target can be hit at a fresh query with probability
at most `q / 2^128`, even with adaptive queries and unlimited private coins.
The budget is a condition on the actual execution, as in the competition
security statement, not a structural bound on every possible adversary branch.
Cached calls consume this budget but cannot set the fresh-hit flag. -/
theorem adaptive_fresh_hit {α : Type} (program : OracleComp ProbeWorld α)
    (budget used : Nat) (cache : QueryCache HashSpec) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ used + budget |
      (simulateQ monitored program).run ⟨cache, false, used⟩] ≤
        (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  induction program using OracleComp.inductionOn generalizing budget used cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, probEvent_pure, Bool.false_eq_true,
        false_and, if_false]
      exact zero_le
  | query_bind q next ih =>
      rw [simulateQ_query_bind]
      change Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ used + budget |
        (monitored q).run ⟨cache, false, used⟩ >>= fun result =>
          (simulateQ monitored (next result.1)).run result.2] ≤ _
      cases q with
      | inl coin =>
          rw [monitored_coin]
          simp only [bind_assoc, pure_bind]
          apply probEvent_bind_le_of_forall_le
          intro answer _
          exact ih answer budget used cache
      | inr probe =>
          rcases probe with ⟨request, target⟩
          rw [monitored_hash]
          dsimp only
          cases hc : cache request with
          | some answer =>
              simp only [pure_bind]
              cases budget with
              | zero =>
                  rw [probEvent_eq_zero]
                  · simp
                  · intro result hr event
                    have hn := calls_nondecreasing (next answer) _ result hr
                    dsimp at hn
                    omega
              | succ budget =>
                  simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
                    Nat.add_left_comm] using
                    (ih answer budget (used + 1) cache).trans
                      (mul_le_mul' (by exact_mod_cast Nat.le_succ budget) le_rfl)
          | none =>
              simp only [bind_assoc, pure_bind, Bool.false_or]
              cases budget with
              | zero =>
                  apply probEvent_bind_le_of_forall_le
                  intro answer _
                  rw [probEvent_eq_zero]
                  · simp
                  · intro result hr event
                    have hn := calls_nondecreasing (next answer) _ result hr
                    dsimp at hn
                    omega
              | succ budget =>
                  calc
                    _ ≤ Pr[fun answer : BitVec 256 =>
                          answer.extractLsb' 0 128 = target | ($ᵗ BitVec 256)] +
                        (budget : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
                      apply probEvent_bind_le_probEvent_add
                      intro answer _ miss
                      simp only [decide_eq_false miss]
                      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
                        Nat.add_left_comm] using ih answer budget (used + 1) _
                    _ = (budget.succ : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
                      rw [uniform_low_answer, ← one_add_mul, Nat.cast_succ, add_comm]

/-- The ordinary contest oracle, with the proposed target ignored. -/
def ordinary : QueryImpl ProbeWorld (StateT (QueryCache HashSpec) ProbComp)
  | .inl coin => unifFwdImpl HashSpec coin
  | .inr (request, _) => HashSpec.randomOracle request

/-- Monitoring changes no answer and no cache entry. In particular it does not
replace the 256-bit oracle by a separate 128-bit random function. -/
theorem monitored_erases {α : Type} (program : OracleComp ProbeWorld α)
    (state : ProbeState) :
    Prod.map id ProbeState.cache <$> (simulateQ monitored program).run state =
      (simulateQ ordinary program).run state.cache := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q state
  cases q with
  | inl coin =>
      rw [monitored_coin]
      simp [ordinary, unifFwdImpl]
  | inr probe =>
      rcases probe with ⟨request, target⟩
      rw [monitored_hash]
      change _ = (HashSpec.randomOracle request).run state.cache
      rw [randomOracle.run_eq]
      cases state.cache request <;> simp [map_pure]

/-- Empty-cache form, with the same `event ∧ calls ≤ Q` shape as Security. -/
theorem fresh_hit_budget {α : Type} (program : OracleComp ProbeWorld α) (Q : Nat) :
    Pr[fun result => result.2.hit = true ∧ result.2.calls ≤ Q |
      (simulateQ monitored program).run ⟨∅, false, 0⟩] ≤
        (Q : ENNReal) / (2 : ENNReal) ^ (128 : Nat) := by
  simpa only [Nat.zero_add, div_eq_mul_inv] using adaptive_fresh_hit program Q 0 ∅

end ShrincsGolfCandidate.ShrincsRawSecurity

#print axioms ShrincsGolfCandidate.ShrincsRawSecurity.uniform_low_answer
#print axioms ShrincsGolfCandidate.ShrincsRawSecurity.monitored_erases
#print axioms ShrincsGolfCandidate.ShrincsRawSecurity.fresh_hit_budget
