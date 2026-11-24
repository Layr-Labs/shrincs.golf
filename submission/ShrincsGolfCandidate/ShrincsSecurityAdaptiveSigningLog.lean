import ShrincsGolfCandidate.ShrincsSecurityHiddenLeafAddress
import ShrincsGolfCandidate.ShrincsSecurityFixedCosts
import ShrincsGolfCandidate.ShrincsSignRefinement
/-! Every adaptive signing-log entry is the exact functional signature for that message and fixed hash, for every coin outcome and actual query count. -/
namespace ShrincsGolfCandidate.ShrincsSecurityAdaptiveSigningLog
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityGame ShrincsSecurityExactDigestFresh ShrincsSecuritySignedDigestFields
open ShrincsSecurityFixedCosts (run bind_run pure_run lift_run)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (hash : Hash) (secret : SecretKey)

private theorem append {l t : Log} (hl : transcript hash secret l) (ht : transcript hash secret t) : transcript hash secret (l++t) := by
  intro e he; rcases List.mem_append.mp he with h | h; exact hl e h; exact ht e h

private abbrev handlers (programs : Programs ShrincsContract.sizes) :=
  QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle programs secret

private theorem one (programs : Programs ShrincsContract.sizes)
    (signs : ∀ m, evalWithAnswerFn hash (programs .sign (secret,m)) = some (answer hash secret m))
    (q : (World + SigningSpec ShrincsContract.sizes).Domain) (u : Nat) :
    ∀ x ∈ support (run hash ((handlers secret programs q).run) u), transcript hash secret x.1.2 := by
  cases q with
  | inl q =>
    change ∀ x ∈ support (run hash ((fun v => (v, ([] : Log))) <$> (liftM (World.query q) : OracleComp World _)) u), _
    rw [map_eq_pure_bind,bind_run]
    intro x hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨y,_,hy⟩ := hx
    simp only [pure_run,support_pure,Set.mem_singleton_iff] at hy
    subst x; intro e he; exact False.elim (List.not_mem_nil he)
  | inr m =>
    change ∀ x ∈ support (run hash ((signingOracle programs secret m).run) u), _
    rw [signingOracle_run,bind_run,lift_run,pure_bind,pure_run,signs]
    intro x hx
    simp only [support_pure,Set.mem_singleton_iff] at hx
    subst x
    intro e he
    exact List.mem_singleton.mp he ▸ rfl

theorem logged {α : Type} (programs : Programs ShrincsContract.sizes)
    (signs : ∀ m, evalWithAnswerFn hash (programs .sign (secret,m)) = some (answer hash secret m))
    (a : OracleComp (World + SigningSpec ShrincsContract.sizes) α) (u : Nat) :
    ∀ x ∈ support (run hash ((simulateQ (handlers secret programs) a).run) u), transcript hash secret x.1.2 := by
  induction a using OracleComp.inductionOn generalizing u with
  | pure v =>
    intro x hx
    change x ∈ support (pure ((v,([] : Log)),u) : ProbComp _) at hx
    simp only [support_pure,Set.mem_singleton_iff] at hx
    subst x; intro e he; exact False.elim (List.not_mem_nil he)
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind]
    rw [bind_run]
    intro x hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨y,hy,hx⟩ := hx
    rw [map_eq_pure_bind,bind_run] at hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨z,hz,hx⟩ := hx
    simp only [pure_run,support_pure,Set.mem_singleton_iff] at hx
    subst x
    exact append hash secret (one hash secret programs signs q u y hy) (ih y.1.1 y.2 z hz)

theorem candidate_log (a : Adversary ShrincsContract.sizes) (pub : PublicKey) (u : Nat) :
    ∀ x ∈ support (run hash (interact candidate secret a pub) u), transcript hash secret x.1.2 :=
  logged hash secret candidate (fun m => ShrincsContract.sign_output hash ShrincsMachine.publicSeed secret m) (a pub) u

theorem machine_log (a : Adversary ShrincsContract.sizes) (pub : PublicKey) (u : Nat) :
    ∀ x ∈ support (run hash (ShrincsMachine.submission.interact secret a pub) u), transcript hash secret x.1.2 := by
  rw [← machine_interact]
  apply logged
  intro m
  rw [machinePrograms,evalWithAnswerFn_map,ShrincsSignRefinement.sign_output]
  exact ShrincsContract.sign_output hash ShrincsMachine.publicSeed secret m
end ShrincsGolfCandidate.ShrincsSecurityAdaptiveSigningLog
#print axioms ShrincsGolfCandidate.ShrincsSecurityAdaptiveSigningLog.candidate_log
#print axioms ShrincsGolfCandidate.ShrincsSecurityAdaptiveSigningLog.machine_log
