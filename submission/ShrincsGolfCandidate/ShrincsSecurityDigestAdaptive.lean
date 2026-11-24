import ShrincsGolfCandidate.ShrincsSecurityDigestBudget
import ShrincsGolfCandidate.ShrincsSecurityDigestLedger

/-! Compose first-message digest programming through the full adaptive experiment. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestAdaptive
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityDigestLedger ShrincsSecurityDigestPrior
open ShrincsSecurityDigestBudget
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable def programmed : QueryImpl Marked (StateT Cache ProbComp)
  | .inl q => ordinary false 0 q
  | .inr (root,m) => fun c => if c (.inr (.inr m)) = none then
      ShrincsSecurityFirstDigest.programmed root m c (fun r d c' => pure ((r,d),c'))
      else actual (.inr (root,m)) c

noncomputable def nextLedger : Marked.Domain → Ledger → Ledger
  | .inl (.inl _), l => l
  | .inl (.inr input), l => record input l
  | .inr (root,m), l => settle root m l

noncomputable def guesses : Marked.Domain → Ledger → Nat
  | .inl _, _ => 0
  | .inr (root,m), l => priorCount root m l

private theorem credit (q : Marked.Domain) (l : Ledger) (b : Nat) (h : charge q ≤ b) :
    (nextLedger q l).length + (b - charge q) + guesses q l ≤ l.length + b := by
  cases q with
  | inl q =>
    cases q with
    | inl coin => simp [nextLedger, guesses, charge, splitCharge, ShrincsPrivateGuessing.charge]
    | inr input => cases input <;> simp [nextLedger, guesses, record, charge, splitCharge, ShrincsPrivateGuessing.charge] at * <;> omega
  | inr key =>
    obtain ⟨root,m⟩ := key
    have hb := balance root m l
    simp only [nextLedger, guesses, charge] at *
    omega

private theorem next_covers (q : Marked.Domain) (c : Cache) (l : Ledger) (cover : Covers c l) :
    ∀ st ∈ support ((actual q).run c), Covers st.2 (nextLedger q l) := by
  cases q with
  | inl q =>
    cases q with
    | inl coin =>
      intro st hs
      change st ∈ support ((do let a ← query (spec := unifSpec) coin; pure (a,c)) : ProbComp _) at hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨a,_,ha⟩ := hs
      simp only [support_pure,Set.mem_singleton_iff] at ha
      subst st
      exact cover
    | inr input =>
      intro st hs
      change st ∈ support ((SplitSpec.randomOracle input).run c) at hs
      rw [oracle_step, support_map] at hs
      obtain ⟨v,_,rfl⟩ := hs
      exact put cover input v
  | inr key =>
    obtain ⟨root,m⟩ := key
    intro st hs
    change st ∈ support (ShrincsSecurityFirstDigest.first root m c (fun r d c' => pure ((r,d),c'))) at hs
    rw [first_state] at hs
    simp only [ShrincsSecurityFirstDigest.first, mem_support_bind_iff] at hs
    obtain ⟨⟨r,cr⟩,_,⟨d,cd⟩,_,hp⟩ := hs
    simp only [support_pure,Set.mem_singleton_iff] at hp
    subst st
    exact install cover root m r d

private theorem hop {α : Type} (q : Marked.Domain) (c : Cache) (l : Ledger) (cover : Covers c l)
    (next : Marked.Range q × Cache → ProbComp α) (event : α → Prop) :
    Pr[event | ((actual q).run c >>= next)] ≤ Pr[event | ((programmed q).run c >>= next)] +
      (guesses q l : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  cases q with
  | inl q => simp [actual, programmed, guesses]
  | inr key =>
    obtain ⟨root,m⟩ := key
    by_cases hf : c (.inr (.inr m)) = none
    · simp only [programmed, StateT.run, hf, if_true, actual, guesses,
        ShrincsSecurityFirstDigest.first, ShrincsSecurityFirstDigest.programmed, bind_assoc, pure_bind]
      exact ShrincsSecurityFirstDigest.first_le_programmed_at root m c l hf
        (fun r => cover root m r hf) (fun r d c' => next ((r,d),c')) event
    · simp [programmed, StateT.run, hf]

/-- Resource-sensitive bound for any adaptive marked program. Prior raw
requests are charged only on their matching first-signing boundary. -/
theorem bounded {α : Type} (p : Program α) (b : Nat) (c : Cache) (l : Ledger)
    (cover : Covers c l) (bound : IsQueryBound p b (fun q n => charge q ≤ n) (fun q n => n - charge q))
    (event : α × Cache → Prop) :
    Pr[event | (simulateQ actual p).run c] ≤ Pr[event | (simulateQ programmed p).run c] +
      ((l.length + b : Nat) : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  induction p using OracleComp.inductionOn generalizing b c l with
  | pure x => simp
  | query_bind q k ih =>
    change charge q ≤ b ∧ ∀ a, IsQueryBound (k a) (b - charge q) _ _ at bound
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
    let rem := (nextLedger q l).length + (b - charge q)
    calc
      _ ≤ Pr[event | ((actual q).run c >>= fun st => (simulateQ programmed (k st.1)).run st.2)] +
          (rem : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
        apply probEvent_bind_congr_le_add
        intro st hs
        exact ih st.1 (b - charge q) st.2 (nextLedger q l) (next_covers q c l cover st hs) (bound.2 st.1)
      _ ≤ (Pr[event | ((programmed q).run c >>= fun st => (simulateQ programmed (k st.1)).run st.2)] +
          (guesses q l : ENNReal) * ((2 : ENNReal)^128)⁻¹) + (rem : ENNReal) * ((2 : ENNReal)^128)⁻¹ :=
        add_le_add (hop q c l cover _ event) le_rfl
      _ ≤ _ := by
        rw [add_assoc, ← add_mul, ← Nat.cast_add]
        apply add_le_add le_rfl (mul_le_mul' _ le_rfl)
        exact_mod_cast (Nat.add_comm (guesses q l) rem).le.trans (credit q l b bound.1)

/-- The entire original ideal interaction, including repeated signing, coins,
key generation and final verification, incurs at most Q/2^128 when replacing
first-message digests by independent answers. -/
theorem experiment (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) :
    Pr[fun r => r.1 = some true | ShrincsPrivateExperiment.ideal a Q] ≤
      Pr[fun r => r.1 = some true | (simulateQ programmed (ShrincsQueryCutoff.cut charge (game a) Q)).run ∅] +
        (Q : ENNReal) * ((2 : ENNReal)^128)⁻¹ := by
  rw [contract_event]
  simpa using bounded _ Q ∅ [] empty_covers (ShrincsQueryCutoff.cut_bound charge (game a) Q) (fun r => r.1 = some true)

end ShrincsGolfCandidate.ShrincsSecurityDigestAdaptive
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestAdaptive.experiment
