/-
GAME stream, hop H2 of `big/HOPS.md` (the secret key), file 3 of 3: the rate of the key guess.

`hit sk qs`: some call of the list `qs` names a private input of `sk` (the event (B5) on a list of calls).

* `key_transcript`: for a list of calls fixed before the key is drawn, a uniform key is hit with
  probability at most the sum of `keyRate` over the list (`2^-256` for each call of class OSEED, FSEED or
  RAND, nothing for the others); repeated calls are charged again.
* `key_law`: the same when the list is the output of a computation that does not use the key: the key is
  independent of the calls, so the hit is charged call by call, in expectation over the computation.
* `key_law_stamped`, `key_law_same`: the form for a game in which the key enters only through a flag (draw
  the key, run a computation that does not use it, mark the outcome with the key): the flag is charged at
  `keyRate` on the calls of the outcome; `key_law_same` has the game's own law on both sides, the shape of
  the rate statements of hop H7.

For a program over the split interface of `Sec/PrivateCoupling` (`logged`: the game with private tables
with its public calls recorded, read without the key):

* `private_flag_le`: with a uniform key, a public call names a private input of the key under private
  tables with probability at most the expected sum of the key rates of the public calls of a run;
  `private_law_charged`: the same with one law on both sides (`privateLaw`: the game with private tables
  for a uniform key, with its recorded public calls and its flag), an instance of `key_law_same`;
* `shared_le_private_flag`, `shared_le_private_rate`: hop H2 for such a program: an event of the result
  and the final table holds under the shared oracle at most as often as "the event or the flag" under
  private tables, and at most as often as under private tables plus that expected sum.

What is NOT in this file: the instantiation in the security game, that is, the scheme's programs written
over the split interface with the signer's secret-key calls marked as private inputs, and the proof that
the blind game of hop H7 has the form "draw the key, run a computation that does not use it, mark the
outcome", with the adversary's and the verifier's calls as the list.

No module of the reference certificate is imported. The statements follow its
`ShrincsSecurityClassifiedGuessing` (`transcript`, `ideal_trace`, `event_jump`), `ShrincsPrivateGuessing`
(`logged`, `logged_monitored`) and `ShrincsSecurityBlindKeyRisk` (`fixed`, `flag`); the rate is `2^-128` for
two key halves there, `2^-256` for one key in three classes here.
-/
import ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling
import VCVio.EvalDist.Expectation

namespace ShrincsGolfCandidate.BigRung.Sec.PrivateRate

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding
open ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling

set_option backward.isDefEq.respectTransparency false

/-! ### A hit on a list of calls -/

/-- Some call of the list names a private input of `sk`. -/
def hit (sk : SecretKey) (qs : List Query) : Bool := qs.any fun q => guessesKey sk (.inl q)

/-- A list of calls hits `sk` exactly when one of them is the request of a private input under `sk`. -/
theorem hit_iff (sk : SecretKey) (qs : List Query) :
    hit sk qs = true ↔ ∃ q ∈ qs, ∃ x, request sk x = q := by
  simp only [hit, List.any_eq_true, guessesKey_inl]

@[simp] theorem hit_nil (sk : SecretKey) : hit sk [] = false := rfl

theorem hit_cons (sk : SecretKey) (q : Query) (qs : List Query) :
    hit sk (q :: qs) = (guessesKey sk (.inl q) || hit sk qs) := rfl

theorem hit_append (sk : SecretKey) (qs qs' : List Query) :
    hit sk (qs ++ qs') = (hit sk qs || hit sk qs') := by
  simp only [hit, List.any_append]

/-! ### Fixed calls -/

/-- One call fixed before the key is drawn names a private input of a uniform key with probability at most
its key rate. -/
theorem key_call (q : Query) :
    Pr[fun sk : SecretKey => guessesKey sk (.inl q) = true | ($ᵗ SecretKey)] ≤ keyRate q := by
  simpa only [guessesKey_inl] using key_rate q

/-- **Fixed calls.** For every list of calls `qs` fixed before the key is drawn (repetitions and inputs of
no class allowed), the probability over a uniform key that some call of the list names a private input of
the key is at most the sum of the key rates of the calls. -/
theorem key_transcript (qs : List Query) :
    Pr[fun sk : SecretKey => hit sk qs = true | ($ᵗ SecretKey)] ≤ (qs.map keyRate).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [hit_cons, Bool.or_eq_true, List.map_cons, List.sum_cons]
    exact (probEvent_or_le _ _ _).trans (add_le_add (key_call q) ih)

/-- Fixed calls, by count: at most `2^-256` per call. -/
theorem key_transcript_length (qs : List Query) :
    Pr[fun sk : SecretKey => hit sk qs = true | ($ᵗ SecretKey)] ≤
      (qs.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  refine (key_transcript qs).trans ?_
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
    exact (add_le_add (keyRate_le q) ih).trans_eq (add_comm _ _)

/-! ### Calls that do not depend on the key -/

/-- **The key enters only through the flag.** Draw a uniform key, run a computation `p` that does not use
it, and mark its outcome `x` with the key (`stamp sk x`). If an event of the marked outcome implies a hit
of the key on the calls `probes x` of the unmarked outcome, its probability is at most the expected sum
of the key rates of those calls. -/
theorem key_law_stamped {β γ : Type} (p : ProbComp β) (stamp : SecretKey → β → γ)
    (probes : β → List Query) (event : γ → Prop)
    (hevent : ∀ sk x, event (stamp sk x) → hit sk (probes x) = true) :
    Pr[event | ($ᵗ SecretKey) >>= fun sk => stamp sk <$> p] ≤
      expectedValue p (fun x => ((probes x).map keyRate).sum) := by
  simp_rw [map_eq_bind_pure_comp]
  rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro x
  change Pr[event | ($ᵗ SecretKey) >>= (pure ∘ fun sk => stamp sk x)] ≤ _
  rw [← map_eq_bind_pure_comp, probEvent_map]
  exact (probEvent_mono'' fun sk h => hevent sk x h).trans (key_transcript (probes x))

/-- **Calls independent of the key.** If the computation `p` does not use the key and returns a list of
calls (with anything else), a uniform key drawn independently is hit by that list with probability at most
the expected sum, over `p`, of the key rates of the calls. -/
theorem key_law {α : Type} (p : ProbComp (α × List Query)) :
    Pr[fun z : SecretKey × α × List Query => hit z.1 z.2.2 = true |
        (do let sk ← ($ᵗ SecretKey); let x ← p; pure (sk, x))] ≤
      expectedValue p (fun x => (x.2.map keyRate).sum) := by
  have h := key_law_stamped p (fun sk x => (sk, x)) (fun x => x.2)
    (fun z : SecretKey × α × List Query => hit z.1 z.2.2 = true) (fun _ _ h => h)
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using h

/-- **The same law on both sides.** A game of the form "draw a uniform key, run a computation `p` that
does not use it, mark the outcome with the key", with calls `probes` that do not depend on the mark: an
event that implies a hit of the key on the calls has probability at most the expected sum, over the game
itself, of the key rates of the calls. -/
theorem key_law_same {β γ : Type} (p : ProbComp β) (stamp : SecretKey → β → γ)
    (probes : γ → List Query) (event : γ → Prop)
    (hprobes : ∀ sk sk' x, probes (stamp sk x) = probes (stamp sk' x))
    (hevent : ∀ sk x, event (stamp sk x) → hit sk (probes (stamp sk x)) = true) :
    Pr[event | ($ᵗ SecretKey) >>= fun sk => stamp sk <$> p] ≤
      expectedValue (($ᵗ SecretKey) >>= fun sk => stamp sk <$> p)
        (fun z => ((probes z).map keyRate).sum) := by
  refine (key_law_stamped p stamp (fun x => probes (stamp 0 x)) event
    (fun sk x h => by rw [hprobes 0 sk x]; exact hevent sk x h)).trans_eq ?_
  rw [expectedValue_bind]
  simp only [expectedValue_map, fun sk x => hprobes sk 0 x]
  rw [expectedValue_const probFailure_eq_zero]

/-! ### A program over the split interface -/

/-- Add a call to a list of public calls: a public call is put in front, coins and private calls are
skipped. -/
def extend : SplitWorld.Domain → List Query → List Query
  | .inr (.inl q), qs => q :: qs
  | _, qs => qs

/-- The game with private tables with its public calls recorded (most recent first, repetitions
included). The answers and the table are those of `ordinary false`; neither they nor the record use a
key. -/
def logged : QueryImpl SplitWorld (StateT (Cache × List Query) ProbComp) :=
  fun q state => (fun step => (step.1, step.2, extend q state.2)) <$> (ordinary false 0 q).run state.1

/-- The flag of the game with private tables is the hit of the key on the recorded public calls: marking
a recorded run with `hit sk` gives the monitored run of `sk`, results and tables included. -/
theorem logged_monitored {α : Type} (sk : SecretKey) (program : OracleComp SplitWorld α)
    (state : Cache × List Query) :
    Prod.map id (fun st : Cache × List Query => (st.1, hit sk st.2)) <$>
        (simulateQ logged program).run state =
      (simulateQ (monitored false sk) program).run (state.1, hit sk state.2) := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q st
  simp only [logged, monitored, StateT.run, Functor.map_map]
  rw [ideal_ignores_key 0 sk]
  apply congrArg (fun f => f <$> ordinary false sk q st.1)
  funext step
  rcases q with coin | q | x <;> simp [extend, hit_cons, flag, Bool.or_comm]

/-- **The flag under private tables.** For every program over the split interface and every initial
table: with a uniform key, the probability that a public call names a private input of the key in the
game with private tables is at most the expected sum of the key rates of the public calls of a run. -/
theorem private_flag_le {α : Type} (program : OracleComp SplitWorld α) (cache : Cache) :
    Pr[fun r => r.2.2 = true |
        ($ᵗ SecretKey) >>= fun sk => (simulateQ (monitored false sk) program).run (cache, false)] ≤
      expectedValue ((simulateQ logged program).run (cache, []))
        (fun r => (r.2.2.map keyRate).sum) := by
  have h := key_law_stamped ((simulateQ logged program).run (cache, []))
    (fun sk => Prod.map id (fun st : Cache × List Query => (st.1, hit sk st.2)))
    (fun r => r.2.2) (fun r : α × Cache × Bool => r.2.2 = true) (fun _ _ h => h)
  simpa only [logged_monitored, hit_nil] using h

/-- The game with private tables for a uniform key, with its recorded public calls and its flag: an
outcome is (result, final table, public calls, flag). The key is drawn first and enters only through the
flag. -/
def privateLaw {α : Type} (program : OracleComp SplitWorld α) (cache : Cache) :
    ProbComp (α × Cache × List Query × Bool) :=
  ($ᵗ SecretKey) >>= fun sk =>
    (fun r : α × Cache × List Query => (r.1, r.2.1, r.2.2, hit sk r.2.2)) <$>
      (simulateQ logged program).run (cache, [])

/-- Forgetting the recorded calls of `privateLaw` leaves the monitored game with private tables for a
uniform key. -/
theorem privateLaw_monitored {α : Type} (program : OracleComp SplitWorld α) (cache : Cache) :
    (fun z : α × Cache × List Query × Bool => (z.1, z.2.1, z.2.2.2)) <$> privateLaw program cache =
      ($ᵗ SecretKey) >>= fun sk => (simulateQ (monitored false sk) program).run (cache, false) := by
  simp only [privateLaw, map_bind, Functor.map_map]
  apply bind_congr
  intro sk
  exact logged_monitored sk program (cache, [])

/-- **The key row of the rate table for a program over the split interface**, with one law on both
sides: in the game with private tables for a uniform key, the flag has probability at most the expected
sum of the key rates of the recorded public calls. -/
theorem private_law_charged {α : Type} (program : OracleComp SplitWorld α) (cache : Cache) :
    Pr[fun z => z.2.2.2 = true | privateLaw program cache] ≤
      expectedValue (privateLaw program cache) (fun z => (z.2.2.1.map keyRate).sum) := by
  unfold privateLaw
  exact key_law_same ((simulateQ logged program).run (cache, []))
    (fun sk (r : α × Cache × List Query) => (r.1, r.2.1, r.2.2, hit sk r.2.2))
    (fun z : α × Cache × List Query × Bool => z.2.2.1)
    (fun z : α × Cache × List Query × Bool => z.2.2.2 = true)
    (fun _ _ _ => rfl) (fun _ _ h => h)

/-- **Hop H2 for a program over the split interface, with the flag.** With a uniform key, an event of
the result and the final table holds under the shared oracle at most as often as "the event holds or a
public call named a private input of the key" under private tables. -/
theorem shared_le_private_flag {α : Type} (program : OracleComp SplitWorld α) (cache : Cache)
    (event : α × Cache → Prop) :
    Pr[event | ($ᵗ SecretKey) >>= fun sk => (simulateQ (ordinary true sk) program).run cache] ≤
      Pr[fun r => event (r.1, r.2.1) ∨ r.2.2 = true |
        ($ᵗ SecretKey) >>= fun sk => (simulateQ (monitored false sk) program).run (cache, false)] := by
  simp only [probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro sk
  exact mul_le_mul' le_rfl (shared_le_private sk program cache event)

/-- **Hop H2 for a program over the split interface, with the rate.** With a uniform key, an event of
the result and the final table holds under the shared oracle at most as often as in the game with
private tables (which uses no key), plus the expected sum of the key rates of the public calls of a run
of that game. -/
theorem shared_le_private_rate {α : Type} (program : OracleComp SplitWorld α) (cache : Cache)
    (event : α × Cache → Prop) :
    Pr[event | ($ᵗ SecretKey) >>= fun sk => (simulateQ (ordinary true sk) program).run cache] ≤
      Pr[event | (simulateQ (ordinary false 0) program).run cache] +
        expectedValue ((simulateQ logged program).run (cache, []))
          (fun r => (r.2.2.map keyRate).sum) := by
  refine le_trans ?_ (add_le_add le_rfl (private_flag_le program cache))
  have hconst : Pr[event | (simulateQ (ordinary false 0) program).run cache] =
      Pr[event | ($ᵗ SecretKey) >>= fun _ => (simulateQ (ordinary false 0) program).run cache] := by
    rw [probEvent_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  rw [hconst]
  simp only [probEvent_bind_eq_tsum, ← ENNReal.tsum_add, ← mul_add]
  apply ENNReal.tsum_le_tsum
  intro sk
  apply mul_le_mul' le_rfl
  rw [ideal_ignores_key 0 sk]
  exact shared_le_private_add sk program cache event

end ShrincsGolfCandidate.BigRung.Sec.PrivateRate

#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.key_transcript
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.key_law
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.key_law_stamped
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.key_law_same
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.private_flag_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.private_law_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.shared_le_private_flag
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateRate.shared_le_private_rate
