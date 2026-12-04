/-
GAME-T stream, hop H4 of `big/HOPS.md` (and condition C3 of `notes/VERIFY-HOPS.md`): the signing tape drawn
before the game.

The programmed digest component `TapeDigest.digest n` takes the accepted digest of a successful first request
from the tape in its state, and draws it itself when the tape is empty. This file shows that it does not matter
whether the rows are drawn at the requests or all at once before the game:

* **`presample`**: for every handler `hb` of the rest of the game, every program `p` and every `k`: draw a tape of
  `k` independent uniform rows first and run the game on it; the law of (result, state of the rest, digest state
  with the unused rows forgotten) is the law of the game from the empty tape. An exact equality of
  distributions. A row is consumed only by a first request whose search succeeded (a request that reaches the
  cutoff leaves the tape as it is; a repeated request draws nothing); when the tape is exhausted the component
  goes on with its own draws, so the equality holds for every `k` and every run length.
* `prob_presample`: the same for the probability of an event that does not read the unused rows, as an
  expectation over the tape: `Pr[ev | game from the empty tape] = E_tape Pr[ev | game on the tape]`.
* **`real_le_tape`** (hops H3 and H4 together): an event of the result and of the state of the rest has at most
  the probability in the real game that "the event or the WIDE flag" has, in the mean over the tape, in the game
  on the tape. This is the shape of the right-hand side of `BlindFacts.winning`.

The price of the tape is a function of the tape alone; in `E_tape Pr[… | game on the tape]` the tape is fixed
inside the probability, so everything proved about the game for a FIXED tape (`Sec/AdvanceLedger`,
`Sec/DigestRates`) applies under the expectation.
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeHop

namespace ShrincsGolfCandidate.BigRung.Sec.TapePresample

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- A draw that is not used can be dropped. -/
private theorem drop_draw {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    𝒮[mx >>= fun _ => my] = 𝒮[my] := by
  apply evalSPMF_ext
  intro y
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-! ### One first request -/

/-- **A first request with the tape drawn first.** Let `C R t tp` continue a first request that got the
randomizer `R` and the transcript `t` and left the tape `tp`, and suppose that for `C` itself it does not matter
whether the tape is drawn first. Then it does not matter for the request followed by `C`: with a tape of `k`
rows drawn first and the next row put in place of the accepted answer (`useRow`), the law is that of the request
that keeps the accepted answer of its own search. -/
theorem first_presample (n : ℕ) {β : Type} (C : BitVec 128 → Transcript → List Row → ProbComp β)
    (hC : ∀ R t j, 𝒮[sample j >>= fun tp => C R t tp] = 𝒮[C R t []]) (k : ℕ) :
    𝒮[sample k >>= fun tape => ($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
        C R (useRow t₀ tape).1 (useRow t₀ tape).2] =
      𝒮[($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ => C R t₀ []] := by
  cases k with
  | zero =>
    rw [sample_zero, pure_bind]
    simp only [useRow_nil]
  | succ j =>
    -- with at least one row ahead, the request is "draw a row, put it in place of the accepted answer"
    have claim : ∀ (R : BitVec 128) (t₀ : Transcript),
        𝒮[sample (j + 1) >>= fun tape => C R (useRow t₀ tape).1 (useRow t₀ tape).2] =
          𝒮[($ᵗ Row) >>= fun row => C R (withRow row.1 t₀) []] := by
      intro R t₀
      obtain ⟨ys, o⟩ := t₀
      cases o with
      | none =>
        simp only [useRow_none]
        rw [hC R (ys, none) (j + 1)]
        exact (drop_draw ($ᵗ Row) (C R (ys, none) [])).symm
      | some a =>
        rw [sample_succ]
        simp only [bind_assoc, pure_bind, useRow_some_cons]
        exact evalSPMF_bind_congr' _ fun row => hC R (ys, some row.1) j
    calc 𝒮[sample (j + 1) >>= fun tape => ($ᵗ BitVec 128) >>= fun R =>
            freshSearch Spec.Admissible n >>= fun t₀ => C R (useRow t₀ tape).1 (useRow t₀ tape).2]
        = 𝒮[($ᵗ BitVec 128) >>= fun R => sample (j + 1) >>= fun tape =>
            freshSearch Spec.Admissible n >>= fun t₀ => C R (useRow t₀ tape).1 (useRow t₀ tape).2] :=
          evalSPMF_bind_bind_swap _ _ _
      _ = 𝒮[($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
            sample (j + 1) >>= fun tape => C R (useRow t₀ tape).1 (useRow t₀ tape).2] :=
          evalSPMF_bind_congr' _ fun R => evalSPMF_bind_bind_swap _ _ _
      _ = 𝒮[($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
            ($ᵗ Row) >>= fun row => C R (withRow row.1 t₀) []] :=
          evalSPMF_bind_congr' _ fun R => evalSPMF_bind_congr' _ fun t₀ => claim R t₀
      _ = 𝒮[($ᵗ BitVec 128) >>= fun R => ($ᵗ Row) >>= fun row =>
            freshSearch Spec.Admissible n >>= fun t₀ => C R (withRow row.1 t₀) []] :=
          evalSPMF_bind_congr' _ fun R => evalSPMF_bind_bind_swap _ _ _
      _ = 𝒮[($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ => C R t₀ []] :=
          evalSPMF_bind_congr' _ fun R => search_fresh_bind Spec.Admissible n fun t => C R t []

/-! ### The whole run -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- An outcome of the game with the unused rows forgotten. -/
def forget {α : Type} (z : α × S × DState) : α × S × DState := (z.1, z.2.1, z.2.2.withTape [])

/-- The state after a first request does not depend on the tape before it, except through the tape left. -/
theorem program_withTape (m : Message) (R : BitVec 128) (t : Transcript) (tp tape : List Row) (d : DState) :
    program m R t tp (d.withTape tape) = (program m R t [] d).withTape tp := rfl

/-- **Hop H4: the tape drawn first.** For every handler `hb` of the rest of the game, every program and every
`k`: drawing a tape of `k` independent uniform rows before the game, and forgetting the unused rows at the end,
gives the law of the game from the empty tape (in which every first request keeps the accepted answer of its own
search). -/
theorem presample (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (d : DState) (k : ℕ) :
    𝒮[sample k >>= fun tape =>
        forget <$> (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape tape)] =
      𝒮[forget <$> (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape [])] := by
  induction p using OracleComp.inductionOn generalizing s d k with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact drop_draw (sample k) (pure (x, s, d.withTape []))
  | query_bind q kont ih =>
    simp only [run_simulateQ_query_bind]
    rcases q with b | op
    · simp only [parallel_inl, bind_map_left, map_bind]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun z => ih z.1 z.2 d k
    · cases op with
      | probe q' =>
        simp only [parallel_inr, digest_probe, probeStep_withTape, Functor.map_map, bind_map_left,
          map_bind]
        rw [evalSPMF_bind_bind_swap]
        exact evalSPMF_bind_congr' _ fun z => ih z.1 s z.2 k
      | request m =>
        simp only [parallel_inr, digest_request, bind_map_left, map_bind]
        cases hm : d.out m with
        | some o =>
          have h1 : ∀ tape, requestStep n m (d.withTape tape) = pure (o, d.withTape tape) :=
            fun tape => requestStep_some (s := d.withTape tape) hm
          simp only [h1, pure_bind]
          exact ih o s d k
        | none =>
          have h1 : ∀ tape, requestStep n m (d.withTape tape) =
              ($ᵗ BitVec 128) >>= fun R => freshSearch Spec.Admissible n >>= fun t₀ =>
                pure ((R, (useRow t₀ tape).1),
                  (program m R (useRow t₀ tape).1 [] d).withTape (useRow t₀ tape).2) :=
            fun tape => requestStep_none (s := d.withTape tape) hm
          simp only [h1, bind_assoc, pure_bind, useRow_nil]
          exact first_presample n
            (fun R t tp => forget <$>
              (simulateQ (hb.parallelStateT (digest n)) (kont (R, t))).run
                (s, (program m R t [] d).withTape tp))
            (fun R t j => ih (R, t) s (program m R t [] d) j) k

/-- **Hop H4 for an event.** If the event `ev` does not read the unused rows, its probability in the game from
the empty tape is the mean, over a tape of `k` independent uniform rows drawn first, of its probability in the
game on that tape. -/
theorem prob_presample (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (d : DState) (k : ℕ) (ev : α × S × DState → Prop)
    (hev : ∀ z, ev (forget z) ↔ ev z) :
    Pr[ev | (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape [])] =
      expectedValue (sample k) (fun tape =>
        Pr[ev | (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape tape)]) := by
  have hforget : ∀ (mx : ProbComp (α × S × DState)), Pr[ev | forget <$> mx] = Pr[ev | mx] := by
    intro mx
    rw [probEvent_map]
    exact probEvent_congr' (fun z _ => hev z) rfl
  calc Pr[ev | (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape [])]
      = Pr[ev | forget <$> (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape [])] :=
        (hforget _).symm
    _ = Pr[ev | sample k >>= fun tape =>
          forget <$> (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape tape)] := by
        rw [probEvent_def, probEvent_def, presample n hb p s d k]
    _ = expectedValue (sample k) (fun tape => Pr[ev | forget <$>
          (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape tape)]) :=
        probEvent_bind_eq_expectedValue _ _ _
    _ = expectedValue (sample k) (fun tape =>
          Pr[ev | (simulateQ (hb.parallelStateT (digest n)) p).run (s, d.withTape tape)]) := by
        simp only [hforget]

/-- **Hops H3 and H4 together.** For every handler `hb` of the rest of the game, every program, every event `e`
of the result and of the final state of the rest, and every `k`: the probability of `e` in the real game is at
most the mean, over a tape of `k` independent uniform rows drawn before the game, of the probability of "`e` or
the WIDE flag" in the programmed game on that tape. -/
theorem real_le_tape {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (e : α × S → Prop) (k : ℕ) :
    Pr[fun z => e (z.1, z.2.1) | (simulateQ (hb.parallelStateT (real n)) p).run (s, RState.init)] ≤
      expectedValue (sample k) (fun tape =>
        Pr[fun z => e (z.1, z.2.1) ∨ z.2.2.advance = true |
          (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)]) := by
  refine (TapeHop.real_le_digest hn hb p s e).trans_eq ?_
  exact prob_presample n hb p s (init []) k
    (fun z : α × S × DState => e (z.1, z.2.1) ∨ z.2.2.advance = true) (fun _ => Iff.rfl)

end Run

end ShrincsGolfCandidate.BigRung.Sec.TapePresample

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapePresample.first_presample
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapePresample.presample
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapePresample.prob_presample
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapePresample.real_le_tape
