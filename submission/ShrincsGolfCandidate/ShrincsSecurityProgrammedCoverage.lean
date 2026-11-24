import ShrincsGolfCandidate.ShrincsSecurityLifetimeTape

/-! FORS reuse during ordinary fresh raw queries of the presampled signing
game, including queries made by the final verifier. -/
namespace ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityDigestBudget ShrincsSecurityLifetimeTape
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

abbrev St := Cache × List Row

def history (tape : List Row) : History := tape.map fun row => parse row.2

noncomputable def advance : QueryImpl Marked (StateT St ProbComp)
  | .inl s => fun (c,tape) => (fun x => (x.1,x.2,tape)) <$> (ordinary false 0 s).run c
  | .inr key => fun (c,tape) => if c (.inr (.inr key.2)) = none then match tape with
      | row :: rest => pure (row,install c key row,rest)
      | [] => (fun row => (row,install c key row,[])) <$> draw
    else (fun x => (x.1,x.2,tape)) <$> (actual (.inr key)).run c

theorem erase {α : Type} (p : Program α) (c : Cache) (tape : List Row) :
    (fun x => (x.1,x.2.1)) <$> (simulateQ advance p).run (c,tape) = run p c tape := by
  induction p using OracleComp.inductionOn generalizing c tape with
  | pure x => simp [ShrincsSecurityLifetimeTape.run]
  | query_bind q k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, map_bind]
    cases q with
    | inl s =>
      change (((fun x => (x.1,x.2,tape)) <$> (ordinary false 0 s).run c) >>= fun st =>
        (fun x => (x.1,x.2.1)) <$> (simulateQ advance (k st.1)).run st.2) =
          ((ordinary false 0 s).run c >>= fun x => run (k x.1) x.2 tape)
      rw [bind_map_left]
      apply bind_congr
      intro x
      exact ih x.1 x.2 tape
    | inr key =>
      obtain ⟨root,m⟩ := key
      change ((advance (.inr (root,m))).run (c,tape) >>= fun st =>
        (fun x => (x.1,x.2.1)) <$> (simulateQ advance (k st.1)).run st.2) =
        (if c (.inr (.inr m)) = none then match tape with
        | row :: rest => run (k row) (install c (root,m) row) rest
        | [] => draw >>= fun row => run (k row) (install c (root,m) row) []
        else (actual (.inr (root,m))).run c >>= fun st => run (k st.1) st.2 tape)
      by_cases hf : c (.inr (.inr m)) = none
      · cases tape with
        | nil => simp only [advance, StateT.run, hf, if_true, bind_map_left]; exact bind_congr (fun row => ih row _ [])
        | cons row rest => simp only [advance, StateT.run, hf, if_true, pure_bind]; exact ih row _ rest
      · simp only [advance, StateT.run, hf, if_false, bind_map_left]; exact bind_congr (fun st => ih st.1 st.2 tape)

noncomputable def flag (h : History) (eligible : Query → Bool) (c : Cache) :
    (q : Marked.Domain) → Marked.Range q → Bool
  | .inl (.inr (.inl q)), reply => (c (.inl q)).isNone && eligible q &&
      @decide (covered h (parse reply)) (Classical.propDecidable _)
  | _, _ => false

noncomputable def mon (h : History) (eligible : Query → Bool) : QueryImpl Marked (StateT (St × Bool) ProbComp) :=
  fun q st => (fun x => (x.1,x.2,st.2 || flag h eligible st.1.1 q x.1)) <$> (advance q).run st.1

theorem projection {α : Type} (h : History) (eligible : Query → Bool) (p : Program α) (st : St × Bool) :
    Prod.map id Prod.fst <$> (simulateQ (mon h eligible) p).run st = (simulateQ advance p).run st.1 := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q s
  simp only [mon, StateT.run, Functor.map_map]
  change id <$> advance q s.1 = _
  exact id_map _

noncomputable def density (h : History) : ENNReal :=
  (∑ p : Position, ((atPosition h p).length : ENNReal)^10) / 2^175

private theorem step (h : History) (eligible : Query → Bool) (q : Marked.Domain) (st : St) :
    Pr[fun x => flag h eligible st.1 q x.1 = true | (advance q).run st] ≤
      (charge q : ENNReal) * density h := by
  classical
  obtain ⟨c,tape⟩ := st
  cases q with
  | inr key => simp [flag]
  | inl s =>
    cases s with
    | inl coin => simp [flag]
    | inr input =>
      cases input with
      | inr privateQuery => simp [flag]
      | inl q =>
        change Pr[(fun x => flag h eligible c (.inl (.inr (.inl q))) x.1 = true) |
          ((fun x => (x.1,x.2,tape)) <$> (SplitSpec.randomOracle (.inl q)).run c)] ≤ _
        rw [probEvent_map, randomOracle.run_eq]
        cases hc : c (.inl q) with
        | some a => simp [flag, hc]
        | none =>
          simp only [flag, Function.comp_def, hc, Option.isNone_none, Bool.true_and, probEvent_bind_eq_tsum,
            probEvent_pure, charge, splitCharge, ShrincsPrivateGuessing.charge, Nat.cast_one, one_mul]
          apply le_trans _ (digest_probability_le h)
          rw [probEvent_eq_tsum_ite]
          apply ENNReal.tsum_le_tsum
          intro a
          by_cases hh : covered h (parse a) <;> cases he : eligible q <;> simp [hh, he]

theorem bounded {α : Type} (h : History) (eligible : Query → Bool) (p : Program α) (b : Nat) (st : St)
    (bound : IsQueryBound p b (fun q n => charge q ≤ n) (fun q n => n - charge q)) :
    Pr[fun x => x.2.2 = true | (simulateQ (mon h eligible) p).run (st,false)] ≤ (b : ENNReal) * density h := by
  induction p using OracleComp.inductionOn generalizing b st with
  | pure x => simp
  | query_bind q k ih =>
    change charge q ≤ b ∧ ∀ a, IsQueryBound (k a) (b - charge q) _ _ at bound
    rw [simulateQ_query_bind, StateT.run_bind]
    change Pr[(fun x : α × St × Bool => x.2.2 = true) |
        (((fun x => (x.1,x.2,false || flag h eligible st.1 q x.1)) <$> (advance q).run st) >>= fun s => (simulateQ (mon h eligible) (k s.1)).run s.2)] ≤ _
    rw [bind_map_left]
    calc
      _ ≤ Pr[fun x => flag h eligible st.1 q x.1 = true | (advance q).run st] +
          ((b - charge q : Nat) : ENNReal) * density h := by
        apply probEvent_bind_le_probEvent_add
        intro x hx miss
        have hf : flag h eligible st.1 q x.1 = false := Bool.eq_false_iff.mpr miss
        simpa only [Function.comp_def, Bool.false_or, hf] using ih x.1 (b-charge q) x.2 (bound.2 x.1)
      _ ≤ (charge q : ENNReal) * density h + ((b - charge q : Nat) : ENNReal) * density h :=
        add_le_add (step h eligible q st) le_rfl
      _ = _ := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le bound.1]

/-- All unreprogrammed public H_msg draws during the actual marked candidate
game may be selected adaptively with the full signing tape exposed. -/
theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (Q n : Nat) (hn : n ≤ 2^40)
    (eligible : Query → Bool) :
    Pr[fun out => out.2.2 = true | (sample n >>= fun t =>
      (simulateQ (mon (history t) eligible) (ShrincsQueryCutoff.cut charge (game a) Q)).run ((∅,t),false))] ≤
      (Q : ENNReal) / 2^130 := by
  have he : expectedValue (sample n) (fun t => density (history t)) ≤ (2 : ENNReal)⁻¹^130 := by
    rw [← expectedValue_map (sample n) history density]
    have hl := ShrincsSecurityLifetimeTape.fields n
    change 𝒮[history <$> sample n] = _ at hl
    rw [expectedValue_congr (mx := history <$> sample n) (my := ShrincsSecurityOccupancyTape.sample n)
      (fun hist => by rw [probOutput_def, probOutput_def, hl])]
    exact ShrincsSecurityOccupancyTape.expected_density_le n hn
  calc
    _ ≤ (Q : ENNReal) * expectedValue (sample n) (fun t => density (history t)) := by
      rw [probEvent_bind_eq_tsum, expectedValue, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro t
      exact (mul_le_mul' le_rfl (bounded _ _ _ Q _ (ShrincsQueryCutoff.cut_bound charge (game a) Q))).trans_eq (mul_left_comm _ _ _)
    _ ≤ _ := by simpa only [div_eq_mul_inv, ENNReal.inv_pow] using mul_le_mul' (le_rfl : (Q : ENNReal) ≤ Q) he

/-- Erasing the reuse monitor and the unused tape suffix recovers the full
output and final cache of the candidate's adaptive programmed experiment. -/
theorem sample_projection {α : Type} (p : Program α) (n : Nat) (eligible : Query → Bool) :
    𝒮[sample n >>= fun t => (fun x => (x.1,x.2.1.1)) <$>
      (simulateQ (mon (history t) eligible) p).run ((∅,t),false)] =
      𝒮[(simulateQ ShrincsSecurityDigestAdaptive.programmed p).run ∅] := by
  rw [← ShrincsSecurityLifetimeTape.presample p ∅ n]
  apply congrArg
  apply bind_congr
  intro t
  rw [← erase, ← projection (history t) eligible p ((∅,t),false)]
  simp only [Functor.map_map]
  rfl

end ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage
#print axioms ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage.projection
#print axioms ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage.candidate
#print axioms ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage.sample_projection
