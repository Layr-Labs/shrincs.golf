import ShrincsGolfCandidate.ShrincsSecurityDigestAdaptive
import ShrincsGolfCandidate.ShrincsSecurityOccupancyTape

/-! Front-load an independent tape of raw signing rows into the full adaptive
programmed game. Later rows stay available without influencing earlier draws. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLifetimeTape
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame
open ShrincsSecurityDigestPrior ShrincsSecurityDigestAdaptive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

abbrev Row := BitVec 256 × BitVec 256

def draw : ProbComp Row := do
  let r ← $ᵗ BitVec 256
  let d ← $ᵗ BitVec 256
  return (r,d)

def sample : Nat → ProbComp (List Row)
  | 0 => pure []
  | n+1 => do
    let row ← draw
    let rest ← sample n
    return row :: rest

def install (c : Cache) (key : ShrincsSha2.Node × Message) (row : Row) : Cache :=
  (c.cacheQuery (.inr (.inr key.2)) row.1).cacheQuery (.inl (request key.1 key.2 row.1)) row.2

noncomputable def run {α : Type} (p : Program α) : Cache → List Row → ProbComp (α × Cache) :=
  OracleComp.construct (fun a c _ => pure (a,c)) (fun q _ rec c tape => match q with
    | .inl s => (ordinary false 0 s).run c >>= fun st => rec st.1 st.2 tape
    | .inr key =>
      if c (.inr (.inr key.2)) = none then match tape with
        | row :: rest => rec row (install c key row) rest
        | [] => draw >>= fun row => rec row (install c key row) []
      else (ShrincsSecurityDigestBudget.actual (.inr key)).run c >>= fun st => rec st.1 st.2 tape) p

private theorem congr_bind {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ x, 𝒮[f x] = 𝒮[g x]) : 𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  simp only [evalSPMF_bind]
  exact congrArg _ (funext h)

private theorem sample_unused {α : Type} (n : Nat) (x : α) :
    𝒮[sample n >>= fun _ => pure x] = 𝒮[(pure x : ProbComp α)] := by
  apply evalSPMF_ext
  intro y
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- The next stored row is consumed exactly at each previously unsigned
message. After the chosen tape is exhausted the handler resumes independent
sampling, so the equality holds even for over-lifetime or aborted executions. -/
theorem presample {α : Type} (p : Program α) (c : Cache) (n : Nat) :
    𝒮[sample n >>= fun tape => run p c tape] = 𝒮[(simulateQ programmed p).run c] := by
  induction p using OracleComp.inductionOn generalizing c n with
  | pure x =>
    change 𝒮[sample n >>= fun _ => pure (x,c)] = _
    simpa using sample_unused n (x,c)
  | query_bind q k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl s =>
      change 𝒮[sample n >>= fun tape => (ordinary false 0 s).run c >>= fun st => run (k st.1) st.2 tape] = _
      rw [evalSPMF_bind_bind_swap]
      apply congr_bind
      intro st
      exact ih st.1 st.2 n
    | inr key =>
      obtain ⟨root,m⟩ := key
      change _ = 𝒮[(programmed (.inr (root,m))).run c >>= fun st => (simulateQ programmed (k st.1)).run st.2]
      by_cases hf : c (.inr (.inr m)) = none
      · have repl := show (programmed (.inr (root,m))).run c =
            (draw >>= fun row => pure (row,install c (root,m) row)) by
          simp only [programmed, StateT.run, hf, if_true, ShrincsSecurityFirstDigest.programmed, draw, install, bind_assoc, pure_bind]
        rw [repl, bind_assoc]
        simp only [pure_bind]
        cases n with
        | zero =>
          simp only [sample, pure_bind]
          change 𝒮[(if c (.inr (.inr m)) = none then (draw >>= fun row => run (k row) (install c (root,m) row) []) else _)] = _
          rw [if_pos hf]
          apply congr_bind
          intro row
          simpa only [sample, pure_bind] using ih row (install c (root,m) row) 0
        | succ n =>
          simp only [sample, bind_assoc, pure_bind]
          apply congr_bind
          intro row
          change 𝒮[sample n >>= fun rest => if c (.inr (.inr m)) = none then run (k row) (install c (root,m) row) rest else _] = _
          simp only [hf, if_true]
          exact ih row (install c (root,m) row) n
      · change 𝒮[sample n >>= fun tape => if c (.inr (.inr m)) = none then _ else
            (ShrincsSecurityDigestBudget.actual (.inr (root,m))).run c >>= fun st => run (k st.1) st.2 tape] = _
        simp only [hf, if_false, programmed, StateT.run]
        rw [evalSPMF_bind_bind_swap]
        apply congr_bind
        intro st
        exact ih st.1 st.2 n

/-- The concrete row tape projects to precisely the independent position and
FORS-index history in the quantified occupancy theorem. -/
theorem fields (n : Nat) :
    𝒮[(List.map (fun row : Row => ShrincsSecurityDigestUniform.parse row.2)) <$> sample n] =
      𝒮[ShrincsSecurityOccupancyTape.sample n] := by
  induction n with
  | zero => simp [sample, ShrincsSecurityOccupancyTape.sample]
  | succ n ih =>
    let get := fun row : Row => ShrincsSecurityDigestUniform.parse row.2
    have rowLaw : 𝒮[get <$> draw] = 𝒮[$ᵗ ShrincsSecurityDigestUniform.Fields] := by
      trans 𝒮[ShrincsSecurityDigestUniform.parse <$> ($ᵗ BitVec 256)]
      · apply evalSPMF_ext
        intro x
        simp only [get, draw, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
          probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · exact ShrincsSecurityDigestUniform.fields_uniform
    have he : (List.map get <$> sample (n+1)) =
        ((get <$> draw) >>= fun f => (List.cons f) <$> (List.map get <$> sample n)) := by
      simp only [sample, map_bind, map_pure, bind_map_left, Functor.map_map, List.map_cons]
      simp only [map_eq_bind_pure_comp, Function.comp_def]
    change 𝒮[List.map get <$> sample (n+1)] = _
    rw [he, evalSPMF_bind, rowLaw]
    change 𝒮[$ᵗ ShrincsSecurityDigestUniform.Fields] >>= _ = _
    rw [ShrincsSecurityOccupancyTape.sample, evalSPMF_bind]
    apply congrArg
    funext row
    rw [evalSPMF_map]
    change (List.cons row <$> 𝒮[List.map (fun row : Row => ShrincsSecurityDigestUniform.parse row.2) <$> sample n]) = _
    rw [ih]
    change _ = 𝒮[ShrincsSecurityOccupancyTape.sample n >>= (pure ∘ List.cons row)]
    rw [← map_eq_bind_pure_comp, evalSPMF_map]

end ShrincsGolfCandidate.ShrincsSecurityLifetimeTape
#print axioms ShrincsGolfCandidate.ShrincsSecurityLifetimeTape.presample
#print axioms ShrincsGolfCandidate.ShrincsSecurityLifetimeTape.fields
