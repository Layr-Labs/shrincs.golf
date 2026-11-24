import ShrincsGolfCandidate.ShrincsSecurityPublicTrace
import ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage

/-! Preserve the full public call list and output/cache exactly when
front-loading the finite-lifetime tape. This puts the expected charges in one law. -/
namespace ShrincsGolfCandidate.ShrincsSecurityProgramTrace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityDigestAdaptive ShrincsSecurityPublicTrace ShrincsSecurityLifetimeTape
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

noncomputable def collect {α : Type} (p : Program α) : List Query → Program (α × List Query) :=
  OracleComp.construct (fun a qs => pure (a,qs)) (fun q _ rec qs => do let a ← liftM (Marked.query q); rec a (extend q qs)) p

theorem emit {σ α : Type} (impl : QueryImpl Marked (StateT σ ProbComp)) (p : Program α) (s : σ) (qs : List Query) :
    (fun r => ((r.1,r.2.2),r.2.1)) <$> (simulateQ (withTrace impl) p).run (s,qs) =
      (simulateQ impl (collect p qs)).run s := by
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure a => rfl
  | query_bind q k ih =>
    change _ = (simulateQ impl ((liftM (Marked.query q) : Program _) >>= fun a => collect (k a) (extend q qs))).run s
    rw [simulateQ_query_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind,map_bind]
    change ((((fun x => (x.1,x.2,extend q qs)) <$> (impl q).run s) >>= fun st =>
      (fun r => ((r.1,r.2.2),r.2.1)) <$> (simulateQ (withTrace impl) (k st.1)).run st.2)) =
      ((impl q).run s >>= fun x => (simulateQ impl (collect (k x.1) (extend q qs))).run x.2)
    rw [bind_map_left]
    apply bind_congr
    intro x; exact ih x.1 x.2 (extend q qs)

/-- Equality of complete recorded transcripts under the two samplings,
preserving final cache and return value with no bounds on the program. -/
theorem presample {α : Type} (p : Program α) (n : Nat) (c : Cache) (qs : List Query) :
    𝒮[sample n >>= fun t => (fun r => ((r.1,r.2.2),r.2.1.1)) <$>
      (simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance) p).run ((c,t),qs)] =
    𝒮[(fun r => ((r.1,r.2.2),r.2.1)) <$> (simulateQ (withTrace programmed) p).run (c,qs)] := by
  rw [emit,← ShrincsSecurityLifetimeTape.presample (collect p qs) c n]
  apply congrArg
  apply bind_congr
  intro t
  rw [←ShrincsSecurityProgrammedCoverage.erase (collect p qs) c t,← emit ShrincsSecurityProgrammedCoverage.advance p (c,t) qs]
  simp only [Functor.map_map]

theorem average {α : Type} (p : Program α) (n : Nat) (c : Cache) (qs : List Query) (f : List Query → ENNReal) :
    expectedValue (sample n) (fun t => expectedValue ((simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance) p).run ((c,t),qs)) (fun r => f r.2.2)) =
    expectedValue ((simulateQ (withTrace programmed) p).run (c,qs)) (fun r => f r.2.2) := by
  let proj (r : (α × List Query) × Cache) := f r.1.2
  have h := expectedValue_congr (mx:=sample n >>= fun t => (fun r => ((r.1,r.2.2),r.2.1.1)) <$>
      (simulateQ (withTrace ShrincsSecurityProgrammedCoverage.advance) p).run ((c,t),qs))
      (my:=(fun r => ((r.1,r.2.2),r.2.1)) <$> (simulateQ (withTrace programmed) p).run (c,qs))
    (fun a => by rw [probOutput_def,probOutput_def,presample]) proj
  simpa only [expectedValue_bind,expectedValue_map,proj] using h

end ShrincsGolfCandidate.ShrincsSecurityProgramTrace
#print axioms ShrincsGolfCandidate.ShrincsSecurityProgramTrace.average
