import ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer
import ShrincsGolfCandidate.ShrincsSecurityProgrammedCoverage

/-! Presample the signing rows together with the first public-cache overwrite
flag. This preserves both game hops on a single lifetime-tape experiment. -/
namespace ShrincsGolfCandidate.ShrincsSecurityTapeMonitor
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame
open ShrincsSecurityDigestBudget ShrincsSecurityDigestAdaptive ShrincsSecurityDigestCoupled
open ShrincsSecurityLifetimeTape
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

noncomputable def run {α : Type} (p : Program α) : Cache → List Row → Bool → ProbComp (α × Cache × Bool) :=
  OracleComp.construct (fun a c _ b => pure (a,c,b)) (fun q _ rec c tape b => match q with
    | .inl w => (ordinary false 0 w).run c >>= fun st => rec st.1 st.2 tape b
    | .inr key =>
      if c (.inr (.inr key.2)) = none then match tape with
        | row :: rest => rec row (install c key row) rest (b || mismatch c (.inr key) row)
        | [] => draw >>= fun row => rec row (install c key row) [] (b || mismatch c (.inr key) row)
      else (actual (.inr key)).run c >>= fun st => rec st.1 st.2 tape (b || mismatch c (.inr key) st.1)) p

private theorem cbind {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ x, 𝒮[f x] = 𝒮[g x]) : 𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  simp only [evalSPMF_bind]
  exact congrArg _ (funext h)

theorem presample {α : Type} (p : Program α) (c : Cache) (n : Nat) (b : Bool) :
    𝒮[sample n >>= fun tape => run p c tape b] = 𝒮[(simulateQ annotated p).run (c,b)] := by
  induction p using OracleComp.inductionOn generalizing c n b with
  | pure a =>
    change 𝒮[sample n >>= fun _ => pure (a,c,b)] = 𝒮[pure (a,c,b)]
    apply evalSPMF_ext
    intro x
    simp only [probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul]
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind]
    change _ = 𝒮[(((fun x => (x.1,x.2,b || mismatch c q x.1)) <$> (programmed q).run c) >>= fun x => (simulateQ annotated (k x.1)).run x.2)]
    rw [bind_map_left]
    cases q with
    | inl w =>
      change 𝒮[sample n >>= fun tape => (ordinary false 0 w).run c >>= fun st => run (k st.1) st.2 tape b] = _
      rw [evalSPMF_bind_bind_swap]
      apply cbind
      intro st
      simpa only [Function.comp_def,mismatch,Bool.or_false] using ih st.1 st.2 n b
    | inr key =>
      obtain ⟨root,m⟩ := key
      by_cases hf : c (.inr (.inr m)) = none
      · have repl : (programmed (.inr (root,m))).run c =
            (draw >>= fun row => pure (row,install c (root,m) row)) := by
          simp only [programmed,StateT.run,hf,if_true,ShrincsSecurityFirstDigest.programmed,draw,install,bind_assoc,pure_bind]
        rw [repl,bind_assoc]; simp only [pure_bind,Function.comp_apply]
        cases n with
        | zero =>
          simp only [sample,pure_bind]
          change 𝒮[if c (.inr (.inr m))=none then draw >>= (fun row => run (k row) (install c (root,m) row) [] (b || mismatch c (.inr (root,m)) row)) else _] = _
          simp only [hf,if_true]
          apply cbind; intro row
          simpa only [sample,pure_bind] using ih row (install c (root,m) row) 0 (b || mismatch c (.inr (root,m)) row)
        | succ n =>
          simp only [sample,bind_assoc,pure_bind]
          apply cbind; intro row
          change 𝒮[sample n >>= fun rest => if c (.inr (.inr m))=none then run (k row) (install c (root,m) row) rest (b || mismatch c (.inr (root,m)) row) else _] = _
          simp only [hf,if_true]
          exact ih row (install c (root,m) row) n (b || mismatch c (.inr (root,m)) row)
      · change 𝒮[sample n >>= fun tape => if c (.inr (.inr m))=none then _ else
          (actual (.inr (root,m))).run c >>= fun st => run (k st.1) st.2 tape (b || mismatch c (.inr (root,m)) st.1)] = _
        simp only [hf,if_false,programmed,StateT.run,Function.comp_apply]
        rw [evalSPMF_bind_bind_swap]
        apply cbind; intro st
        exact ih st.1 st.2 n (b || mismatch c (.inr (root,m)) st.1)

/-- The actual functional game now transfers to a single joint distribution
with the sampled signing tape, hidden key, output and both monitored flags. -/
theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (Q n : Nat) :
    Pr[fun r => r.1=true ∧ r.2≤Q | ShrincsSecurityGame.experiment (ShrincsContract.program ShrincsMachine.publicSeed) a] ≤
    Pr[fun r => (r.1.1=some true ∨ r.1.2=true) ∨ r.2.2=true | (sample n >>= fun tape => ($ᵗ SecretKey) >>= fun key =>
      run (ShrincsSecurityMarkedTransfer.observe key (ShrincsQueryCutoff.cut charge (game a) Q) false) ∅ tape false)] := by
  apply (ShrincsSecurityMarkedTransfer.candidate a Q).trans_eq
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
  apply tsum_congr
  intro key
  rw [probEvent_def,probEvent_def,presample]

end ShrincsGolfCandidate.ShrincsSecurityTapeMonitor
#print axioms ShrincsGolfCandidate.ShrincsSecurityTapeMonitor.candidate
