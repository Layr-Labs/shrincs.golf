import ShrincsGolf
import ShrincsGolfCandidate.V3.SecTransfer
import VCVio.OracleComp.SimSemantics.Append

/-! Replacing the key-generation image by one with the same outputs, compressions and hash calls
    preserves every certificate obligation. Generic in the submission; adapted from the V3
    `KeygenReplacement`/`KeygenTransfer` modules (shrincs.golf PR #251 lineage). -/

namespace ShrincsGolfCandidate.CompactKeygen2928.Transfer
open ShrincsGolfCandidate.V3
open ShrincsGolf

def replace (s : Submission) (kg : Riscv.Image) : Submission :=
  { s with image := fun | .keygen => kg | .sign => s.image .sign | .verify => s.image .verify }

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist SecTransfer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Equivalent (s : Submission) (kg : Riscv.Image) : Prop where
  output : ∀ h sk, (evalWithAnswerFn h ((replace s kg).run .keygen sk)).output =
    (evalWithAnswerFn h (s.run .keygen sk)).output
  compressions : ∀ h sk, (evalWithAnswerFn h ((replace s kg).run .keygen sk)).compressions =
    (evalWithAnswerFn h (s.run .keygen sk)).compressions
  calls : ∀ h sk, SecTransfer.calls h ((replace s kg).run .keygen sk) =
    SecTransfer.calls h (s.run .keygen sk)

private theorem sign_eq (s : Submission) (kg : Riscv.Image) (i : Input s.sizes .sign) :
    (replace s kg).run .sign i = s.run .sign i := rfl

private theorem verify_eq (s : Submission) (kg : Riscv.Image) (i : Input s.sizes .verify) :
    (replace s kg).run .verify i = s.run .verify i := rfl

private theorem interact_eq (s : Submission) (kg : Riscv.Image) (sk : SecretKey)
    (a : Adversary s.sizes) (pk : PublicKey) :
    (replace s kg).interact sk a pk = s.interact sk a pk := rfl

private theorem check_eq (s : Submission) (kg : Riscv.Image) (pk : PublicKey)
    (l : SigningLog s.sizes) (f : Forgery s.sizes) :
    (replace s kg).checkForgery pk l f = s.checkForgery pk l f := rfl

private theorem honest {s kg} (same : Equivalent s kg) (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h ((replace s kg).honest sk m) = evalWithAnswerFn h (s.honest sk m) := by
  simp only [Submission.honest, evalWithAnswerFn_bind, same.output, same.compressions, sign_eq, verify_eq]
  cases (evalWithAnswerFn h (s.run .keygen sk)).output with
  | none => rfl
  | some pk =>
    simp only [evalWithAnswerFn_bind]
    cases (evalWithAnswerFn h (s.run .sign (sk, m))).output <;> rfl

private theorem every {s kg} (same : Equivalent s kg) (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h ((replace s kg).everyMessageSucceeds sk) =
      evalWithAnswerFn h (s.everyMessageSucceeds sk) := by
  let loop (sub : Submission) (ms : List Message) (ok : Bool) := forIn ms ok fun m yes => do
    let r ← sub.honest sk m
    pure (ForInStep.yield (yes && r.success))
  have eq (ms : List Message) (ok : Bool) :
      evalWithAnswerFn h (loop (replace s kg) ms ok) = evalWithAnswerFn h (loop s ms ok) := by
    induction ms generalizing ok with
    | nil => rfl
    | cons x xs ih =>
      simp only [loop, List.forIn_cons, evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest same]
      exact ih _
  simpa only [Submission.everyMessageSucceeds, bind_pure, loop] using eq Finset.univ.toList true

private theorem fixed_hash_lift {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (SecTransfer.fixed h) (liftM p : OracleComp World α) =
      pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    rw [liftM_bind, simulateQ_bind, evalWithAnswerFn_bind]
    change ((simulateQ (SecTransfer.fixed h) (liftM (World.query (.inr q)))) >>= _) = _
    rw [simulateQ_spec_query]
    change (pure (h q) >>= _) = _
    simpa only [pure_bind, show evalWithAnswerFn h (liftM (HashSpec.query q)) = h q from simulateQ_spec_query h q] using ih (h q)

private theorem random_ext {α : Type} (p q : OracleComp HashSpec α)
    (eq : ∀ h, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[withRandomOracle p] = 𝒮[withRandomOracle q] := by
  have law := shared_ext (liftM p : OracleComp World α) (liftM q : OracleComp World α)
    (fun h => by rw [fixed_hash_lift, fixed_hash_lift, eq h])
  simpa only [shared, QueryImpl.simulateQ_add_liftM_right, withRandomOracle] using law

private theorem fixed_game {s kg} (same : Equivalent s kg) (h : Hash) (a : Adversary s.sizes) :
    fixedRun h ((replace s kg).game a) = fixedRun h (s.game a) := by
  unfold Submission.game
  rw [fixedRun_bind, fixedRun_bind]
  congr 1
  funext sk
  rw [fixedRun_bind, fixedRun_bind]
  funext u
  change StateT.run (_ >>= _) u = StateT.run (_ >>= _) u
  simp only [StateT.run_bind, fixedRun_lift, pure_bind, same.output, same.calls, interact_eq, check_eq]
  cases (evalWithAnswerFn h (s.run .keygen sk)).output with
  | none => rfl
  | some pk =>
    congr 2
    apply bind_congr
    rintro ⟨(_ | f), log⟩ <;> rfl

private theorem game_law {s kg} (same : Equivalent s kg) (a : Adversary s.sizes) :
    𝒮[(replace s kg).securityExperiment a] = 𝒮[s.securityExperiment a] := by
  classical
  let p := (replace s kg).game a
  let q := s.game a
  let D := footprint (count p 0) ∪ footprint (count q 0)
  change 𝒮[(simulateQ countedOracle p).run.run' ∅] = 𝒮[(simulateQ countedOracle q).run.run' ∅]
  rw [counted_eager p D Finset.subset_union_left, counted_eager q D Finset.subset_union_right]
  apply evalSPMF_bind_congr'
  intro table
  exact congrArg (fun t => 𝒮[StateT.run t 0]) (fixed_game same (extend D ∅ table) a)

theorem certificate {s kg C} (same : Equivalent s kg) (base : Certificate s C)
    (admission : (replace s kg).Admission)
    (termination : ∀ h sk, (evalWithAnswerFn h ((replace s kg).run .keygen sk)).cycles < CYCLE_LIMIT) :
    Certificate (replace s kg) C where
  admission := admission
  completeness := by
    intro sk
    have eq := random_ext _ _ (fun h => every same h sk)
    simpa only [probOutput_def, eq] using base.completeness sk
  compressionBudgets := by
    intro sk program budget hb
    have eq := evalSPMF_bind_congr' ($ᵗ Message : ProbComp Message)
      (fun msg => random_ext _ _ (fun h => honest same h sk msg))
    simpa only [expectedValue_def, probOutput_def, eq] using base.compressionBudgets sk program budget hb
  verificationCycles := base.verificationCycles
  verificationCycleLimit := base.verificationCycleLimit
  verificationCompressionLimit := base.verificationCompressionLimit
  security := by
    intro a Q hQ
    simpa only [probEvent_def, game_law same a] using base.security a Q hQ
  termination := by
    intro h p i
    cases p with
    | keygen => exact termination h i
    | sign => exact base.termination h .sign i
    | verify => exact base.termination h .verify i

end ShrincsGolfCandidate.CompactKeygen2928.Transfer
