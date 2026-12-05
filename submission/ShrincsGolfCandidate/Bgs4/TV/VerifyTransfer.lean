import ShrincsGolf

/-!
# Replacing the verifier image

`replace s vr` keeps key generation and signing of `s` and runs `vr` as the verifier.  If the
replacement verifier has the same projected behaviour (acceptance bit and compression count, as
oracle computations) as the original one, every `Certificate` field transfers; the three
verifier-only fields (cycles, compression limit, termination) are supplied for the new image.
Mirrors `CompactKeygenBgs4.Transfer`.
-/

namespace ShrincsGolfCandidate.Bgs4.TV.VerifyTransfer

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

abbrev replace (s : Submission) (vr : Riscv.Image) : Submission :=
  { s with image := fun | .keygen => s.image .keygen | .sign => s.image .sign | .verify => vr }

def verifyResult (s : Submission) (i : Input s.sizes .verify) :
    OracleComp HashSpec (Bool × Nat) :=
  (fun r => (r.output.isSome, r.compressions)) <$> s.run .verify i

private theorem projected_bind {s : Submission} (i : Input s.sizes .verify) {α : Type}
    (k : Bool × Nat → OracleComp HashSpec α) :
    (verifyResult s i >>= k) =
      (s.run .verify i >>= fun r => k (r.output.isSome, r.compressions)) := by
  simp only [verifyResult, bind_map_left]

private theorem keygen_eq (s : Submission) (vr : Riscv.Image) (i : Input s.sizes .keygen) :
    (replace s vr).run .keygen i = s.run .keygen i := rfl

private theorem sign_eq (s : Submission) (vr : Riscv.Image) (i : Input s.sizes .sign) :
    (replace s vr).run .sign i = s.run .sign i := rfl

private theorem interact_eq (s : Submission) (vr : Riscv.Image) (sk : SecretKey)
    (a : Adversary s.sizes) (pk : PublicKey) :
    (replace s vr).interact sk a pk = s.interact sk a pk := rfl

private theorem checkForgery_eq {s vr}
    (same : ∀ i, verifyResult (replace s vr) i = verifyResult s i) (pk : PublicKey)
    (log : SigningLog s.sizes) (f : Forgery s.sizes) :
    (replace s vr).checkForgery pk log f = s.checkForgery pk log f := by
  have form (sub : Submission) (lg : SigningLog sub.sizes) (fg : Forgery sub.sizes) :
      sub.checkForgery pk lg fg =
        (verifyResult sub (fg.message, pk, fg.signature) >>= fun r =>
          pure (r.1 && decide (¬ lg.Contains fg.message fg.signature))) := by
    rw [projected_bind]; rfl
  rw [form, form s, same]

private theorem honest_eq {s vr} (same : ∀ i, verifyResult (replace s vr) i = verifyResult s i)
    (sk : SecretKey) (msg : Message) :
    (replace s vr).honest sk msg = s.honest sk msg := by
  unfold Submission.honest
  rw [keygen_eq]
  apply bind_congr
  intro kg
  cases kg.output with
  | none => rfl
  | some pk =>
    dsimp only
    rw [sign_eq]
    apply bind_congr
    intro sg
    cases sg.output with
    | none => rfl
    | some sig =>
      dsimp only
      have h := same (msg, pk, sig)
      have form (sub : Submission) (c : Program → Nat) (i : Input sub.sizes .verify) :
          (sub.run .verify i >>= fun v =>
              (pure ⟨v.output.isSome, Function.update c .verify v.compressions⟩ :
                OracleComp HashSpec HonestResult)) =
            (verifyResult sub i >>= fun r => pure ⟨r.1, Function.update c .verify r.2⟩) := by
        rw [projected_bind]
      exact (form (replace s vr) _ (msg, pk, sig)).trans ((congrArg (· >>= _) h).trans (form s _ (msg, pk, sig)).symm)

private theorem every_eq {s vr} (same : ∀ i, verifyResult (replace s vr) i = verifyResult s i)
    (sk : SecretKey) :
    (replace s vr).everyMessageSucceeds sk = s.everyMessageSucceeds sk := by
  unfold Submission.everyMessageSucceeds
  simp only [honest_eq same]

private theorem game_eq {s vr} (same : ∀ i, verifyResult (replace s vr) i = verifyResult s i)
    (a : Adversary s.sizes) :
    (replace s vr).game a = s.game a := by
  unfold Submission.game
  congr 1
  funext sk
  rw [keygen_eq]
  apply bind_congr
  intro kg
  cases kg.output with
  | none => rfl
  | some pk =>
    dsimp only
    rw [interact_eq]
    apply bind_congr
    rintro ⟨_ | f, log⟩
    · rfl
    · dsimp only
      rw [checkForgery_eq same pk log f]

theorem certificate {s vr C}
    (same : ∀ i, verifyResult (replace s vr) i = verifyResult s i)
    (base : Certificate s C) (admission : (replace s vr).Admission)
    (cycles : (replace s vr).VerificationCycles C)
    (compressionLimit : (replace s vr).VerificationCompressionLimit)
    (termination : ∀ h i, (evalWithAnswerFn h ((replace s vr).run .verify i)).cycles < CYCLE_LIMIT) :
    Certificate (replace s vr) C where
  admission := admission
  completeness := by
    intro sk
    simpa only [every_eq same sk] using base.completeness sk
  compressionBudgets := by
    intro sk p budget hb
    simpa only [honest_eq same sk] using base.compressionBudgets sk p budget hb
  verificationCycles := cycles
  verificationCycleLimit := base.verificationCycleLimit
  verificationCompressionLimit := compressionLimit
  security := by
    intro a Q hQ
    simpa only [Submission.securityExperiment, game_eq same a] using base.security a Q hQ
  termination := by
    intro h p i
    cases p with
    | keygen => exact base.termination h .keygen i
    | sign => exact base.termination h .sign i
    | verify => exact termination h i

end ShrincsGolfCandidate.Bgs4.TV.VerifyTransfer
