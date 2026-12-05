import ShrincsGolf

namespace ShrincsGolfCandidate.CompactKeygenBgs4.Transfer

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

abbrev replace (s : Submission) (kg : Riscv.Image) : Submission :=
  { s with image := fun | .keygen => kg | .sign => s.image .sign | .verify => s.image .verify }

def keygenResult (s : Submission) (sk : SecretKey) :
    OracleComp HashSpec (Option PublicKey × Nat) :=
  (fun r => (r.output, r.compressions)) <$> s.run .keygen sk

private theorem projected_bind {s : Submission} (sk : SecretKey) {α : Type}
    (k : Option PublicKey × Nat → OracleComp HashSpec α) :
    (keygenResult s sk >>= k) =
      (s.run .keygen sk >>= fun r => k (r.output, r.compressions)) := by
  simp only [keygenResult, bind_map_left]

private theorem projected_lift {s : Submission} (sk : SecretKey) {α : Type}
    (k : Option PublicKey × Nat → OracleComp World α) :
    ((liftM (keygenResult s sk) : OracleComp World _) >>= k) =
      ((liftM (s.run .keygen sk) : OracleComp World _) >>= fun r => k (r.output, r.compressions)) := by
  simp only [keygenResult, map_eq_bind_pure_comp, liftM_bind, liftM_pure, bind_assoc,
    Function.comp_def, pure_bind]

private theorem sign_eq (s : Submission) (kg : Riscv.Image) (i : Input s.sizes .sign) :
    (replace s kg).run .sign i = s.run .sign i := rfl

private theorem verify_eq (s : Submission) (kg : Riscv.Image) (i : Input s.sizes .verify) :
    (replace s kg).run .verify i = s.run .verify i := rfl

private theorem interact_eq (s : Submission) (kg : Riscv.Image) (sk : SecretKey)
    (a : Adversary s.sizes) (pk : PublicKey) :
    (replace s kg).interact sk a pk = s.interact sk a pk := rfl

private theorem checkForgery_eq (s : Submission) (kg : Riscv.Image) (pk : PublicKey)
    (log : SigningLog s.sizes) (f : Forgery s.sizes) :
    (replace s kg).checkForgery pk log f = s.checkForgery pk log f := rfl

private theorem honest_eq {s kg} (same : ∀ sk, keygenResult (replace s kg) sk = keygenResult s sk)
    (sk : SecretKey) (msg : Message) :
    (replace s kg).honest sk msg = s.honest sk msg := by
  let next (sub : Submission) (r : Option PublicKey × Nat) : OracleComp HashSpec HonestResult := do
    let charges := Function.update (fun _ : Program => 0) .keygen r.2
    let some pk := r.1 | return ⟨false, charges⟩
    let signed ← sub.run .sign (sk, msg)
    let charges := Function.update charges .sign signed.compressions
    let some sig := signed.output | return ⟨false, charges⟩
    let verified ← sub.run .verify (msg, pk, sig)
    return ⟨verified.output.isSome, Function.update charges .verify verified.compressions⟩
  have honest_form (sub : Submission) : sub.honest sk msg =
      (sub.run .keygen sk >>= fun r => next sub (r.output, r.compressions)) := by
    unfold Submission.honest
    apply bind_congr
    intro r
    cases r.output <;> rfl
  rw [honest_form, honest_form, ← projected_bind (s := replace s kg) sk (next (replace s kg)),
    ← projected_bind (s := s) sk (next s), same sk]
  apply bind_congr
  rintro ⟨_ | pk, blocks⟩
  · rfl
  · dsimp only [next]
    rw [sign_eq]
    apply bind_congr
    intro signed
    cases signed.output with
    | none => rfl
    | some sig =>
      dsimp only
      rw [verify_eq s kg (msg, pk, sig)]

private theorem every_eq {s kg} (same : ∀ sk, keygenResult (replace s kg) sk = keygenResult s sk)
    (sk : SecretKey) :
    (replace s kg).everyMessageSucceeds sk = s.everyMessageSucceeds sk := by
  unfold Submission.everyMessageSucceeds
  simp only [honest_eq same]

private theorem game_eq {s kg} (same : ∀ sk, keygenResult (replace s kg) sk = keygenResult s sk)
    (a : Adversary s.sizes) :
    (replace s kg).game a = s.game a := by
  unfold Submission.game
  congr 1
  funext sk
  let next (sub : Submission) (adv : Adversary sub.sizes)
      (r : Option PublicKey × Nat) : OracleComp World Bool := do
    let some pk := r.1 | return false
    let (final, log) ← sub.interact sk adv pk
    let some forgery := final | return false
    let forged ← liftM (sub.checkForgery pk log forgery)
    return decide log.WithinLifetime && forged
  calc
    _ = ((liftM ((replace s kg).run .keygen sk) : OracleComp World _) >>= fun r =>
        next (replace s kg) a (r.output, r.compressions)) := by
      apply bind_congr
      intro r
      cases r.output <;> rfl
    _ = ((liftM (s.run .keygen sk) : OracleComp World _) >>= fun r =>
        next s a (r.output, r.compressions)) := by
      rw [← projected_lift (s := replace s kg) sk (next (replace s kg) a),
        ← projected_lift (s := s) sk (next s a), same sk]
      apply bind_congr
      rintro ⟨_ | pk, blocks⟩
      · rfl
      · dsimp only [next]
        rw [interact_eq]
        apply bind_congr
        rintro ⟨_ | f, log⟩
        · rfl
        · dsimp only
          rw [checkForgery_eq s kg pk log f]
    _ = _ := by
      apply bind_congr
      intro r
      cases r.output <;> rfl

theorem certificate {s kg C}
    (same : ∀ sk, keygenResult (replace s kg) sk = keygenResult s sk)
    (base : Certificate s C) (admission : (replace s kg).Admission)
    (termination : ∀ h sk, (evalWithAnswerFn h ((replace s kg).run .keygen sk)).cycles < CYCLE_LIMIT) :
    Certificate (replace s kg) C where
  admission := admission
  completeness := by
    intro sk
    simpa only [every_eq same sk] using base.completeness sk
  compressionBudgets := by
    intro sk p budget hb
    simpa only [honest_eq same sk] using base.compressionBudgets sk p budget hb
  verificationCycles := base.verificationCycles
  verificationCycleLimit := base.verificationCycleLimit
  verificationCompressionLimit := base.verificationCompressionLimit
  security := by
    intro a Q hQ
    simpa only [Submission.securityExperiment, game_eq same a] using base.security a Q hQ
  termination := by
    intro h p i
    cases p with
    | keygen => exact termination h i
    | sign => exact base.termination h .sign i
    | verify => exact base.termination h .verify i

end ShrincsGolfCandidate.CompactKeygenBgs4.Transfer
