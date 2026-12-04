import ShrincsGolfCandidate.Bgs4.WidthTransferStep
namespace ShrincsGolfCandidate.Bgs4.WidthTranslate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Security Security.FiniteTable Security.BlindGame
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
open private simulateQ_fixed_liftM from ShrincsGolfCandidate.Bgs4.WidthReal

theorem fixed_game {programs : Programs ⟨2989⟩} {C : Compress} {D : Expand}
    (laws : Laws programs C D) (h : Hash) (adv : Adversary ⟨2989⟩) (Q : Nat) :
    Pr[fun r => r.1=true ∧ r.2≤Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | simulateQ (fixed h) (gameTrimmed WidthFull.projectedProgram Q (translated C D adv))] := by
  have hproj (m : ProbComp (Bool × Nat)) :
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] =
        Pr[= true | m >>= fun r => pure (r.1 && decide (r.2 ≤ Q))] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro ⟨b, u⟩
    by_cases hb : b = true ∧ u ≤ Q <;> simp [hb]
  rw [hproj]
  unfold game gameTrimmed gameTrimmedWithSk
  simp only [runFixed_bind, simulateQ_bind, bind_assoc]
  have hsk1 : runFixed h (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) 0 =
      ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure (sk, 0) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        runFixed h (liftM p : OracleComp World SecretKey) 0 = p >>= fun sk => pure (sk, 0) := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp [runFixed_pure]
      | query_bind q k ih =>
        rw [liftM_bind]
        change runFixed h ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) 0 = _
        rw [runFixed_query, bind_assoc]
        change (query (spec := unifSpec) q >>= fun v => runFixed h (liftM (k v)) 0) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  have hsk2 : simulateQ (fixed h) (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) =
      ($ᵗ SecretKey : ProbComp SecretKey) := by
    have hcomp : ∀ (p : ProbComp SecretKey),
        simulateQ (fixed h) (liftM p : OracleComp World SecretKey) = p := by
      intro p
      induction p using OracleComp.inductionOn with
      | pure a => simp
      | query_bind q k ih =>
        rw [liftM_bind]
        change simulateQ (fixed h) ((liftM (World.query (.inl q)) : OracleComp World _) >>= _) = _
        rw [simulateQ_bind, simulateQ_spec_query]
        change query (spec := unifSpec) q >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
        exact bind_congr fun v => ih v
    exact hcomp _
  rw [hsk1, hsk2, bind_assoc]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro sk
  apply mul_le_mul' le_rfl
  simp only [pure_bind, runFixed_liftM, simulateQ_fixed_liftM, Nat.zero_add]
  rw [← laws.key h sk]
  generalize hkgVal : (evalWithAnswerFn h (programs .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only [translated]
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    set u0 := calls h (programs .keygen sk)
    let km : (Option (Forgery ⟨2989⟩) × SigningLog ⟨2989⟩) × Nat → ProbComp Bool :=
      fun r =>
        match r.1.1 with
        | none => pure false
        | some forgery =>
            let chk := evalWithAnswerFn h (checkForgery programs pk r.1.2 forgery)
            let cv := calls h (checkForgery programs pk r.1.2 forgery)
            pure ((decide r.1.2.WithinLifetime && chk) && decide (r.2 + cv ≤ Q))
    let kt : Option (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes × Nat) → ProbComp Bool :=
      fun res =>
        match res with
        | none => pure false
        | some (none, _, _) => pure false
        | some (some forgery, log, remAfter) =>
            pure (evalWithAnswerFn h (verifyTrimmed WidthFull.projectedProgram pk log forgery remAfter))
    have hmid :
        Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
            signingOracle programs sk) (adv pk)).run) u0 >>= fun r =>
            km ((r.1.1, [] ++ r.1.2), r.2)] ≤
        Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk (push C (adv pk) (finish D)) Q (min Q LIFETIME) []) >>= kt] := by
      have hkgc := laws.keyCredit h sk
      apply fixed_interact laws h sk Q (adv pk) (finish D) u0 Q (min Q LIFETIME) [] [] km kt
        (by dsimp [u0];omega) (by simp) (by simp) rfl
      · intro fin logSuf uf huf hlen
        cases fin with
        | none => left;simp [km]
        | some forgery =>
          obtain ⟨m,s⟩ := forgery
          have hcv : calls h (checkForgery programs pk logSuf ⟨m,s⟩) =
              calls h (programs .verify (m,pk,s)) := by simp [checkForgery]
          have hchk : evalWithAnswerFn h (checkForgery programs pk logSuf ⟨m,s⟩) =
              ((evalWithAnswerFn h (programs .verify (m,pk,s))).isSome &&
                decide (¬ logSuf.Contains m s)) := by simp [checkForgery]
          by_cases hbud : uf + calls h (programs .verify (m,pk,s)) ≤ Q
          · cases hv : evalWithAnswerFn h (programs .verify (m,pk,s)) with
            | none => left;simp [km,hcv,hchk,hv]
            | some result =>
              cases result
              by_cases hfresh : logSuf.Contains m s
              · left;simp [km,hcv,hchk,hfresh]
              · right
                intro lf remf sf hlog hrem
                obtain ⟨w,hd,hc,hvalid⟩ := laws.sound h m pk s hv
                have hdlen := laws.expandCost h m s
                have hvlen := laws.longCost h m pk w
                have hremD : calls h (D m s) ≤ remf := by omega
                have hremV : calls h (WidthFull.projectedProgram .verify (m,pk,w)) ≤ remf-calls h (D m s) := by omega
                have hlFresh : ¬ lf.Contains m w := by
                  intro hh
                  exact hfresh (by simpa only [hlog,List.nil_append] using mapLog_contains C h lf hh hc)
                have hdTerm : simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk
                    (finish D (some ⟨m,s⟩)) remf sf lf) =
                    pure (some (some (⟨m,w⟩ : Forgery bgs4Sizes),lf,remf-calls h (D m s))) := by
                  unfold finish
                  rw [trimmed_hash _ _ _ _ _ _ _ _ hremD,hd]
                  rfl
                have hvTerm : evalWithAnswerFn h (verifyTrimmed WidthFull.projectedProgram pk lf
                    ⟨m,w⟩ (remf-calls h (D m s))) = true := by
                  unfold verifyTrimmed
                  rw [evalWithAnswerFn_bind,eval_cut_hash_of_le _ _ _ hremV,hvalid]
                  simp [hlFresh]
                have hlen' : logSuf.length ≤ LIFETIME := by simpa using hlen
                simp [km,kt,hcv,hchk,hv,hfresh,hbud,hdTerm,hvTerm,hlen']
          · left;simp [km,hcv,hbud]
      · intro fin logSuf uf hbad
        cases fin with
        | none => simp [km]
        | some forgery =>
          simp only [km, List.nil_append]
          rcases hbad with hQlt | hLlt
          · have : ¬ (uf + calls h (checkForgery programs pk logSuf forgery) ≤ Q) := by omega
            simp [this]
          · have : ¬ logSuf.WithinLifetime := by unfold SigningLog.WithinLifetime; simp at hLlt; omega
            simp [this]
    refine le_trans (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_))
      (le_trans hmid (le_of_eq (congrArg (fun m => Pr[= true | m]) ?_)))
    · unfold interact
      apply bind_congr; intro ⟨⟨fin, log⟩, uf⟩
      cases fin with
      | none => simp [km, runFixed_pure]
      | some forgery =>
        simp only [km, List.nil_append, runFixed_bind, runFixed_liftM, runFixed_pure, pure_bind]
    · apply bind_congr; intro res
      cases res with
      | none => simp [kt]
      | some p =>
        rcases p with ⟨fin, log, remAfter⟩
        cases fin with
        | none => simp [kt]
        | some forgery => simp [kt, simulateQ_fixed_liftM]

/-- The real public experiment is bounded by the trimmed projected scheme plus explicit
deterministic encoders run as part of the translated adversary. Both use the same oracle. -/
theorem public_le_trimmed {programs : Programs ⟨2989⟩} {C : Compress} {D : Expand}
    (laws : Laws programs C D) (adv : Adversary ⟨2989⟩) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed WidthFull.projectedProgram Q (translated C D adv))).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted]
  have hEv := (probEvent_eq_eq_probOutput
    ((simulateQ shared (gameTrimmed WidthFull.projectedProgram Q (translated C D adv))).run' ∅) true).symm
  rw [hEv]
  exact shared_event_le (count (game programs adv) 0) (gameTrimmed WidthFull.projectedProgram Q (translated C D adv))
    (fun r => r.1=true ∧ r.2≤Q) (fun b => b=true) (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_game laws h adv Q)

theorem ideal_secure {programs : Programs ⟨2989⟩} {C : Compress} {D : Expand}
    (laws : Laws programs C D) : IdealSecure programs := by
  intro adv Q _
  let a := translated C D adv
  have hb := WidthCount.blind_bound_domain (mFts:=M_FTS) (mWots:=M_WOTS) a Q
    (WidthFull.projectedDomain Q a) (WidthCouple.fullDomain_projectedDomain Q a)
  have hsame (st : BlindState M_FTS M_WOTS) (ω : FullSecrets M_FTS M_WOTS) :
      blindBad st (WidthCouple.extend st ω) = blindBad st (extendSecrets st ω) :=
    WidthCount.bad_congr st rfl rfl rfl rfl
  have hc := WidthCouple.detached_le_blind (mFts := M_FTS) (mWots := M_WOTS) a Q
  simp only [hsame] at hc
  exact (public_le_trimmed laws adv Q).trans ((WidthDetach.trimmed_le_detached_shared a Q).trans (hc.trans hb))

end ShrincsGolfCandidate.Bgs4.WidthTranslate
#print axioms ShrincsGolfCandidate.Bgs4.WidthTranslate.ideal_secure
