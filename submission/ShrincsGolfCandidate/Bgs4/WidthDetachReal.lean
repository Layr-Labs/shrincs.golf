import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthDetachReject
import ShrincsGolfCandidate.Bgs4.WidthDetachReach
import ShrincsGolfCandidate.Bgs4.WidthTargets
import ShrincsGolfCandidate.Bgs4.WidthHonest
import ShrincsGolfCandidate.Bgs4.WidthFullSign

namespace ShrincsGolfCandidate.Bgs4.WidthDetach
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered)
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw extend
open WidthFull
private theorem simulateQ_fixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    change simulateQ (fixed h) ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    change pure (h q) >>= (fun v => simulateQ (fixed h) (liftM (k v))) = _
    rw [pure_bind, ih]
    rfl

private theorem interactTrimmed_pure {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (a : α) (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk (pure a) rem srem log = pure (some (a, log, rem)) := rfl

private theorem interactTrimmed_query {α : Type} (programs : Programs bgs4Sizes) (sk : SecretKey)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (log : SigningLog bgs4Sizes) :
    interactTrimmed programs sk
        ((liftM ((World + SigningSpec bgs4Sizes).query q) :
            OracleComp (World + SigningSpec bgs4Sizes) ((World + SigningSpec bgs4Sizes).Range q)) >>= k)
        rem srem log =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            interactTrimmed programs sk (k x) rem srem log
      | .inl (.inr hq) =>
          if rem = 0 then pure none
          else (liftM (World.query (.inr hq)) : OracleComp World _) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) srem log
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure none
          else liftM (programs .sign (sk, msg)) >>= fun ans =>
            interactTrimmed programs sk (k ans) (rem - 1) (srem - 1) (log ++ [⟨msg, ans⟩]) := by
  cases q with
  | inl wq => cases wq <;> rfl
  | inr msg => rfl

theorem fixed_interact_real_le_detached {α : Type} {mFts mWots : Nat}
    (programs : Programs bgs4Sizes) (ω : FullSecrets mFts mWots) (base : Hash)
    (hsignEq : ∀ msg, evalWithAnswerFn (WidthFull.addressedTable base ω) (programs .sign (ω.sk, msg)) = WidthFull.signPlanted ω msg)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, DetInv ω st → BadInv ω base st →
      ∀ (kReal : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool)
        (kDet : Option (α × Nat) × DetState → ProbComp Bool),
      (∀ res st', DetInv ω st' → BadInv ω base st' →
        (st'.badNow = false → Pr[= true | kReal (res.map fun x => (x.1, st'.log, x.2))] ≤ Pr[= true | kDet (res, st')]) ∧
        (st'.badNow = true → Pr[= true | kDet (res, st')] = 1)) →
      Pr[= true | simulateQ (fixed (WidthFull.addressedTable base ω)) (interactTrimmed programs ω.sk p rem srem st.log) >>= kReal] ≤
      Pr[= true | simulateQ (fixed base) (detachedInteractRaw ω p rem srem st) >>= kDet] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hdi hbi kReal kDet hk
    rw [interactTrimmed_pure, detachedInteract_pureRaw]
    simp only [simulateQ_pure, pure_bind]
    by_cases hnb : st.badNow = false
    · exact (hk (some (a, rem)) st hdi hbi).1 hnb
    · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
      rw [(hk (some (a, rem)) st hdi hbi).2 hbt]; exact probOutput_le_one
  | query_bind q k ih =>
    intro rem srem st hdi hbi kReal kDet hk
    rw [interactTrimmed_query, detachedInteract_queryRaw]
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only
        rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
        simp only [fixed, bind_assoc]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x rem srem st hdi hbi kReal kDet hk)
      | inr hq =>
        dsimp only
        by_cases h0 : rem = 0
        · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
          by_cases hnb : st.badNow = false
          · exact (hk none st hdi hbi).1 hnb
          · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
            rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
        · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          simp only [fixed, pure_bind]
          unfold detachedQueryRaw
          cases hal : allowedAnsRaw ω st hq with
          | some ans =>
            have hfo := allowed_eq_addressed ω base st hal
            rw [hfo, simulateQ_pure, pure_bind]
            exact ih ans (rem - 1) srem st hdi hbi kReal kDet hk
          | none =>
            simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind]
            obtain ⟨hstep, hbi1, hsd1, hsw1, hsm1, hlg1⟩ := recordBadDet_step ω base st hbi hq hal
            set st1 := recordBadDetRaw ω st hq (base hq)
            have hdi1 : DetInv ω st1 := ⟨hsd1 ▸ hsw1 ▸ hdi.hcons, hsw1 ▸ hdi.hswRaw, hsm1 ▸ hlg1 ▸ hdi.hmsgs⟩
            by_cases hnb1 : st1.badNow = false
            · have hfo : WidthFull.addressedTable base ω hq = base hq := (hstep hnb1).2
              rw [hfo, ← hlg1]
              exact ih (base hq) (rem - 1) srem st1 hdi1 hbi1 kReal kDet hk
            · have hbt1 : st1.badNow = true := by cases h : st1.badNow <;> simp [h] at hnb1 ⊢
              -- Once st1.badNow = true, detachedInteractRaw ALWAYS finishes with badNow = true, so RHS = 1!
              have hbadStay : ∀ {β : Type} (p' : OracleComp (World + SigningSpec bgs4Sizes) β)
                  (r0 s0 : Nat) (s : DetState), DetInv ω s → BadInv ω base s → s.badNow = true →
                  ∀ r' ∈ support (simulateQ (fixed base) (detachedInteractRaw ω p' r0 s0 s)),
                    DetInv ω r'.2 ∧ BadInv ω base r'.2 ∧ r'.2.badNow = true := by
                intro β p'
                induction p' using OracleComp.inductionOn with
                | pure a =>
                  intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
                  rw [detachedInteract_pureRaw, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                  subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                | query_bind q0 k0 ih0 =>
                  intro r0 s0 s hdi0 hbi0 hbt0 r' hr'
                  rw [detachedInteract_queryRaw] at hr'
                  cases q0 with
                  | inl qW0 =>
                    cases qW0 with
                    | inl coin0 =>
                      dsimp only at hr'
                      rw [simulateQ_bind, simulateQ_spec_query] at hr'
                      simp only [fixed] at hr'
                      rw [mem_support_bind_iff] at hr'; rcases hr' with ⟨x, _, hkx⟩
                      exact ih0 x r0 s0 s hdi0 hbi0 hbt0 r' hkx
                    | inr hq0 =>
                      dsimp only at hr'
                      by_cases hr0 : r0 = 0
                      · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                        subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                      · rw [if_neg hr0, simulateQ_bind] at hr'
                        unfold detachedQueryRaw at hr'
                        cases hal0 : allowedAnsRaw ω s hq0 with
                        | some a0 =>
                          rw [hal0, simulateQ_pure, pure_bind] at hr'
                          exact ih0 a0 (r0 - 1) s0 s hdi0 hbi0 hbt0 r' hr'
                        | none =>
                          rw [hal0] at hr'
                          simp only [simulateQ_bind, simulateQ_spec_query, fixed, simulateQ_pure, pure_bind] at hr'
                          obtain ⟨hs0', hbi0', hsd0', hsw0', hsm0', hlg0'⟩ := recordBadDet_step ω base s hbi0 hq0 hal0
                          have hdi0' : DetInv ω (recordBadDetRaw ω s hq0 (base hq0)) :=
                            ⟨hsd0' ▸ hsw0' ▸ hdi0.hcons, hsw0' ▸ hdi0.hswRaw, hsm0' ▸ hlg0' ▸ hdi0.hmsgs⟩
                          have hbt0' : (recordBadDetRaw ω s hq0 (base hq0)).badNow = true := by
                            cases hb : (recordBadDetRaw ω s hq0 (base hq0)).badNow
                            · exact absurd (hs0' hb).1 (by rw [hbt0]; decide)
                            · rfl
                          exact ih0 (base hq0) (r0 - 1) s0 _ hdi0' hbi0' hbt0' r' hr'
                  | inr msg0 =>
                    dsimp only at hr'
                    by_cases hr0 : r0 = 0 ∨ s0 = 0
                    · rw [if_pos hr0, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr'
                      subst hr'; exact ⟨hdi0, hbi0, hbt0⟩
                    · rw [if_neg hr0] at hr'
                      obtain ⟨hdi0', hbi0', _⟩ := detInv_signStepDet ω base s hdi0 hbi0 msg0
                      have hbt0' : (signStepDetRaw ω s msg0).2.badNow = true := by
                        rw [signStepDet_badNow]; exact hbt0
                      exact ih0 _ (r0 - 1) (s0 - 1) _ hdi0' hbi0' hbt0' r' hr'
              have hrhsOne : Pr[= true | simulateQ (fixed base) (detachedInteractRaw ω (k (base hq)) (rem - 1) srem st1) >>= kDet] = 1 := by
                rw [probOutput_bind_eq_tsum]
                have hpt : ∀ r', Pr[= r' | simulateQ (fixed base) (detachedInteractRaw ω (k (base hq)) (rem - 1) srem st1)] * Pr[= true | kDet r'] =
                    Pr[= r' | simulateQ (fixed base) (detachedInteractRaw ω (k (base hq)) (rem - 1) srem st1)] := by
                  intro r'
                  by_cases hr' : r' ∈ support (simulateQ (fixed base) (detachedInteractRaw ω (k (base hq)) (rem - 1) srem st1))
                  · obtain ⟨hdi', hbi', hbt'⟩ := hbadStay (k (base hq)) (rem - 1) srem st1 hdi1 hbi1 hbt1 r' hr'
                    rw [(hk r'.1 r'.2 hdi' hbi').2 hbt', mul_one]
                  · rw [probOutput_eq_zero _ r' hr', zero_mul]
                simp_rw [hpt]
                exact tsum_probOutput_of_probFailure_zero _ (by simp)
              rw [hrhsOne]; exact probOutput_le_one
    | inr msg =>
      dsimp only
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, if_pos h0, simulateQ_pure, simulateQ_pure, pure_bind, pure_bind]
        by_cases hnb : st.badNow = false
        · exact (hk none st hdi hbi).1 hnb
        · have hbt : st.badNow = true := by cases h : st.badNow <;> simp [h] at hnb ⊢
          rw [(hk none st hdi hbi).2 hbt]; exact probOutput_le_one
      · rw [if_neg h0, if_neg h0, simulateQ_bind, simulateQ_fixed_liftM, pure_bind]
        rw [hsignEq msg]
        obtain ⟨hdi1, hbi1, hlg1⟩ := detInv_signStepDet ω base st hdi hbi msg
        rw [← hlg1, ← signStepDet_fstRaw ω st msg]
        exact ih (signStepDetRaw ω st msg).1 (rem - 1) (srem - 1) (signStepDetRaw ω st msg).2 hdi1 hbi1 kReal kDet hk

theorem fixed_realOnSecrets_le_detached_aux {mFts mWots : Nat}
    (programs : Programs bgs4Sizes) (ω : FullSecrets mFts mWots) (base : Hash)
    (Q : Nat) (adv : Adversary bgs4Sizes)
    (hkg : evalWithAnswerFn (WidthFull.addressedTable base ω) (programs .keygen ω.sk) = some (nodeLo (ω.v.nv topRootSite)))
    (hsignEq : ∀ msg, evalWithAnswerFn (WidthFull.addressedTable base ω) (programs .sign (ω.sk, msg)) = WidthFull.signPlanted ω msg)
    (hverFalse : ∀ (st1 : DetState), DetInv ω st1 → BadInv ω base st1 →
      ∀ (forgery : Forgery bgs4Sizes) (remAfter : Nat),
        ¬ st1.log.Contains forgery.message forgery.signature →
        finalBadRaw (evalDetHash ω base
          (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo (ω.v.nv topRootSite), forgery.signature)) remAfter) st1).2 = false →
        evalWithAnswerFn (WidthFull.addressedTable base ω)
          (verifyTrimmed programs (nodeLo (ω.v.nv topRootSite)) st1.log forgery remAfter) = false) :
    Pr[= true | simulateQ (fixed (WidthFull.addressedTable base ω)) (gameTrimmedWithSk programs Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGameRaw ω Q adv)] := by
  unfold gameTrimmedWithSk detachedGameRaw
  rw [simulateQ_bind, simulateQ_fixed_liftM, pure_bind]
  rw [hkg]; dsimp only
  rw [simulateQ_bind, simulateQ_bind]
  set pk := nodeLo (ω.v.nv topRootSite)
  apply fixed_interact_real_le_detached programs ω base hsignEq (adv pk) Q (min Q LIFETIME) initDetState (detInv_init ω) (badInv_init ω base)
  intro res st' hdi' hbi'
  constructor
  · intro hnb'
    cases res with
    | none => simp
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        simp only [Option.map_some]
        rw [simulateQ_fixed_liftM]
        by_cases hlog : st'.log.Contains forgery.message forgery.signature
        · rw [if_pos hlog, simulateQ_pure]
          unfold verifyTrimmed; rw [evalWithAnswerFn_bind]
          generalize hvComp : cut (fun _ => 1) (programs .verify (forgery.message, pk, forgery.signature)) remAfter = vCut
          cases hvc : evalWithAnswerFn (WidthFull.addressedTable base ω) vCut with
          | none => simp
          | some ou => cases ou with
            | none => simp
            | some u => cases u; simp [hlog]
        · rw [if_neg hlog, simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure]
          by_cases hfb : finalBadRaw (evalDetHash ω base
              (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st').2 = true
          · rw [hfb]; simp only [probOutput_pure, ↓reduceIte]; split_ifs <;> simp
          · have hfbF : finalBadRaw (evalDetHash ω base
                (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st').2 = false := by
              cases h : finalBadRaw _ <;> simp [h] at hfb ⊢
            have hvf := hverFalse st' hdi' hbi' forgery remAfter hlog hfbF
            rw [hvf]; simp
  · intro hbt'
    cases res with
    | none => simp [finalBadRaw, hbt']
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp [finalBadRaw, hbt']
      | some forgery =>
        dsimp only
        by_cases hlog : st'.log.Contains forgery.message forgery.signature
        · rw [if_pos hlog, simulateQ_pure]; simp [finalBadRaw, hbt']
        · rw [if_neg hlog, simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure]
          have hstay : (evalDetHash ω base
              (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st').2.badNow = true := by
            have hmono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState),
                s0.badNow = true → (evalDetHash ω base p' s0).2.badNow = true := by
              intro β p'
              induction p' using OracleComp.inductionOn with
              | pure _ => intro _ h; exact h
              | query_bind q0 k0 ih0 =>
                intro s0 h
                rw [evalDetHash_query_bind]
                cases allowedAnsRaw ω s0 q0 with
                | some a => exact ih0 a s0 h
                | none =>
                  apply ih0 (base q0)
                  unfold recordBadDetRaw
                  by_cases hs : q0 ∈ s0.seenCase2
                  · rw [if_pos hs]; exact h
                  · rw [if_neg hs]; dsimp only
                    cases frame q0 with
                    | some _ => simp [h]
                    | none =>
                      split_ifs
                      · simp [h]
                      · simp [h]
                      · cases hMsgFrame q0 with
                        | some _ => simp [h]
                        | none =>
                          cases wotsFrame q0 with
                          | some _ => simp [h]
                          | none => exact h
            exact hmono _ st' hbt'
          simp [finalBadRaw, hstay]

theorem fixed_realOnSecrets_le_detached (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | simulateQ (fixed (WidthFull.addressedTable base ω)) (gameTrimmedWithSk WidthFull.projectedProgram Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGameRaw ω Q adv)] :=
  fixed_realOnSecrets_le_detached_aux WidthFull.projectedProgram ω base Q adv
    (WidthFull.keygenPlanted base ω)
    (WidthFull.eval_signIdeal_addressedTable base ω)
    (verify_false_of_finalBad_false ω base)

/-- Step 5b: `gameTrimmed` winning probability is bounded by the shared lazy `detachedGameRaw`
    averaged over `ω ← sampleFullSecrets M_FTS M_WOTS (projectedDomain Q adv)`. -/
theorem trimmed_le_detached_shared (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed WidthFull.projectedProgram Q adv)).run' ∅] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (projectedDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅] := by
  rw [projectedTrimmed_eager]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro ω
  apply mul_le_mul' le_rfl
  have hsh : Pr[= true | (simulateQ shared (detachedGameRaw ω Q adv)).run' ∅] =
      Pr[= true | tableDraw (projectedDomain Q adv) >>= fun g =>
        simulateQ (fixed (extend (projectedDomain Q adv) ∅ g)) (detachedGameRaw ω Q adv)] := by
    rw [← probOutput_evalSPMF, shared_eager (detachedGameRaw ω Q adv) (projectedDomain Q adv)
      (footprint_detachedGame_subset_projectedDomain ω Q adv) ∅, probOutput_evalSPMF]
  rw [hsh, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro g
  exact mul_le_mul' le_rfl (fixed_realOnSecrets_le_detached ω (extend (projectedDomain Q adv) ∅ g) Q adv)

end ShrincsGolfCandidate.Bgs4.WidthDetach
