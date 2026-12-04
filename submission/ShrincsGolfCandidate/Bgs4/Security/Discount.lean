import ShrincsGolfCandidate.Bgs4.Security.BlindBound

/-!
# Discounted base bound for the long ideal scheme

The real counted experiment charges key generation's hash calls. If every key generation makes
at least `K` calls, an adversary winning within total budget `Q` interacts (hash and signing
calls) within budget `Q - K`, so the trimmed game of `BlindGame` can be run at `Q - K`:
`Pr[win ∧ count ≤ Q] ≤ (Q - K) / 2 ^ SECURITY_BITS`.

The two trimming lemmas below generalize the private `fixed_interact_le_trimmed` and
`fixed_real_le_trimmed` of `BlindGame.lean` (proof text adapted; the signing-cap invariant is
weakened to `Q ≤ u + srem ∨ LIFETIME ≤ |log| + srem`).
-/

namespace ShrincsGolfCandidate.Bgs4.Security.Discount

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.BlindGame
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

open private interactTrimmed_pure interactTrimmed_query runFixed_mono_cost simulateQ_fixed_liftM
  runFixed_map from ShrincsGolfCandidate.Bgs4.Security.BlindGame

theorem fixed_interact_le_trimmed_disc {α : Type} (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (h : Hash) (sk : SecretKey) (Q : Nat)
    (a : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (u rem srem : Nat) (log0 : SigningLog bgs4Sizes)
      (km : (α × SigningLog bgs4Sizes) × Nat → ProbComp Bool)
      (kt : Option (α × SigningLog bgs4Sizes × Nat) → ProbComp Bool),
      Q ≤ u + rem →
      log0.length ≤ u →
      (Q ≤ u + srem ∨ LIFETIME ≤ log0.length + srem) →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        uf ≤ Q → (log0 ++ logSuf).length ≤ LIFETIME →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0 ∨
        (∀ remf, Q ≤ uf + remf →
          Pr[= true | km ((x, log0 ++ logSuf), uf)] ≤ Pr[= true | kt (some (x, log0 ++ logSuf, remf))])) →
      (∀ (x : α) (logSuf : SigningLog bgs4Sizes) (uf : Nat),
        (Q < uf ∨ LIFETIME < (log0 ++ logSuf).length) →
        Pr[= true | km ((x, log0 ++ logSuf), uf)] = 0) →
      Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
          (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) a).run) u >>= fun r =>
          km ((r.1.1, log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk a rem srem log0) >>= kt] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 km kt hQ _ _ hcont hzero
    rw [interactTrimmed_pure]
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog bgs4Sizes) = [] := rfl
    rw [hempty, List.append_nil]
    by_cases hcond : u ≤ Q ∧ log0.length ≤ LIFETIME
    · rcases hcont x [] u hcond.1 (by simpa using hcond.2) with h0 | hle
      · rw [List.append_nil] at h0; rw [h0]; exact zero_le
      · simpa only [List.append_nil] using hle rem hQ
    · have hbad : Q < u ∨ LIFETIME < (log0 ++ []).length := by simp; omega
      have h0 := hzero x [] u hbad
      rw [List.append_nil] at h0
      rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 km kt hQ hlogU hsrem hcont hzero
    rw [interactTrimmed_query]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      have hof : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog bgs4Sizes))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog bgs4Sizes) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]
        rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : α × SigningLog bgs4Sizes),
          (([] : SigningLog bgs4Sizes) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl coin =>
        dsimp only
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 km kt hQ hlogU hsrem hcont hzero
      | inr hq =>
        dsimp only
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : α × SigningLog bgs4Sizes => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k (h hq))).run) (u + 1) >>= fun r =>
              km ((r.1.1, log0 ++ r.1.2), r.2)] = 0 := by
            rw [probOutput_bind_eq_tsum]
            refine ENNReal.tsum_eq_zero.mpr fun r => ?_
            by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
                (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
                signingOracle programs sk) (k (h hq))).run) (u + 1))
            · have hge := runFixed_mono_cost h _ (u + 1) hr
              rw [hzero r.1.1 r.1.2 r.2 (Or.inl (by omega)), mul_zero]
            · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
          rw [hlhs]; exact zero_le
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          change _ ≤ Pr[= true | (pure (h hq) >>= fun ans =>
            simulateQ (fixed h) (interactTrimmed programs sk (k ans) (rem - 1) srem log0)) >>= kt]
          rw [pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 km kt (by omega) (by omega)
            (hsrem.imp (fun hh => by omega) id) hcont hzero
    | inr msg =>
      dsimp only
      have hsg : ((QueryImpl.ofLift World (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
          signingOracle programs sk) (.inr msg)).run =
          (liftM (programs .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run programs sk msg
      rw [hsg, bind_assoc]
      simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map, bind_map_left]
      set ans := evalWithAnswerFn h (programs .sign (sk, msg))
      set cs := calls h (programs .sign (sk, msg))
      have hcs : 1 ≤ cs := hsignPos h sk msg
      by_cases hstop : rem = 0 ∨ srem = 0
      · rw [if_pos hstop]
        have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (k ans)).run) (u + cs) >>= fun r =>
            km ((r.1.1, log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
              signingOracle programs sk) (k ans)).run) (u + cs))
          · have hge := runFixed_mono_cost h _ (u + cs) hr
            have hbad : Q < r.2 ∨ LIFETIME < (log0 ++ (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2)).length := by
              rcases hstop with rfl | rfl
              · left; omega
              · simp only [List.length_append, List.length_cons, List.length_nil]
                rcases hsrem with hq | hl
                · left; omega
                · right; omega
            rw [hzero r.1.1 (([⟨msg, ans⟩] : SigningLog bgs4Sizes) ++ r.1.2) r.2 hbad, mul_zero]
          · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · rw [if_neg hstop, simulateQ_bind, simulateQ_fixed_liftM, bind_assoc, pure_bind]
        have hremPos : 1 ≤ rem := by omega
        have hsremPos : 1 ≤ srem := by omega
        have hih := ih ans (u + cs) (rem - 1) (srem - 1) (log0 ++ [⟨msg, ans⟩]) km kt
          (by omega) (by simp; omega)
          (by
            simp only [List.length_append, List.length_cons, List.length_nil]
            rcases hsrem with hq | hl
            · left; omega
            · right; omega)
          (fun x logSuf uf huf hlen => by
            simpa only [List.append_assoc] using hcont x ([⟨msg, ans⟩] ++ logSuf) uf huf (by simpa only [List.append_assoc] using hlen))
          (fun x logSuf uf hbad => by
            simpa only [List.append_assoc] using hzero x ([⟨msg, ans⟩] ++ logSuf) uf (by simpa only [List.append_assoc] using hbad))
        simpa only [Function.comp_apply, List.append_assoc] using hih

theorem fixed_real_le_trimmed_disc (programs : Programs bgs4Sizes)
    (hsignPos : ∀ h sk msg, 1 ≤ calls h (programs .sign (sk, msg)))
    (K : Nat) (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
    (h : Hash) (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | runFixed h (game programs adv) 0] ≤
      Pr[= true | simulateQ (fixed h) (gameTrimmed programs (Q - K) adv)] := by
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
  generalize hkgVal : (evalWithAnswerFn h (programs .keygen sk) : Option PublicKey) = kgOpt
  cases kgOpt with
  | none => simp [runFixed_pure]
  | some pk =>
    dsimp only
    rw [runFixed_bind, simulateQ_bind, bind_assoc]
    set u0 := calls h (programs .keygen sk)
    let km : (Option (Forgery bgs4Sizes) × SigningLog bgs4Sizes) × Nat → ProbComp Bool :=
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
            pure (evalWithAnswerFn h (verifyTrimmed programs pk log forgery remAfter))
    have hmid :
        Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog bgs4Sizes) (OracleComp World)) +
            signingOracle programs sk) (adv pk)).run) u0 >>= fun r =>
            km ((r.1.1, [] ++ r.1.2), r.2)] ≤
        Pr[= true | simulateQ (fixed h) (interactTrimmed programs sk (adv pk) (Q - K) (min (Q - K) LIFETIME) []) >>= kt] := by
      have hK : K ≤ u0 := hkg h sk
      apply fixed_interact_le_trimmed_disc programs hsignPos h sk Q (adv pk) u0 (Q - K) (min (Q - K) LIFETIME) [] km kt
        (by omega) (by simp)
        (by
          simp only [List.length_nil, Nat.zero_add]
          by_cases hm : Q - K ≤ LIFETIME
          · left; rw [Nat.min_eq_left hm]; omega
          · right; rw [Nat.min_eq_right (by omega)])
      · intro fin logSuf uf huf hlen
        cases fin with
        | none => left; simp [km]
        | some forgery =>
          right; intro remf hQrem
          simp only [km, kt, List.nil_append, probOutput_pure]
          have hcv : calls h (checkForgery programs pk logSuf forgery) =
              calls h (programs .verify (forgery.message, pk, forgery.signature)) := by
            simp [checkForgery]
          have hchk : evalWithAnswerFn h (checkForgery programs pk logSuf forgery) =
              ((evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature))).isSome &&
                decide (¬ logSuf.Contains forgery.message forgery.signature)) := by
            simp [checkForgery]
          rw [hcv, hchk]
          by_cases hbud : uf + calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ Q
          · have hleRem : calls h (programs .verify (forgery.message, pk, forgery.signature)) ≤ remf := by omega
            have hcut := eval_cut_hash_of_le h (programs .verify (forgery.message, pk, forgery.signature)) remf hleRem
            unfold verifyTrimmed
            rw [evalWithAnswerFn_bind, hcut]
            cases evalWithAnswerFn h (programs .verify (forgery.message, pk, forgery.signature)) with
            | none => simp
            | some u =>
              cases u
              by_cases hmem : logSuf.Contains forgery.message forgery.signature
              · simp [hbud, hmem]
              · simp [hbud, hmem]; split_ifs <;> simp
          · simp [hbud]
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


/-- Budget trimming with key-generation discount. -/
theorem real_le_trimmed_disc (K : Nat) (hkg : ∀ h sk, K ≤ calls h (keygenIdeal sk))
    (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | (simulateQ shared (gameTrimmed idealProgram (Q - K) adv)).run' ∅] := by
  unfold experiment
  rw [← shared_count_eq_counted (game idealProgram adv) ∅]
  have hEv : Pr[= true | (simulateQ shared (gameTrimmed idealProgram (Q - K) adv)).run' ∅] =
      Pr[fun b => b = true | (simulateQ shared (gameTrimmed idealProgram (Q - K) adv)).run' ∅] :=
    (probEvent_eq_eq_probOutput _ true).symm
  rw [hEv]
  exact shared_event_le (count (game idealProgram adv) 0) (gameTrimmed idealProgram (Q - K) adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun b => b = true)
    (fun h => by
      rw [probEvent_eq_eq_probOutput]
      exact fixed_real_le_trimmed_disc idealProgram calls_signIdeal_pos K hkg h adv Q)

/-- (b) Discounted base bound: if key generation always makes at least `K` hash calls, an
    adversary winning within `Q` total calls succeeds with probability `≤ (Q - K) / 2^127`. -/
theorem ideal_discounted (K : Nat) (hkg : ∀ h sk, K ≤ calls h (keygenIdeal sk))
    (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      ((Q - K : ℕ) : ENNReal) / 2 ^ SECURITY_BITS :=
  (real_le_trimmed_disc K hkg adv Q).trans
    ((trimmed_le_detached_shared adv (Q - K)).trans
      ((detached_le_blind adv (Q - K)).trans (BlindBound.blind_bound adv (Q - K))))

end ShrincsGolfCandidate.Bgs4.Security.Discount
