import ShrincsGolfCandidate.Bgs4.WidthCountQuery
namespace ShrincsGolfCandidate.Bgs4.WidthCount
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered coverageDensity)
open Security.BlindBound (phi pendSum tag3Sum guessWeight remCredit stepCost)
open WidthBlind
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000
attribute [local irreducible] M_FTS M_WOTS htMaxCtr htSearchCap LIFETIME treehashM searchLoop sampleVec firstSome patchAt
open private nat_mul_stepCost_succ mem_support_sampleTape_length expectedValue_const_mul four_mul_inv_pow129_eq_inv_securityBits from ShrincsGolfCandidate.Bgs4.Security.BlindBound
theorem blindRunHash_cut_step {α : Type} {mFts mWots : Nat}
    (tape : List GoodDigest) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (st : BlindState mFts mWots), CountInv tape st →
      (∀ r ∈ support (blindRunHashRaw (cut (fun _ => 1) p rem) st), CountInv tape r.2) ∧
      expectedValue (blindRunHashRaw (cut (fun _ => 1) p rem) st) (fun r => phi tape r.2) ≤
        phi tape st + (rem : ENNReal) * stepCost tape := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem st hinv
    rw [cut_pure, blindRunHash_pureRaw]
    exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
      by simp only [expectedValue_pure]; exact le_self_add⟩
  | query_bind q k ih =>
    intro rem st hinv
    rw [cut_query]
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1, blindRunHash_queryRaw]
      obtain ⟨hqSup, hqExp⟩ := blindQuery_step hinv q
      constructor
      · intro r hr
        rw [mem_support_bind_iff] at hr
        rcases hr with ⟨p, hp, hrest⟩
        exact (ih p.1 (rem - 1) p.2 (hqSup p hp).1).1 r hrest
      · rw [expectedValue_bind]
        calc
          expectedValue (blindQueryRaw st q) (fun p =>
              expectedValue (blindRunHashRaw (cut (fun _ => 1) (k p.1) (rem - 1)) p.2) (fun r => phi tape r.2))
            ≤ expectedValue (blindQueryRaw st q) (fun p =>
                phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
              expectedValue_mono_of_support fun p hp => (ih p.1 (rem - 1) p.2 (hqSup p hp).1).2
          _ = expectedValue (blindQueryRaw st q) (fun p => phi tape p.2) +
              expectedValue (blindQueryRaw st q) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
              expectedValue_add _ _ _
          _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
              add_le_add hqExp (expectedValue_le_of_le _ fun _ => le_rfl)
          _ = phi tape st + (rem : ENNReal) * stepCost tape := by
              rw [add_assoc, nat_mul_stepCost_succ rem h1 tape]
    · rw [if_neg h1, blindRunHash_pureRaw]
      exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
        by simp only [expectedValue_pure]; exact le_self_add⟩

theorem blindInteract_step {α : Type} {mFts mWots : Nat}
    (tape : List GoodDigest) (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (rem srem : Nat) (st : BlindState mFts mWots),
      CountInv tape st → srem ≤ st.tapeRest.length →
      (∀ r ∈ support (blindInteractRaw p rem srem st), CountInv tape r.2) ∧
      expectedValue (blindInteractRaw p rem srem st) (fun r => phi tape r.2 + remCredit tape r.1) ≤
        phi tape st + (rem : ENNReal) * stepCost tape := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st hinv _
    rw [blindInteract_pureRaw]
    exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
      by simp [remCredit]⟩
  | query_bind q k ih =>
    intro rem srem st hinv hlen
    rw [blindInteract_queryRaw]
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        dsimp only
        constructor
        · intro r hr
          rw [mem_support_bind_iff] at hr
          rcases hr with ⟨x, _, hrest⟩
          exact (ih x rem srem st hinv hlen).1 r hrest
        · rw [expectedValue_bind]
          exact expectedValue_le_of_le _ fun x => (ih x rem srem st hinv hlen).2
      | inr hq =>
        dsimp only
        by_cases h0 : rem = 0
        · rw [if_pos h0]
          exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
            by simp [remCredit]⟩
        · rw [if_neg h0]
          have h1 : 1 ≤ rem := Nat.pos_of_ne_zero h0
          obtain ⟨hqSup, hqExp⟩ := blindQuery_step hinv hq
          constructor
          · intro r hr
            rw [mem_support_bind_iff] at hr
            rcases hr with ⟨p, hp, hrest⟩
            have hinv' := (hqSup p hp).1
            have hlen' : srem ≤ p.2.tapeRest.length := by rw [(hqSup p hp).2]; exact hlen
            exact (ih p.1 (rem - 1) srem p.2 hinv' hlen').1 r hrest
          · rw [expectedValue_bind]
            calc
              expectedValue (blindQueryRaw st hq) (fun p =>
                  expectedValue (blindInteractRaw (k p.1) (rem - 1) srem p.2)
                    (fun r => phi tape r.2 + remCredit tape r.1))
                ≤ expectedValue (blindQueryRaw st hq) (fun p =>
                    phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                  expectedValue_mono_of_support fun p hp =>
                    (ih p.1 (rem - 1) srem p.2 (hqSup p hp).1 (by rw [(hqSup p hp).2]; exact hlen)).2
              _ = expectedValue (blindQueryRaw st hq) (fun p => phi tape p.2) +
                  expectedValue (blindQueryRaw st hq) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                  expectedValue_add _ _ _
              _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
                  add_le_add hqExp (expectedValue_le_of_le _ fun _ => le_rfl)
              _ = phi tape st + (rem : ENNReal) * stepCost tape := by
                  rw [add_assoc, nat_mul_stepCost_succ rem h1 tape]
    | inr msg =>
      dsimp only
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0]
        exact ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hinv,
          by simp only [expectedValue_pure, remCredit, add_zero]; exact le_self_add⟩
      · rw [if_neg h0]
        have hrem1 : 1 ≤ rem := by omega
        have hsrem1 : 1 ≤ srem := by omega
        have hlen1 : 1 ≤ st.tapeRest.length := le_trans hsrem1 hlen
        obtain ⟨hsSup, hsExp⟩ := blindSignStep_step hinv hlen1
        constructor
        · intro r hr
          rw [mem_support_bind_iff] at hr
          rcases hr with ⟨p, hp, hrest⟩
          have hinv' := (hsSup p hp).1
          have hlen' : srem - 1 ≤ p.2.tapeRest.length :=
            le_trans (Nat.sub_le_sub_right hlen 1) (hsSup p hp).2
          exact (ih p.1 (rem - 1) (srem - 1) p.2 hinv' hlen').1 r hrest
        · rw [expectedValue_bind]
          calc
            expectedValue (blindSignStepRaw st msg) (fun p =>
                expectedValue (blindInteractRaw (k p.1) (rem - 1) (srem - 1) p.2)
                  (fun r => phi tape r.2 + remCredit tape r.1))
              ≤ expectedValue (blindSignStepRaw st msg) (fun p =>
                  phi tape p.2 + ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                expectedValue_mono_of_support fun p hp =>
                  (ih p.1 (rem - 1) (srem - 1) p.2 (hsSup p hp).1
                    (le_trans (Nat.sub_le_sub_right hlen 1) (hsSup p hp).2)).2
            _ = expectedValue (blindSignStepRaw st msg) (fun p => phi tape p.2) +
                expectedValue (blindSignStepRaw st msg) (fun _ => ((rem - 1 : Nat) : ENNReal) * stepCost tape) :=
                expectedValue_add _ _ _
            _ ≤ (phi tape st + stepCost tape) + ((rem - 1 : Nat) : ENNReal) * stepCost tape :=
                add_le_add (hsExp.trans le_self_add) (expectedValue_le_of_le _ fun _ => le_rfl)
            _ = phi tape st + (rem : ENNReal) * stepCost tape := by
                rw [add_assoc, nat_mul_stepCost_succ rem hrem1 tape]

theorem runBlindGame_step {mFts mWots : Nat}
    (Q : Nat) (adv : Adversary bgs4Sizes)
    {tape : List GoodDigest} (htlen : tape.length = min Q LIFETIME) :
    (∀ st ∈ support (runBlindGameRaw mFts mWots Q adv tape), CountInv tape st) ∧
    expectedValue (runBlindGameRaw mFts mWots Q adv tape) (phi tape) ≤
      (Q : ENNReal) * stepCost tape := by
  unfold runBlindGameRaw
  constructor
  · intro stF hstF
    simp only [mem_support_bind_iff] at hstF
    rcases hstF with ⟨topNd, _, ⟨res, st1⟩, h1, h2⟩
    have hinv1 := (blindInteract_step tape (adv (nodeLo topNd)) Q (min Q LIFETIME)
      (initBlindState topNd tape) (boundInv_init topNd tape) (by simp [initBlindState, htlen])).1
      (res, st1) h1
    cases res with
    | none =>
      simp only [support_pure, Set.mem_singleton_iff] at h2
      subst h2; exact hinv1
    | some pair =>
      rcases pair with ⟨osig, remAfter⟩
      cases osig with
      | none =>
        simp only [support_pure, Set.mem_singleton_iff] at h2
        subst h2; exact hinv1
      | some forgery =>
        dsimp only at h2
        split_ifs at h2 with hlog
        · simp only [support_pure, Set.mem_singleton_iff] at h2
          subst h2; exact hinv1
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h2
          rcases h2 with ⟨r2, hr2, rfl⟩
          exact (blindRunHash_cut_step tape
            (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter st1 hinv1).1 r2 hr2
  · rw [expectedValue_bind]
    apply expectedValue_le_of_le
    intro topNd
    rw [expectedValue_bind]
    have hinit := blindInteract_step tape (adv (nodeLo topNd)) Q (min Q LIFETIME)
      (initBlindState (mFts := mFts) (mWots := mWots) topNd tape)
      (boundInv_init topNd tape) (by simp [initBlindState, htlen])
    have hpost : ∀ r ∈ support (blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME)
        (initBlindState (mFts := mFts) (mWots := mWots) topNd tape)),
        expectedValue (match r.1 with
          | some (some forgery, remAfter) =>
              if r.2.log.Contains forgery.message forgery.signature then pure r.2
              else blindRunHashRaw
                (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter)
                r.2 >>= fun p => pure p.2
          | _ => pure r.2) (phi tape) ≤ phi tape r.2 + remCredit tape r.1 := by
      intro ⟨res, st1⟩ hr
      have hinv1 := hinit.1 (res, st1) hr
      cases res with
      | none => simp [remCredit]
      | some pair =>
        rcases pair with ⟨osig, remAfter⟩
        cases osig with
        | none => simp [remCredit]
        | some forgery =>
          dsimp only [remCredit]
          split_ifs with hlog
          · simp only [expectedValue_pure]; exact le_self_add
          · simp only [expectedValue_bind, expectedValue_pure]
            exact (blindRunHash_cut_step tape
              (WidthProjected.verify (forgery.message, nodeLo topNd, forgery.signature)) remAfter st1 hinv1).2
    calc
      expectedValue (blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME)
          (initBlindState topNd tape)) _
        ≤ expectedValue (blindInteractRaw (adv (nodeLo topNd)) Q (min Q LIFETIME)
            (initBlindState topNd tape)) (fun r => phi tape r.2 + remCredit tape r.1) :=
          expectedValue_mono_of_support hpost
      _ ≤ phi tape (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) +
          (Q : ENNReal) * stepCost tape := hinit.2
      _ = (Q : ENNReal) * stepCost tape := by rw [phi_init, zero_add]

/-- Final probability bound on the online blind game, symbolic in `mFts`, `mWots`. -/
theorem pending_congr {mF mW : Nat} {a b : FullSecrets mF mW}
    (sk : a.sk = b.sk) (sv : a.v.sv = b.v.sv) (nv : a.v.nv = b.v.nv) (r : a.rLo = b.rLo)
    (g : PendingGuess) : pendingHit a g = pendingHit b g := by
  cases g <;> simp only [pendingHit,sk,sv,nv,r]

theorem bad_congr {mF mW : Nat} (st : BlindState mF mW) {a b : FullSecrets mF mW}
    (sk : a.sk = b.sk) (sv : a.v.sv = b.v.sv) (nv : a.v.nv = b.v.nv) (r : a.rLo = b.rLo) :
    blindBad st a = blindBad st b := by
  unfold blindBad
  rw [funext (pending_congr sk sv nv r)]

theorem blind_bound_domain {mFts mWots : Nat}
    (adv : Adversary bgs4Sizes) (Q : Nat) (D : Finset Query) (hD : FullDomain D) :
    Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots D >>= fun ωRest =>
        pure (blindBad st (extendSecrets st ωRest))] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  rw [probOutput_bind_eq_expectedValue]
  have hinner : ∀ tape ∈ support (BgsOccupancy.sampleTape (min Q LIFETIME)),
      Pr[= true | runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
        sampleFullSecrets mFts mWots D >>= fun ωRest =>
          pure (blindBad st (extendSecrets st ωRest))] ≤
      (Q : ENNReal) * stepCost tape := by
    intro tape htape
    have htlen : tape.length = min Q LIFETIME := mem_support_sampleTape_length htape
    obtain ⟨hsup, hexp⟩ := runBlindGame_step (mFts := mFts) (mWots := mWots) Q adv htlen
    rw [probOutput_bind_eq_expectedValue]
    exact (expectedValue_mono_of_support fun st hst =>
      terminal_blindBad_le hD (hsup st hst)).trans hexp
  calc
    expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) _
      ≤ expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME))
          (fun tape => (Q : ENNReal) * stepCost tape) :=
        expectedValue_mono_of_support hinner
    _ = (Q : ENNReal) * expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) stepCost :=
        expectedValue_const_mul _ _ _
    _ = (Q : ENNReal) *
          (expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME))
              (fun _ => (3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) +
           expectedValue (BgsOccupancy.sampleTape (min Q LIFETIME)) coverageDensity) := by
        unfold stepCost
        rw [expectedValue_add]
    _ ≤ (Q : ENNReal) *
          ((3 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹ + (1 : ENNReal) / 2 ^ 129) := by
        apply mul_le_mul' le_rfl
        exact add_le_add
          (expectedValue_le_of_le _ fun _ => le_rfl)
          (BgsOccupancy.expected_coverageDensity_le (min Q LIFETIME) (Nat.min_le_right Q LIFETIME))
    _ = (Q : ENNReal) * ((4 : ENNReal) * ((2 ^ 129 : ENNReal))⁻¹) := by
        congr 1
        rw [one_div]
        ring
    _ = (Q : ENNReal) / 2 ^ SECURITY_BITS := by
        rw [four_mul_inv_pow129_eq_inv_securityBits, div_eq_mul_inv]


theorem blind_bound {mFts mWots : Nat}
    (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | BgsOccupancy.sampleTape (min Q LIFETIME) >>= fun tape =>
      runBlindGameRaw mFts mWots Q adv tape >>= fun st =>
      sampleFullSecrets mFts mWots (allDomain Q adv) >>= fun ωRest =>
        pure (blindBad st (extendSecrets st ωRest))] ≤
    (Q : ENNReal) / 2 ^ SECURITY_BITS := blind_bound_domain adv Q _ (fullDomain_allDomain Q adv)

end ShrincsGolfCandidate.Bgs4.WidthCount
#print axioms ShrincsGolfCandidate.Bgs4.WidthCount.blind_bound
#print axioms ShrincsGolfCandidate.Bgs4.WidthCount.blind_bound_domain
