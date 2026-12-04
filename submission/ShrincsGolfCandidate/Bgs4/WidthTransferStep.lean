import ShrincsGolfCandidate.Bgs4.WidthTranslate

namespace ShrincsGolfCandidate.Bgs4.WidthTranslate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Security Security.FiniteTable Security.BlindGame
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
open private runFixed_mono_cost simulateQ_fixed_liftM interactTrimmed_query runFixed_map from ShrincsGolfCandidate.Bgs4.WidthReal

/-- Keep a reserve for the submitted verifier and its decoding traversal while simulating
the short adversary against the uncut long signing oracle. Each successful signing query
pays for computing the short signature from the long oracle's reply. -/
theorem fixed_interact {α β} {programs : Programs ⟨2989⟩} {C : Compress} {D : Expand}
    (laws : Laws programs C D) (h : Hash) (sk : SecretKey) (Q : Nat)
    (a : ShortM α) (fin : α → LongM β) :
    ∀ (u rem srem : Nat) (log0 : SigningLog ⟨2989⟩) (ll : SigningLog bgs4Sizes)
      (km : (α × SigningLog ⟨2989⟩) × Nat → ProbComp Bool)
      (kt : Option (β × SigningLog bgs4Sizes × Nat) → ProbComp Bool),
      Q + 5000 ≤ u + rem → log0.length ≤ u → min Q LIFETIME ≤ log0.length + srem →
      mapLog C h ll = log0 →
      (∀ (x : α) (suffix : SigningLog ⟨2989⟩) (uf : Nat),
        uf ≤ Q → (log0++suffix).length ≤ LIFETIME →
        Pr[= true | km ((x,log0++suffix),uf)] = 0 ∨
        (∀ (lf : SigningLog bgs4Sizes) (remf sr : Nat),
          mapLog C h lf = log0++suffix → Q+5000 ≤ uf+remf →
          Pr[= true | km ((x,log0++suffix),uf)] ≤
            Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk (fin x) remf sr lf) >>= kt])) →
      (∀ (x : α) (suffix : SigningLog ⟨2989⟩) (uf : Nat),
        (Q < uf ∨ LIFETIME < (log0++suffix).length) → Pr[= true | km ((x,log0++suffix),uf)] = 0) →
      Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
          (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
          signingOracle programs sk) a).run) u >>= fun r =>
          km ((r.1.1, log0 ++ r.1.2), r.2)] ≤
      Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk (push C a fin) rem srem ll) >>= kt] := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    intro u rem srem log0 ll km kt hQ _ _ hlog hcont hzero
    change _ ≤ Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk (fin x) rem srem ll) >>= kt]
    simp only [simulateQ_pure, WriterT.run_pure, runFixed_pure, pure_bind]
    have hempty : (∅ : SigningLog ⟨2989⟩) = [] := rfl
    rw [hempty, List.append_nil]
    by_cases hcond : u ≤ Q ∧ log0.length ≤ LIFETIME
    · rcases hcont x [] u hcond.1 (by simpa using hcond.2) with h0 | hle
      · rw [List.append_nil] at h0; rw [h0]; exact zero_le
      · simpa only [List.append_nil] using hle ll rem srem (by simpa using hlog) hQ
    · have hbad : Q < u ∨ LIFETIME < (log0 ++ []).length := by simp; omega
      have h0 := hzero x [] u hbad
      rw [List.append_nil] at h0
      rw [h0]; exact zero_le
  | query_bind q k ih =>
    intro u rem srem log0 ll km kt hQ hlogU hsrem hlog hcont hzero

    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    cases q with
    | inl wq =>
      change _ ≤ Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk
        ((liftM ((World + SigningSpec bgs4Sizes).query (.inl wq)) : LongM _) >>= fun ans => push C (k ans) fin) rem srem ll) >>= kt]
      rw [interactTrimmed_query]
      have hof : ((QueryImpl.ofLift World (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
          signingOracle programs sk) (.inl wq)).run =
          ((liftM (World.query wq) : OracleComp World _) >>= fun x => pure (x, ([] : SigningLog ⟨2989⟩))) := by
        change (liftM (liftM (World.query wq) : OracleComp World _) :
            WriterT (SigningLog ⟨2989⟩) (OracleComp World) _).run = _
        rw [WriterT.run_liftM, map_eq_pure_bind]
        rfl
      rw [hof, bind_assoc]
      simp only [pure_bind]
      have hnil : ∀ (s : α × SigningLog ⟨2989⟩),
          (([] : SigningLog ⟨2989⟩) ++ s.2) = s.2 := fun _ => List.nil_append _
      simp only [hnil]
      cases wq with
      | inl coin =>
        dsimp only
        rw [runFixed_query, simulateQ_bind, simulateQ_spec_query, bind_assoc, bind_assoc]
        simp only [fixed, hashCost, Nat.add_zero]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x
        apply mul_le_mul' le_rfl
        have hmap : (fun p : α × SigningLog ⟨2989⟩ => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        exact ih x u rem srem log0 ll km kt hQ hlogU hsrem hlog hcont hzero
      | inr hq =>
        dsimp only
        rw [runFixed_query, bind_assoc]
        simp only [fixed, hashCost, pure_bind]
        have hmap : (fun p : α × SigningLog ⟨2989⟩ => (p.1, p.2)) = id := rfl
        rw [hmap, id_map]
        by_cases hrem0 : rem = 0
        · rw [if_pos hrem0]
          have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
              signingOracle programs sk) (k (h hq))).run) (u + 1) >>= fun r =>
              km ((r.1.1, log0 ++ r.1.2), r.2)] = 0 := by
            rw [probOutput_bind_eq_tsum]
            refine ENNReal.tsum_eq_zero.mpr fun r => ?_
            by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
                (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
                signingOracle programs sk) (k (h hq))).run) (u + 1))
            · have hge := runFixed_mono_cost h _ (u + 1) hr
              rw [hzero r.1.1 r.1.2 r.2 (Or.inl (by omega)), mul_zero]
            · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
          rw [hlhs]; exact zero_le
        · rw [if_neg hrem0, simulateQ_bind, simulateQ_spec_query]
          change _ ≤ Pr[= true | (pure (h hq) >>= fun ans =>
            simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk (push C (k ans) fin) (rem - 1) srem ll)) >>= kt]
          rw [pure_bind]
          exact ih (h hq) (u + 1) (rem - 1) srem log0 ll km kt (by omega) (by omega) hsrem hlog hcont hzero
    | inr msg =>
      change _ ≤ Pr[= true | simulateQ (fixed h) (interactTrimmed WidthFull.projectedProgram sk
        ((liftM ((World + SigningSpec bgs4Sizes).query (.inr msg)) : LongM _) >>= fun raw =>
          pushHash (post C msg raw) (fun ans => push C (k ans) fin)) rem srem ll) >>= kt]
      rw [interactTrimmed_query]
      have hsg : ((QueryImpl.ofLift World (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
          signingOracle programs sk) (.inr msg)).run =
          (liftM (programs .sign (sk, msg)) >>= fun ans => pure (ans, [⟨msg, ans⟩])) :=
        signingOracle_run programs sk msg
      rw [hsg, bind_assoc]
      simp only [pure_bind]
      rw [runFixed_bind, runFixed_liftM, bind_assoc, pure_bind, runFixed_map, bind_map_left]
      set ans := evalWithAnswerFn h (programs .sign (sk, msg))
      set cs := calls h (programs .sign (sk, msg))
      let raw := evalWithAnswerFn h (WidthFull.projectedProgram .sign (sk,msg))
      let c := calls h (post C msg raw)
      have hcs : 1+c ≤ cs := laws.signCredit h sk msg
      have ha : evalWithAnswerFn h (post C msg raw) = ans := (laws.sign h sk msg).symm
      by_cases hstop : rem < 1+c ∨ srem = 0
      ·
        have hlhs : Pr[= true | runFixed h ((simulateQ (QueryImpl.ofLift World
            (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
            signingOracle programs sk) (k ans)).run) (u + cs) >>= fun r =>
            km ((r.1.1, log0 ++ ([⟨msg, ans⟩] ++ r.1.2)), r.2)] = 0 := by
          rw [probOutput_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          by_cases hr : r ∈ support (runFixed h ((simulateQ (QueryImpl.ofLift World
              (WriterT (SigningLog ⟨2989⟩) (OracleComp World)) +
              signingOracle programs sk) (k ans)).run) (u + cs))
          · have hge := runFixed_mono_cost h _ (u + cs) hr
            have hbad : Q < r.2 ∨ LIFETIME < (log0 ++ (([⟨msg, ans⟩] : SigningLog ⟨2989⟩) ++ r.1.2)).length := by
              rcases hstop with hc | rfl
              · left; omega
              · simp only [List.length_append, List.length_cons, List.length_nil]
                by_cases hQL : Q ≤ LIFETIME
                · left; have : Q ≤ log0.length := by omega
                  omega
                · right; have : LIFETIME ≤ log0.length := by omega
                  omega
            rw [hzero r.1.1 (([⟨msg, ans⟩] : SigningLog ⟨2989⟩) ++ r.1.2) r.2 hbad, mul_zero]
          · rw [(probOutput_eq_zero_iff _ _).mpr hr, zero_mul]
        simpa only [Function.comp_apply] using hlhs.trans_le zero_le
      · have hsp : 0<srem := by omega
        have hpos : 1+c ≤ rem := by omega
        rw [if_neg (by omega : ¬ (rem=0 ∨ srem=0)), simulateQ_bind,simulateQ_fixed_liftM,pure_bind]
        rw [trimmed_hash _ h sk _ _ _ _ _ (show calls h (post C msg raw) ≤ rem-1 by omega)]
        rw [ha]
        have hl : mapLog C h (ll ++ [⟨msg,raw⟩]) = log0 ++ [⟨msg,ans⟩] := by
          rw [mapLog_step,hlog,ha]
        have hih := ih ans (u+cs) (rem-1-c) (srem-1) (log0 ++ [⟨msg,ans⟩]) (ll ++ [⟨msg,raw⟩]) km kt
          (by omega) (by simp;omega) (by simp;omega) hl
          (fun x logSuf uf huf hlen => by
            simpa only [List.append_assoc] using hcont x ([⟨msg,ans⟩] ++ logSuf) uf huf (by simpa only [List.append_assoc] using hlen))
          (fun x logSuf uf hbad => by
            simpa only [List.append_assoc] using hzero x ([⟨msg,ans⟩] ++ logSuf) uf (by simpa only [List.append_assoc] using hbad))
        simpa only [Function.comp_apply,List.append_assoc] using hih

end ShrincsGolfCandidate.Bgs4.WidthTranslate
