import ShrincsGolfCandidate.Bgs4.WidthCoupleSign
import ShrincsGolfCandidate.Bgs4.WidthCoupleQuery
import ShrincsGolfCandidate.Bgs4.WidthCoupleTape

namespace ShrincsGolfCandidate.Bgs4.WidthCouple
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered coverageDensity sampleGoodDigest)
open WidthBlind WidthFull WidthDetach
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw WidthFull.projectedProgram
theorem blind_runHash_ge_detached {α : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (p : OracleComp HashSpec α) :
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hi : BlindInv st) (_hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
      (kDet : FullSecrets mFts mWots → (α × DetState) × QueryCache HashSpec → ProbComp Bool)
      (kBlind : BlindState mFts mWots → α → ProbComp Bool),
      (∀ st' (detSt' : FullSecrets mFts mWots → DetState) a, BlindInv st' →
        (∀ ωRest, DetDom st' (detSt' (extend st' ωRest)) (extend st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
          kDet (extend st' ωRest) ((a, detSt' (extend st' ωRest)), st'.cache)] ≤
        Pr[= true | kBlind st' a]) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        (simulateQ shared (detachedRunHashRaw (extend st ωRest) p (detSt (extend st ωRest)))).run st.cache >>=
          kDet (extend st ωRest)] ≤
      Pr[= true | blindRunHashRaw p st >>= fun r => kBlind r.2 r.1] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st detSt hi hd kDet kBlind hk
    rw [blindRunHash_pureRaw, pure_bind]
    have hrew : ∀ ωR, (simulateQ shared (detachedRunHashRaw (extend st ωR) (pure a) (detSt (extend st ωR)))).run st.cache >>=
        kDet (extend st ωR) = kDet (extend st ωR) ((a, detSt (extend st ωR)), st.cache) := by
      intro ωR; simp [detachedRunHashRaw]
    simp_rw [hrew]
    exact hk st detSt a hi hd
  | query_bind q k ih =>
    intro st detSt hi hd kDet kBlind hk
    rw [blindRunHash_queryRaw, bind_assoc]
    have hrew : ∀ ωR,
        (simulateQ shared (detachedRunHashRaw (extend st ωR)
            ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k)
            (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
        (simulateQ shared (detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) q)).run st.cache >>= fun r =>
          (simulateQ shared (detachedRunHashRaw (extend st ωR) (k r.1.1) r.1.2)).run r.2 >>= kDet (extend st ωR) := by
      intro ωR
      have hdh : detachedRunHashRaw (extend st ωR)
          ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k)
          (detSt (extend st ωR)) =
        detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) q >>= fun p =>
          detachedRunHashRaw (extend st ωR) (k p.1) p.2 := by simp [detachedRunHashRaw]
      rw [hdh, simulateQ_bind, StateT.run_bind, bind_assoc]
    simp_rw [hrew]
    apply blindQuery_step hD st detSt q hi hd
      (fun ω r => (simulateQ shared (detachedRunHashRaw ω (k r.1.1) r.1.2)).run r.2 >>= kDet ω)
      (fun st1 ans => blindRunHashRaw (k ans) st1 >>= fun r => kBlind r.2 r.1)
    intro st1 detSt1 ans hi1 hd1
    exact ih ans st1 detSt1 hi1 hd1 kDet kBlind hk

theorem blind_interact_ge_detached {α : Type} {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ (rem srem restLen : Nat), srem ≤ restLen →
    ∀ (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
      (_hi : BlindInv st) (_hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
      (kDet : FullSecrets mFts mWots → ((Option (α × Nat) × DetState) × QueryCache HashSpec) → ProbComp Bool)
      (kBlind : BlindState mFts mWots → Option (α × Nat) → ProbComp Bool),
      (∀ st' t res, kBlind { st' with tapeRest := t } res = kBlind st' res) →
      (∀ st' (detSt' : FullSecrets mFts mWots → DetState) res, BlindInv st' →
        (∀ ωRest, DetDom st' (detSt' (extend st' ωRest)) (extend st' ωRest)) →
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
          kDet (extend st' ωRest) ((res, detSt' (extend st' ωRest)), st'.cache)] ≤
        Pr[= true | kBlind st' res]) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        (simulateQ shared (detachedInteractRaw (extend st ωRest) p rem srem (detSt (extend st ωRest)))).run st.cache >>=
          kDet (extend st ωRest)] ≤
      Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
        blindInteractRaw p rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem restLen _ st detSt hi hd kDet kBlind hkTape hk
    have hL : ∀ ωR, (simulateQ shared (detachedInteractRaw (extend st ωR) (pure a) rem srem (detSt (extend st ωR)))).run st.cache >>=
        kDet (extend st ωR) = kDet (extend st ωR) ((some (a, rem), detSt (extend st ωR)), st.cache) := by
      intro ωR; rw [detachedInteract_pureRaw]; simp
    have hR : ∀ tape, (blindInteractRaw (pure a) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
        kBlind st (some (a, rem)) := by
      intro tape; rw [blindInteract_pureRaw, pure_bind, hkTape]
    simp_rw [hL, hR]
    have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st (some (a, rem))] =
        Pr[= true | kBlind st (some (a, rem))] := by
      rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
    rw [hR0]
    exact hk st detSt (some (a, rem)) hi hd
  | query_bind q k ih =>
    intro rem srem restLen hle st detSt hi hd kDet kBlind hkTape hk
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        have hL : ∀ ωR,
            (simulateQ shared (detachedInteractRaw (extend st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inl coin))) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
            query (spec := unifSpec) coin >>= fun x =>
              (simulateQ shared (detachedInteractRaw (extend st ωR) (k x) rem srem (detSt (extend st ωR)))).run st.cache >>=
                kDet (extend st ωR) := by
          intro ωR
          rw [detachedInteract_queryRaw]; dsimp only
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
          change ((do let v ← query (spec := unifSpec) coin; pure (v, st.cache)) : ProbComp _) >>= _ = _
          simp only [bind_assoc, pure_bind]
        have hR : ∀ tape,
            (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inl coin))) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
            query (spec := unifSpec) coin >>= fun x =>
              blindInteractRaw (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
          intro tape; rw [blindInteract_queryRaw]; dsimp only; simp only [bind_assoc]
        simp_rw [hL, hR]
        rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (sampleFullSecrets mFts mWots D) (query (spec := unifSpec) coin), probOutput_evalSPMF]
        have hRswap : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
            query (spec := unifSpec) coin >>= fun x =>
              blindInteractRaw (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
            Pr[= true | query (spec := unifSpec) coin >>= fun x =>
              BgsOccupancy.sampleTape restLen >>= fun tape =>
                blindInteractRaw (k x) rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
          rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (query (spec := unifSpec) coin), probOutput_evalSPMF]
        rw [hRswap, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (ih x rem srem restLen hle st detSt hi hd kDet kBlind hkTape hk)
      | inr hq =>
        by_cases h0 : rem = 0
        · have hL : ∀ ωR,
              (simulateQ shared (detachedInteractRaw (extend st ωR)
                  ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
              kDet (extend st ωR) ((none, detSt (extend st ωR)), st.cache) := by
            intro ωR; rw [detachedInteract_queryRaw]; dsimp only; rw [if_pos h0]; simp
          have hR : ∀ tape,
              (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
              kBlind st none := by
            intro tape; rw [blindInteract_queryRaw]; dsimp only; rw [if_pos h0, pure_bind, hkTape]
          simp_rw [hL, hR]
          have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st none] =
              Pr[= true | kBlind st none] := by
            rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
          rw [hR0]
          exact hk st detSt none hi hd
        · have hL : ∀ ωR,
              (simulateQ shared (detachedInteractRaw (extend st ωR)
                  ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
              (simulateQ shared (detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) hq)).run st.cache >>= fun r =>
                (simulateQ shared (detachedInteractRaw (extend st ωR) (k r.1.1) (rem - 1) srem r.1.2)).run r.2 >>=
                  kDet (extend st ωR) := by
            intro ωR; rw [detachedInteract_queryRaw]; dsimp only; rw [if_neg h0, simulateQ_bind, StateT.run_bind, bind_assoc]
          have hR : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | blindQueryRaw st hq >>= fun p =>
                BgsOccupancy.sampleTape restLen >>= fun tape =>
                  blindInteractRaw (k p.1) (rem - 1) srem { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
            have hstep : ∀ tape,
                (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inl (.inr hq))) :
                      OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                    rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
                blindQueryRaw st hq >>= fun p =>
                  blindInteractRaw (k p.1) (rem - 1) srem { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
              intro tape
              rw [blindInteract_queryRaw]; dsimp only; rw [if_neg h0, map_blindQuery_tapeRest]
              simp only [map_eq_pure_bind, bind_assoc, pure_bind]
            simp_rw [hstep]
            rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (blindQueryRaw st hq), probOutput_evalSPMF]
          simp_rw [hL]
          rw [hR]
          apply blindQuery_step hD st detSt hq hi hd
            (fun ω r => (simulateQ shared (detachedInteractRaw ω (k r.1.1) (rem - 1) srem r.1.2)).run r.2 >>= kDet ω)
            (fun st1 ans => BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteractRaw (k ans) (rem - 1) srem { st1 with tapeRest := tape } >>= fun r => kBlind r.2 r.1)
          intro st1 detSt1 ans hi1 hd1
          exact ih ans (rem - 1) srem restLen hle st1 detSt1 hi1 hd1 kDet kBlind hkTape hk
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · have hL : ∀ ωR,
            (simulateQ shared (detachedInteractRaw (extend st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
            kDet (extend st ωR) ((none, detSt (extend st ωR)), st.cache) := by
          intro ωR; rw [detachedInteract_queryRaw]; dsimp only; rw [if_pos h0]; simp
        have hR : ∀ tape,
            (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
            kBlind st none := by
          intro tape; rw [blindInteract_queryRaw]; dsimp only; rw [if_pos h0, pure_bind, hkTape]
        simp_rw [hL, hR]
        have hR0 : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun _ => kBlind st none] =
            Pr[= true | kBlind st none] := by
          rw [← probOutput_evalSPMF, evalSPMF_bind_const_of_probFailure_zero (BgsOccupancy.sampleTape restLen) (by simp), probOutput_evalSPMF]
        rw [hR0]
        exact hk st detSt none hi hd
      · have hL : ∀ ωR,
            (simulateQ shared (detachedInteractRaw (extend st ωR)
                ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                  OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                rem srem (detSt (extend st ωR)))).run st.cache >>= kDet (extend st ωR) =
            (let ω := extend st ωR
             let p := signStepDetRaw ω (detSt ω) msg
             (simulateQ shared (detachedInteractRaw ω (k p.1) (rem - 1) (srem - 1) p.2)).run st.cache >>= kDet ω) := by
          intro ωR; rw [detachedInteract_queryRaw]; dsimp only; rw [if_neg h0]
        simp_rw [hL]
        have hsPos : 1 ≤ srem := by omega
        have hrPos : 1 ≤ restLen := le_trans hsPos hle
        cases hfts : st.ftsMap msg with
        | some rawFts =>
          have hR : Pr[= true | BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | blindSignFromRawRaw st msg rawFts >>= fun p =>
                BgsOccupancy.sampleTape restLen >>= fun tape =>
                  blindInteractRaw (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1] := by
            have hstep : ∀ tape,
                (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                      OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                    rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1) =
                blindSignFromRawRaw st msg rawFts >>= fun p =>
                  blindInteractRaw (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := tape } >>= fun r => kBlind r.2 r.1 := by
              intro tape
              rw [blindInteract_queryRaw]; dsimp only; rw [if_neg h0]
              unfold blindSignStepRaw blindEnsureFts; dsimp only; rw [hfts, pure_bind, map_blindSignFromRaw_tapeRest]
              simp only [map_eq_pure_bind, bind_assoc, pure_bind]
            simp_rw [hstep]
            rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape restLen) (blindSignFromRawRaw st msg rawFts), probOutput_evalSPMF]
          rw [hR]
          apply blindSignFromRaw_step hD st detSt msg rawFts hfts hi hd
            (fun ω osig detSt' c => (simulateQ shared (detachedInteractRaw ω (k osig) (rem - 1) (srem - 1) detSt')).run c >>= kDet ω)
            (fun st1 osig => BgsOccupancy.sampleTape restLen >>= fun tape =>
              blindInteractRaw (k osig) (rem - 1) (srem - 1) { st1 with tapeRest := tape } >>= fun r => kBlind r.2 r.1)
          intro st1 detSt1 osig hi1 hd1
          exact ih osig (rem - 1) (srem - 1) restLen (by omega) st1 detSt1 hi1 hd1 kDet kBlind hkTape hk
        | none =>
          obtain ⟨m', hm'⟩ : ∃ m', restLen = m' + 1 := ⟨restLen - 1, by omega⟩
          subst hm'
          have hR : Pr[= true | BgsOccupancy.sampleTape (m' + 1) >>= fun tape =>
              blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                    OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                  rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
              Pr[= true | BgsOccupancy.sampleGoodDigest >>= fun gd =>
                sampleVec mFts >>= fun raw0 =>
                let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                blindSignFromRawRaw st1 msg raw >>= fun p =>
                  BgsOccupancy.sampleTape m' >>= fun rest =>
                    blindInteractRaw (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1] := by
            have hS :
                𝒮[BgsOccupancy.sampleTape (m' + 1) >>= fun tape =>
                    blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                          OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                        rem srem { st with tapeRest := tape } >>= fun r => kBlind r.2 r.1] =
                𝒮[BgsOccupancy.sampleGoodDigest >>= fun gd =>
                    sampleVec mFts >>= fun raw0 =>
                    let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                    let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                    blindSignFromRawRaw st1 msg raw >>= fun p =>
                      BgsOccupancy.sampleTape m' >>= fun rest =>
                        blindInteractRaw (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1] := by
              conv_lhs => unfold BgsOccupancy.sampleTape
              simp only [bind_assoc, pure_bind]
              apply evalSPMF_bind_congr' _; intro gd
              have hstep : ∀ rest,
                  (blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) (.inr msg)) :
                        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k)
                      rem srem { st with tapeRest := gd :: rest } >>= fun r => kBlind r.2 r.1) =
                  (sampleVec mFts >>= fun raw0 =>
                    let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                    let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                    blindSignFromRawRaw st1 msg raw) >>= fun p =>
                      blindInteractRaw (k p.1) (rem - 1) (srem - 1) { p.2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1 := by
                intro rest
                rw [blindInteract_queryRaw]; dsimp only; rw [if_neg h0]
                unfold blindSignStepRaw blindEnsureFts; dsimp only; rw [hfts]; dsimp only
                simp only [bind_assoc, pure_bind]
                apply congrArg (Bind.bind _); funext raw0
                have hbs := map_blindSignFromRaw_tapeRest
                  { st with ftsMap := Function.update st.ftsMap msg (some (patchAt decodeHMsg reencodeHMsg mFts raw0 gd)) }
                  msg (patchAt decodeHMsg reencodeHMsg mFts raw0 gd) rest
                refine (congrArg (fun m => m >>= fun p => blindInteractRaw (k p.1) (rem - 1) (srem - 1) p.2 >>= fun r => kBlind r.2 r.1) hbs).trans ?_
                rw [map_eq_pure_bind, bind_assoc]
                apply congrArg (Bind.bind _); funext p; rw [pure_bind]
              simp_rw [hstep]
              exact (evalSPMF_bind_bind_swap (BgsOccupancy.sampleTape m')
                (sampleVec mFts >>= fun raw0 =>
                  let raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
                  let st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
                  blindSignFromRawRaw st1 msg raw) _).trans (by simp only [bind_assoc])
            rw [← probOutput_evalSPMF, hS, probOutput_evalSPMF]
          rw [hR]
          rw [← probOutput_evalSPMF, ← absorb_fts_patch hD st msg hfts
            (fun ω => let p := signStepDetRaw ω (detSt ω) msg;
              (simulateQ shared (detachedInteractRaw ω (k p.1) (rem - 1) (srem - 1) p.2)).run st.cache >>= kDet ω), probOutput_evalSPMF]
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          apply ENNReal.tsum_le_tsum; intro gd
          apply mul_le_mul' (le_rfl : _ ≤ (_ : ENNReal))
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          apply ENNReal.tsum_le_tsum; intro raw0
          apply mul_le_mul' (le_rfl : _ ≤ (_ : ENNReal))
          set raw := patchAt decodeHMsg reencodeHMsg mFts raw0 gd
          set st1 : BlindState mFts mWots := { st with ftsMap := Function.update st.ftsMap msg (some raw) }
          have hi1 : BlindInv st1 := by
            refine ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, fun m hm => ?_, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
            by_cases he : m = msg
            · subst he; simp [st1]
            · simp [st1, Function.update_of_ne he, hi.hftsSigned m hm]
          have hd1 : ∀ ωR, DetDom st1 (detSt (extend st1 ωR)) (extend st1 ωR) := by
            intro ωR
            have hExt := extendSecrets_fts_update_of_none st msg hfts raw ωR
            have hd0 := hd { ωR with ftsRaw := Function.update ωR.ftsRaw msg raw }
            rw [← hExt] at hd0
            exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
          apply blindSignFromRaw_step hD st1 detSt msg raw (by simp [st1]) hi1 hd1
            (fun ω osig detSt' c => (simulateQ shared (detachedInteractRaw ω (k osig) (rem - 1) (srem - 1) detSt')).run c >>= kDet ω)
            (fun st2 osig => BgsOccupancy.sampleTape m' >>= fun rest =>
              blindInteractRaw (k osig) (rem - 1) (srem - 1) { st2 with tapeRest := rest } >>= fun r => kBlind r.2 r.1)
          intro st2 detSt2 osig hi2 hd2
          exact ih osig (rem - 1) (srem - 1) m' (by omega) st2 detSt2 hi2 hd2 kDet kBlind hkTape hk

end ShrincsGolfCandidate.Bgs4.WidthCouple
