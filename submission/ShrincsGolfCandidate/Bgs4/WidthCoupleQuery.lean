import ShrincsGolfCandidate.Bgs4.WidthCoupleTgt
import ShrincsGolfCandidate.Bgs4.WidthCoupleInv
import ShrincsGolfCandidate.Bgs4.WidthRecord
import ShrincsGolfCandidate.Bgs4.WidthCoupleAbsorb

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

theorem blindQuery_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState) (q : Query)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → (BitVec 256 × DetState) × QueryCache HashSpec → ProbComp Bool)
    (kBlind : BlindState mFts mWots → BitVec 256 → ProbComp Bool)
    (hk : ∀ st' (detSt' : FullSecrets mFts mWots → DetState) ans, BlindInv st' →
      (∀ ωRest, DetDom st' (detSt' (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        kDet (extend st' ωRest) ((ans, detSt' (extend st' ωRest)), st'.cache)] ≤
      Pr[= true | kBlind st' ans]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      (simulateQ shared (detachedQueryRaw (extend st ωRest) (detSt (extend st ωRest)) q)).run st.cache >>=
        kDet (extend st ωRest)] ≤
    Pr[= true | blindQueryRaw st q >>= fun r => kBlind r.2 r.1] := by
  classical
  unfold blindQueryRaw
  cases hba : blindAllowedRaw st q with
  | some act =>
    unfold blindAllowedRaw at hba
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩
      rw [h0] at hba; dsimp only at hba
      split_ifs at hba with hcond
      injection hba with hact; subst hact
      have hdisS : Disclosed st.sd st.sw (.inr s) := disclosed_upward st.sd st.sw s hcond.2
      obtain ⟨ndS, hndS⟩ := Option.isSome_iff_exists.mp ((hi.hnv s).mpr hdisS)
      have hallAns : ∀ (st1 : BlindState mFts mWots) (ωRest : FullSecrets mFts mWots),
          st1.svMap = st.svMap → st1.nvMap = st.nvMap →
          st1.sd = st.sd → st1.sw = st.sw →
          DetDom st1 (detSt (extend st1 ωRest)) (extend st1 ωRest) →
          allowedAnsRaw (extend st1 ωRest) (detSt (extend st1 ωRest)) q =
            some (combineSiteAns ndS ((extend st1 ωRest).v.nh s)) := by
        intro st1 ωRest hsv1 hnv1 hsd1 hsw1 hd1
        have hxs : xs = (parents s).map (labelNode (WidthAction.values (extend st1 ωRest).v)) := by
          rw [hcond.1]; apply List.map_congr_left; intro u hu
          cases u with
          | inl sd =>
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hi.hsv sd).mpr (hcond.2 (.inl sd) hu))
            simp [labelNode, WidthAction.values, partialCircuitVals, extend, hsv1, hx]
          | inr s' =>
            obtain ⟨nd', hnd'⟩ := Option.isSome_iff_exists.mp ((hi.hnv s').mpr (hcond.2 (.inr s') hu))
            simp [labelNode, WidthAction.values, partialCircuitVals, extend, hnv1, hnd']
        unfold allowedAnsRaw; rw [h0]; dsimp only
        rw [hd1.hsd, hd1.hsw, hsd1, hsw1, if_pos ⟨hxs, hcond.2⟩]
        simp [extend, hnv1, hndS]
      unfold ensureNh; simp only [bind_assoc, pure_bind]
      cases hnh : st.nhMap s with
      | some nh =>
        simp only [pure_bind, hndS, Option.getD_some]
        have hrew : ∀ ωRest,
            (simulateQ shared (detachedQueryRaw (extend st ωRest) (detSt (extend st ωRest)) q)).run st.cache >>=
              kDet (extend st ωRest) =
            kDet (extend st ωRest) ((combineSiteAns ndS nh, detSt (extend st ωRest)), st.cache) := by
          intro ωRest
          have hal := hallAns st ωRest rfl rfl rfl rfl (hd ωRest)
          have hnhEq : (extend st ωRest).v.nh s = nh := by simp [extend, hnh]
          rw [hnhEq] at hal
          unfold detachedQueryRaw; rw [hal]; simp
        simp_rw [hrew]
        exact hk st detSt (combineSiteAns ndS nh) hi hd
      | none =>
        simp only [hndS, Option.getD_some, bind_assoc, pure_bind]
        rw [← probOutput_evalSPMF, ← absorb_nh hD st s hnh
          (fun ω => (simulateQ shared (detachedQueryRaw ω (detSt ω) q)).run st.cache >>= kDet ω), probOutput_evalSPMF]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro nh
        apply mul_le_mul' le_rfl
        set st1 : BlindState mFts mWots := { st with nhMap := Function.update st.nhMap s (some nh) }
        have hi1 : BlindInv st1 := ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
        have hd1 : ∀ ωR, DetDom st1 (detSt (extend st1 ωR)) (extend st1 ωR) := by
          intro ωR
          have hExt := extendSecrets_nh_update_of_none st s hnh nh ωR
          have hd0 := hd { ωR with v := { ωR.v with nh := Function.update ωR.v.nh s nh } }
          rw [← hExt] at hd0
          exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, hd0.hlog, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
        have hrew : ∀ ωR,
            (simulateQ shared (detachedQueryRaw (extend st1 ωR) (detSt (extend st1 ωR)) q)).run st1.cache >>=
              kDet (extend st1 ωR) =
            kDet (extend st1 ωR) ((combineSiteAns ndS nh, detSt (extend st1 ωR)), st1.cache) := by
          intro ωR
          have hal := hallAns st1 ωR rfl rfl rfl rfl (hd1 ωR)
          have hnhEq : (extend st1 ωR).v.nh s = nh := by simp [st1, extend]
          rw [hnhEq] at hal
          unfold detachedQueryRaw; rw [hal]; simp
        change Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
          (simulateQ shared (detachedQueryRaw (extend st1 ωR) (detSt (extend st1 ωR)) q)).run st1.cache >>=
            kDet (extend st1 ωR)] ≤ _
        simp_rw [hrew]
        exact hk st1 detSt (combineSiteAns ndS nh) hi1 hd1
    | none =>
      rw [h0] at hba
      cases h3 : hMsgFrame q with
      | some p3 =>
        rcases p3 with ⟨c, r, msg⟩
        rw [h3] at hba; dsimp only at hba
        cases hfts : st.ftsMap msg with
        | none => rw [hfts] at hba; cases hba
        | some raw =>
          rw [hfts] at hba; dsimp only at hba
          split_ifs at hba with hcond
          injection hba with hact; subst hact
          simp only [pure_bind]
          have hrew : ∀ ωR,
              (simulateQ shared (detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) q)).run st.cache >>=
                kDet (extend st ωR) =
              kDet (extend st ωR) ((raw ⟨c, hcond.2.2.1⟩, detSt (extend st ωR)), st.cache) := by
            intro ωR
            have hal : allowedAnsRaw (extend st ωR) (detSt (extend st ωR)) q = some (raw ⟨c, hcond.2.2.1⟩) := by
              unfold allowedAnsRaw; rw [h0, h3]; dsimp only
              have hftsEq : (extend st ωR).ftsRaw msg = raw := by simp [extend, hfts]
              have hrEq : (extend st ωR).rLo msg = r := by simp [extend, hcond.2.1]
              have hok : msg ∈ (detSt (extend st ωR)).signedMsgs ∧
                  r = (extend st ωR).rLo msg ∧
                  inSearchPrefix decodeHMsg mFts ((extend st ωR).ftsRaw msg) c :=
                ⟨(hd ωR).hsm.symm ▸ hcond.1, hrEq.symm, hftsEq.symm ▸ hcond.2.2⟩
              rw [dif_pos hok]; simp [hftsEq]
            unfold detachedQueryRaw; rw [hal]; simp
          simp_rw [hrew]
          exact hk st detSt (raw ⟨c, hcond.2.2.1⟩) hi hd
      | none =>
        rw [h3] at hba
        cases h4 : wotsFrame q with
        | none => rw [h4] at hba; cases hba
        | some p4 =>
          rcases p4 with ⟨w, c, nd⟩
          rw [h4] at hba; dsimp only at hba
          cases hraw : st.wotsRawMap w with
          | none => rw [hraw] at hba; cases hba
          | some raw =>
            rw [hraw] at hba; dsimp only at hba
            split_ifs at hba with hcond
            injection hba with hact; subst hact
            simp only [pure_bind]
            have hrew : ∀ ωR,
                (simulateQ shared (detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) q)).run st.cache >>=
                  kDet (extend st ωR) =
                kDet (extend st ωR) ((raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩, detSt (extend st ωR)), st.cache) := by
              intro ωR
              have hal : allowedAnsRaw (extend st ωR) (detSt (extend st ωR)) q = some (raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩) := by
                unfold allowedAnsRaw; rw [h0, h3, h4]; dsimp only
                have hrawEq : (extend st ωR).wotsRaw w = raw := by simp [extend, hraw]
                have hndEq : (extend st ωR).v.nv (honestMsgSite w) = nd := by simp [extend, hcond.2.1]
                have hok : ((detSt (extend st ωR)).sw w).isSome = true ∧
                    nd = (extend st ωR).v.nv (honestMsgSite w) ∧
                    inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) ((extend st ωR).wotsRaw w)) c :=
                  ⟨(hd ωR).hsw.symm ▸ hcond.1, hndEq.symm, hrawEq.symm ▸ hcond.2.2⟩
                rw [dif_pos hok]; simp [hrawEq]
              unfold detachedQueryRaw; rw [hal]; simp
            simp_rw [hrew]
            exact hk st detSt (raw ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le mWots w.l.val)⟩) hi hd
  | none =>
    have hnoneDet : ∀ (st1 : BlindState mFts mWots) (ωR : FullSecrets mFts mWots),
        BlindInv st1 → DetDom st1 (detSt (extend st1 ωR)) (extend st1 ωR) →
        blindAllowedRaw st1 q = none →
        (simulateQ shared (detachedQueryRaw (extend st1 ωR) (detSt (extend st1 ωR)) q)).run st1.cache =
          match st1.cache q with
          | some y => pure ((y, recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q y), st1.cache)
          | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              pure ((y, recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q y), st1.cache.cacheQuery q y) := by
      intro st1 ωR hi1 hd1 hba1
      have halNone := (blindAllowed_none_iff hi1 hd1 q).mp hba1
      unfold detachedQueryRaw; rw [halNone]
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change ((HashSpec.randomOracle q).run st1.cache >>= fun p =>
        (simulateQ shared (pure (p.1, recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q p.1))).run p.2) = _
      rw [randomOracle.run_eq]
      cases hc : st1.cache q with
      | some y => simp
      | none => simp
    cases hc : st.cache q with
    | some y =>
      simp only [pure_bind]
      have hrew : ∀ ωR,
          (simulateQ shared (detachedQueryRaw (extend st ωR) (detSt (extend st ωR)) q)).run st.cache >>=
            kDet (extend st ωR) =
          kDet (extend st ωR) ((y, detSt (extend st ωR)), st.cache) := by
        intro ωR
        rw [hnoneDet st ωR hi (hd ωR) hba, hc, pure_bind]
        have hseen : q ∈ (detSt (extend st ωR)).seenCase2 := ((hd ωR).hseen q).mpr (by simp [hc])
        have hrnoop : recordBadDetRaw (extend st ωR) (detSt (extend st ωR)) q y = detSt (extend st ωR) := by
          unfold recordBadDetRaw; rw [if_pos hseen]
        rw [hrnoop]
      simp_rw [hrew]
      exact hk st detSt y hi hd
    | none =>
      have hmiss : ∀ (st1 : BlindState mFts mWots),
          BlindInv st1 → st1.cache = st.cache →
          (∀ ωR, DetDom st1 (detSt (extend st1 ωR)) (extend st1 ωR)) →
          blindAllowedRaw st1 q = none →
          (∀ w c nd, wotsFrame q = some (w, c, nd) → (st1.wotsTgtMap w).isSome) →
          Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
            (simulateQ shared (detachedQueryRaw (extend st1 ωR) (detSt (extend st1 ωR)) q)).run st1.cache >>=
              kDet (extend st1 ωR)] ≤
          Pr[= true | ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => kBlind (WidthPending.recordBad st1 q y) y] := by
        intro st1 hi1 hc1 hd1 hba1 htgt1
        have hrew : ∀ ωR,
            (simulateQ shared (detachedQueryRaw (extend st1 ωR) (detSt (extend st1 ωR)) q)).run st1.cache >>=
              kDet (extend st1 ωR) =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              kDet (extend st1 ωR)
                ((y, recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q y), st1.cache.cacheQuery q y) := by
          intro ωR
          rw [hnoneDet st1 ωR hi1 (hd1 ωR) hba1, hc1, hc]
          simp only [bind_assoc, pure_bind]
        simp_rw [hrew]
        rw [← probOutput_evalSPMF, evalSPMF_bind_bind_swap (sampleFullSecrets mFts mWots D) ($ᵗ BitVec 256), probOutput_evalSPMF]
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro y
        apply mul_le_mul' le_rfl
        have hspec : ∀ ωR,
            extend (WidthPending.recordBad st1 q y) ωR = extend st1 ωR ∧
            BlindInv (WidthPending.recordBad st1 q y) ∧
            DetDom (WidthPending.recordBad st1 q y)
              (recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q y)
              (extend st1 ωR) :=
          fun ωR => blindRecordBad_spec hi1 (hd1 ωR) (hc1 ▸ hc) htgt1
        have hcacheEq : (WidthPending.recordBad st1 q y).cache = st1.cache.cacheQuery q y := by
          unfold WidthPending.recordBad
          cases hfr : frame q with
          | some v =>
            rcases v with ⟨s,xs⟩; dsimp only
            unfold WidthPending.recordFrame
            cases st1.nvMap s <;> rfl
          | none =>
            unfold Security.BlindGame.blindRecordBad
            simp only [hfr]
            split_ifs
            · rfl
            · rfl
            · cases hMsgFrame q with
              | some _ => rfl
              | none => cases wotsFrame q with | some _ => rfl | none => rfl
        have hi2 : BlindInv (WidthPending.recordBad st1 q y) := (hspec (dummySecrets mFts mWots)).2.1
        have hd2 : ∀ ωR, DetDom (WidthPending.recordBad st1 q y)
            (recordBadDetRaw (extend (WidthPending.recordBad st1 q y) ωR)
              (detSt (extend (WidthPending.recordBad st1 q y) ωR)) q y)
            (extend (WidthPending.recordBad st1 q y) ωR) := by
          intro ωR; rw [(hspec ωR).1]; exact (hspec ωR).2.2
        have hEqL : ∀ ωR,
            kDet (extend st1 ωR)
              ((y, recordBadDetRaw (extend st1 ωR) (detSt (extend st1 ωR)) q y), st1.cache.cacheQuery q y) =
            kDet (extend (WidthPending.recordBad st1 q y) ωR)
              ((y, recordBadDetRaw (extend (WidthPending.recordBad st1 q y) ωR)
                (detSt (extend (WidthPending.recordBad st1 q y) ωR)) q y), (WidthPending.recordBad st1 q y).cache) := by
          intro ωR; rw [(hspec ωR).1, hcacheEq]
        simp_rw [hEqL]
        exact hk (WidthPending.recordBad st1 q y) (fun ω => recordBadDetRaw ω (detSt ω) q y) y hi2 hd2
      cases h4 : wotsFrame q with
      | none =>
        simp only [bind_assoc, pure_bind]
        exact hmiss st hi rfl hd hba (fun _ _ _ h => by rw [h4] at h; cases h)
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩; dsimp only
        simp only [bind_assoc, pure_bind]
        apply ensureWotsTgt_step hD st detSt w hi hd
          (fun ω => (simulateQ shared (detachedQueryRaw ω (detSt ω) q)).run st.cache >>= kDet ω)
          (fun st1 _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => kBlind (WidthPending.recordBad st1 q y) y)
        intro st1 tgt hi1 htgt1 hnv1 hraw1 hfts1 hsd1 hsw1 hsm1 hlog1 hc1 hd1
        have hba1 : blindAllowedRaw st1 q = none := by
          have h0 : frame q = none := by
            cases hf : frame q with | none => rfl | some _ =>
              have := queryTag_eq_zero_of_frame hf; rw [queryTag_of_wotsFrame h4] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
          have h3 : hMsgFrame q = none := by
            cases hm : hMsgFrame q with | none => rfl | some _ =>
              have := queryTag_of_hMsgFrame hm; rw [queryTag_of_wotsFrame h4] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
          unfold blindAllowedRaw at hba ⊢
          rw [h0, h3, h4] at hba ⊢; dsimp only at hba ⊢
          rw [hraw1]
          cases hraw : st.wotsRawMap w with
          | none => rfl
          | some raw =>
            rw [hraw] at hba; dsimp only at hba ⊢
            by_cases hcond : (st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧
                inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c
            · rw [dif_pos hcond] at hba; cases hba
            · rw [dif_neg (by rw [hsw1, hnv1]; exact hcond)]
        rw [← hc1]
        exact hmiss st1 hi1 hc1 hd1 hba1 (fun w' _ _ hw' => by
          rw [h4] at hw'; injection hw' with hp; rw [← (Prod.mk.inj hp).1, htgt1]; rfl)

#print axioms blindQuery_step
end ShrincsGolfCandidate.Bgs4.WidthCouple
