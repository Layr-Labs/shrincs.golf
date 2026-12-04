import ShrincsGolfCandidate.Bgs4.WidthCoupleReveal
import ShrincsGolfCandidate.Bgs4.WidthCoupleTgt
import ShrincsGolfCandidate.Bgs4.WidthCoupleGeometry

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
theorem blindSignFromRaw_step {mFts mWots : Nat} {D : Finset Query} (hD : FullDomain D)
    (st : BlindState mFts mWots) (detSt : FullSecrets mFts mWots → DetState)
    (msg : Message) (rawFts : Fin mFts → BitVec 256)
    (hfts : st.ftsMap msg = some rawFts)
    (hi : BlindInv st) (hd : ∀ ωRest, DetDom st (detSt (extend st ωRest)) (extend st ωRest))
    (kDet : FullSecrets mFts mWots → Option (Bytes S_BYTES) → DetState → QueryCache HashSpec → ProbComp Bool)
    (kBlind : BlindState mFts mWots → Option (Bytes S_BYTES) → ProbComp Bool)
    (hk : ∀ st' (detSt' : FullSecrets mFts mWots → DetState) osig, BlindInv st' →
      (∀ ωRest, DetDom st' (detSt' (extend st' ωRest)) (extend st' ωRest)) →
      Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
        kDet (extend st' ωRest) osig (detSt' (extend st' ωRest)) st'.cache] ≤
      Pr[= true | kBlind st' osig]) :
    Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωRest =>
      let ω := extend st ωRest
      let p := signStepDetRaw ω (detSt ω) msg
      kDet ω p.1 p.2 st.cache] ≤
    Pr[= true | blindSignFromRawRaw st msg rawFts >>= fun r => kBlind r.2 r.1] := by
  unfold blindSignFromRawRaw
  generalize hF : firstSome decodeHMsg mFts rawFts = oFts
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · simp only [pure_bind]
    set st' : BlindState mFts mWots := { st with log := st.log ++ [⟨msg, none⟩] }
    have hi' : BlindInv st' := ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hi.hpending⟩
    have hd' : ∀ ωR, DetDom st' (signStepDetRaw (extend st' ωR) (detSt (extend st' ωR)) msg).2 (extend st' ωR) := by
      intro ωR
      have hd0 := hd ωR
      have hfEq : firstSome decodeHMsg mFts ((extend st' ωR).ftsRaw msg) = none := by
        simpa [st', extend, hfts] using hF
      unfold signStepDetRaw; rw [hfEq]
      refine ⟨hd0.hsd, hd0.hsw, hd0.hsm, ?_, hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
      change (detSt (extend st ωR)).log ++ [⟨msg, none⟩] = st.log ++ [⟨msg, none⟩]
      rw [hd0.hlog]
    have hrew : ∀ ωR,
        (let ω := extend st ωR; let p := signStepDetRaw ω (detSt ω) msg; kDet ω p.1 p.2 st.cache) =
        kDet (extend st' ωR) none (signStepDetRaw (extend st' ωR) (detSt (extend st' ωR)) msg).2 st'.cache := by
      intro ωR
      have hfEq : firstSome decodeHMsg mFts ((extend st ωR).ftsRaw msg) = none := by
        simpa [extend, hfts] using hF
      have hp1 : (signStepDetRaw (extend st ωR) (detSt (extend st ωR)) msg).1 = none := by
        unfold signStepDetRaw; rw [hfEq]
      dsimp only; rw [hp1]; rfl
    simp_rw [hrew]
    exact hk st' (fun ω => (signStepDetRaw ω (detSt ω) msg).2) none hi' hd'
  · dsimp only
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    simp only [bind_assoc]
    apply ensureWotsRaw_step hD st detSt (wotsLeafOfPos ⟨0, by decide⟩ pos) hi hd
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st0 r0 hi0 hr0 hfts0 hsd0 hsw0 hsm0 hlog0 hc0 hrm0 hd0
    apply ensureWotsRaw_step hD st0 detSt (wotsLeafOfPos ⟨1, by decide⟩ pos) hi0 hd0
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st1 r1 hi1 hr1 hfts1 hsd1 hsw1 hsm1 hlog1 hc1 hrm1 hd1
    apply ensureWotsRaw_step hD st1 detSt (wotsLeafOfPos ⟨2, by decide⟩ pos) hi1 hd1
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st2 r2 hi2 hr2 hfts2 hsd2 hsw2 hsm2 hlog2 hc2 hrm2 hd2
    apply ensureWotsRaw_step hD st2 detSt (wotsLeafOfPos ⟨3, by decide⟩ pos) hi2 hd2
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st3 r3 hi3 hr3 hfts3 hsd3 hsw3 hsm3 hlog3 hc3 hrm3 hd3
    have hfts3m : st3.ftsMap msg = some rawFts := by rw [hfts3, hfts2, hfts1, hfts0, hfts]
    have hc3Eq : st3.cache = st.cache := by rw [hc3, hc2, hc1, hc0]
    have hr0_3 : st3.wotsRawMap (wotsLeafOfPos ⟨0, by decide⟩ pos) = some r0 :=
      hrm3 _ _ (hrm2 _ _ (hrm1 _ _ hr0))
    have hr1_3 : st3.wotsRawMap (wotsLeafOfPos ⟨1, by decide⟩ pos) = some r1 :=
      hrm3 _ _ (hrm2 _ _ hr1)
    have hr2_3 : st3.wotsRawMap (wotsLeafOfPos ⟨2, by decide⟩ pos) = some r2 :=
      hrm3 _ _ hr2
    have hfail : ∀ (hnone : (match
          firstSome (WidthBook.decode 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0),
          firstSome (WidthBook.decode 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1),
          firstSome (WidthBook.decode 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2),
          firstSome (WidthBook.decode 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
        | some _, some _, some _, some _ => false | _, _, _, _ => true) = true),
        Pr[= true | sampleFullSecrets mFts mWots D >>= fun ωR =>
          let ω := extend st3 ωR
          kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache] ≤
        Pr[= true | kBlind { st3 with log := st3.log ++ [⟨msg, none⟩] } none] := by
      intro hnone
      set st' : BlindState mFts mWots := { st3 with log := st3.log ++ [⟨msg, none⟩] }
      have hi' : BlindInv st' := ⟨hi3.hcons, hi3.hsv, hi3.hnv, hi3.hrLo, hi3.hftsSigned, hi3.hwotsSigned, hi3.hwotsRawPatch, hi3.hpending⟩
      have hssNone : ∀ ωR,
          let d := detSt (extend st3 ωR)
          signStepDetRaw (extend st3 ωR) d msg = (none, { d with log := d.log ++ [⟨msg, none⟩] }) := by
        intro ωR
        have hfEq : firstSome decodeHMsg mFts ((extend st3 ωR).ftsRaw msg) = some (ctrFts, gd) := by
          simpa [extend, hfts3m] using hF
        have h0Eq : (extend st3 ωR).wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) = r0 := by unfold extend; dsimp only; rw [hr0_3]
        have h1Eq : (extend st3 ωR).wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) = r1 := by unfold extend; dsimp only; rw [hr1_3]
        have h2Eq : (extend st3 ωR).wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) = r2 := by unfold extend; dsimp only; rw [hr2_3]
        have h3Eq : (extend st3 ωR).wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) = r3 := by unfold extend; dsimp only; rw [hr3]
        dsimp only
        unfold signStepDetRaw; rw [hfEq]; dsimp only
        rw [h0Eq, h1Eq, h2Eq, h3Eq]
        generalize firstSome (WidthBook.decode 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) = o0 at hnone ⊢
        generalize firstSome (WidthBook.decode 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) = o1 at hnone ⊢
        generalize firstSome (WidthBook.decode 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) = o2 at hnone ⊢
        generalize firstSome (WidthBook.decode 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) = o3 at hnone ⊢
        rcases o0 with _ | ⟨_, _⟩; · rfl
        rcases o1 with _ | ⟨_, _⟩; · rfl
        rcases o2 with _ | ⟨_, _⟩; · rfl
        rcases o3 with _ | ⟨_, _⟩; · rfl
        cases hnone
      have hd' : ∀ ωR, DetDom st' (signStepDetRaw (extend st' ωR) (detSt (extend st' ωR)) msg).2 (extend st' ωR) := by
        intro ωR
        have hd0 := hd3 ωR
        change DetDom st' (signStepDetRaw (extend st3 ωR) (detSt (extend st3 ωR)) msg).2 (extend st3 ωR)
        rw [hssNone ωR]
        exact ⟨hd0.hsd, hd0.hsw, hd0.hsm, by simp [st', hd0.hlog], hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
      have hrew : ∀ ωR,
          kDet (extend st3 ωR)
            (signStepDetRaw (extend st3 ωR) (detSt (extend st3 ωR)) msg).1
            (signStepDetRaw (extend st3 ωR) (detSt (extend st3 ωR)) msg).2 st.cache =
          kDet (extend st' ωR) none (signStepDetRaw (extend st' ωR) (detSt (extend st' ωR)) msg).2 st'.cache := by
        intro ωR
        have hExt' : extend st' ωR = extend st3 ωR := rfl
        have hc' : st'.cache = st.cache := hc3Eq
        rw [hExt', hc', hssNone ωR]
      simp_rw [hrew]
      exact hk st' (fun ω => (signStepDetRaw ω (detSt ω) msg).2) none hi' hd'
    generalize hw0 : firstSome (WidthBook.decode 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0) = o0 at hfail ⊢
    generalize hw1 : firstSome (WidthBook.decode 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1) = o1 at hfail ⊢
    generalize hw2 : firstSome (WidthBook.decode 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2) = o2 at hfail ⊢
    generalize hw3 : firstSome (WidthBook.decode 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) = o3 at hfail ⊢
    rcases o0 with _ | ⟨c0, cw0⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · simp only [pure_bind]; exact hfail rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · simp only [pure_bind]; exact hfail rfl
    dsimp only
    let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
    let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
    simp only [bind_assoc, pure_bind]
    apply revealRLo_step hD st3 detSt msg hi3.hpending hd3
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st5 r hr5 hr5Dom hsv5 hnv5 hfts5 htgt5 hraw5 hsd5 hsw5 hsm5 hlog5 hc5 hpend5 hd5
    apply revealLabels_step hD (sigDisclosedLabels gd cws) st5 detSt hpend5 hd5
      (fun ω => kDet ω (signStepDetRaw ω (detSt ω) msg).1 (signStepDetRaw ω (detSt ω) msg).2 st.cache) _
    intro st6 hsv6 hnv6 hr6 hfts6 htgt6 hraw6 hsd6 hsw6 hsm6 hlog6 hc6 hpend6 hd6
    let sig := encodeSig
      { r := r
        nodes := canonicalSigNodes (WidthAction.values (partialCircuitVals st6)) gd cws
        ctrFts := BitVec.ofNat 26 ctrFts
        ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
    set st7 : BlindState mFts mWots :=
      { st6 with
        sd := gd :: st6.sd
        sw := updateSw4 st6.sw pos ctrs cws
        signedMsgs := msg :: st6.signedMsgs
        log := st6.log ++ [⟨msg, some sig⟩] }
    have hRaw4 : ∀ l : Fin D_LAYERS, ∃ rawL, st6.wotsRawMap (wotsLeafOfPos l pos) = some rawL ∧
        firstSome (WidthBook.decode l.val) (htSearchCap mWots l.val)
          (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) rawL) = some (ctrs l, cws l) := by
      intro l; rw [hraw6, hraw5]
      fin_cases l
      · exact ⟨r0, hr0_3, hw0⟩
      · exact ⟨r1, hr1_3, hw1⟩
      · exact ⟨r2, hr2_3, hw2⟩
      · exact ⟨r3, hr3, hw3⟩
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st6.sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      rw [hsw6, hsw5] at hp
      obtain ⟨rawL, _, hrawL, _, hfsL, _⟩ := hi3.hwotsSigned _ p.1 p.2 hp
      obtain ⟨rawL', hrawL', hfsL'⟩ := hRaw4 l
      rw [hraw6, hraw5, hrawL] at hrawL'; injection hrawL' with hreq; subst hreq
      change firstSome (WidthBook.decode l.val) (htSearchCap mWots l.val)
        (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) rawL) = some (p.1, p.2) at hfsL
      rw [hfsL] at hfsL'
      exact Option.some.inj hfsL'
    have hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
      intro l
      obtain ⟨rawL, _, hfsL⟩ := hRaw4 l
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (WidthBook.decode l.val) (htSearchCap mWots l.val) _ (ctrs l) (cws l) hfsL
      exact ((WidthBook.some_iff l.val _ _).mp hdec).2.1
    have hi7 : BlindInv st7 := by
      refine ⟨signedConsistent_updateSw4 (hsw6 ▸ hsw5 ▸ hsd6 ▸ hsd5 ▸ hi3.hcons) gd ctrs cws hagree hval,
        ?_, ?_, ?_, ?_, ?_, ?_, hpend6⟩
      · intro sd'
        rw [disclosed_updateSw4_iff gd ctrs cws hagree (.inl sd')]
        have h1 := hsv6 sd'; rw [hsv5, hi3.hsv, ← hsd5, ← hsw5, ← hsd6, ← hsw6] at h1
        exact h1
      · intro s'
        rw [disclosed_updateSw4_iff gd ctrs cws hagree (.inr s')]
        have h1 := hnv6 s'; rw [hnv5, hi3.hnv, ← hsd5, ← hsw5, ← hsd6, ← hsw6] at h1
        exact h1
      · intro m'
        change (st6.rLoMap m').isSome = true ↔ m' ∈ msg :: st6.signedMsgs
        rw [hr6, hr5Dom, hi3.hrLo, hsm6, hsm5, List.mem_cons, or_comm]
      · intro m' hm'
        change (st6.ftsMap m').isSome = true
        rw [hfts6, hfts5]
        rcases List.mem_cons.mp hm' with rfl | hrest
        · rw [hfts3m]; rfl
        · rw [hsm6, hsm5] at hrest; exact hi3.hftsSigned m' hrest
      · intro w ctr' cw' hw'
        change updateSw4 st6.sw pos ctrs cws w = some (ctr', cw') at hw'
        by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
        · rcases hex with ⟨l, rfl⟩
          rw [updateSw4_apply_layer] at hw'
          injection hw' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          obtain ⟨rawL, hrawL, hfsL⟩ := hRaw4 l
          have hraw3 : st3.wotsRawMap (wotsLeafOfPos l pos) = some rawL := by rwa [hraw6, hraw5] at hrawL
          obtain ⟨tgtL, htgtL, hcwL⟩ := hi3.hwotsRawPatch _ rawL hraw3
          exact ⟨rawL, tgtL, hrawL, by rw [htgt6, htgt5]; exact htgtL, hfsL, hcwL _ _ hfsL⟩
        · push Not at hex
          rw [updateSw4_apply_of_ne _ _ _ _ hex, hsw6, hsw5] at hw'
          obtain ⟨rawL, tgtL, hrawL, htgtL, hfsL, hcwL⟩ := hi3.hwotsSigned w ctr' cw' hw'
          exact ⟨rawL, tgtL, by rw [hraw6, hraw5]; exact hrawL, by rw [htgt6, htgt5]; exact htgtL, hfsL, hcwL⟩
      · intro w raw' hraw'
        change st6.wotsRawMap w = some raw' at hraw'
        rw [hraw6, hraw5] at hraw'
        obtain ⟨tgtL, htgtL, hcwL⟩ := hi3.hwotsRawPatch w raw' hraw'
        exact ⟨tgtL, by rw [htgt6, htgt5]; exact htgtL, hcwL⟩
    have hsigEq : ∀ ωR,
        encodeSig
          { r := (extend st6 ωR).rLo msg
            nodes := canonicalSigNodes (WidthAction.values (extend st6 ωR).v) gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) } = sig := by
      intro ωR
      have hrEq : (extend st6 ωR).rLo msg = r := by simp [extend, hr6, hr5]
      have hnodesEq : canonicalSigNodes (WidthAction.values (extend st6 ωR).v) gd cws =
          canonicalSigNodes (WidthAction.values (partialCircuitVals st6)) gd cws := by
        apply canonicalSigNodes_congr; intro u hu
        cases u with
        | inl sd' =>
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hsv6 sd').mpr (Or.inr hu))
          simp [labelNode, WidthAction.values, partialCircuitVals, extend, hx]
        | inr s' =>
          obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp ((hnv6 s').mpr (Or.inr hu))
          simp [labelNode, WidthAction.values, partialCircuitVals, extend, hnd]
      simp only [sig, hrEq, hnodesEq]
    have hssSome : ∀ ωR,
        let d := detSt (extend st6 ωR)
        signStepDetRaw (extend st6 ωR) d msg =
          (some sig,
            { d with
              sd := gd :: d.sd
              sw := updateSw4 d.sw pos ctrs cws
              signedMsgs := msg :: d.signedMsgs
              log := d.log ++ [⟨msg, some sig⟩] }) := by
      intro ωR
      have hfEq : firstSome decodeHMsg mFts ((extend st6 ωR).ftsRaw msg) = some (ctrFts, gd) := by
        simpa [extend, hfts6, hfts5, hfts3m] using hF
      have h0Eq : (extend st6 ωR).wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) = r0 := by unfold extend; dsimp only; rw [hraw6, hraw5, hr0_3]
      have h1Eq : (extend st6 ωR).wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) = r1 := by unfold extend; dsimp only; rw [hraw6, hraw5, hr1_3]
      have h2Eq : (extend st6 ωR).wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) = r2 := by unfold extend; dsimp only; rw [hraw6, hraw5, hr2_3]
      have h3Eq : (extend st6 ωR).wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) = r3 := by unfold extend; dsimp only; rw [hraw6, hraw5, hr3]
      dsimp only
      unfold signStepDetRaw; rw [hfEq]; dsimp only
      rw [h0Eq, h1Eq, h2Eq, h3Eq, hw0, hw1, hw2, hw3]; dsimp only
      change (some (encodeSig
        { r := (extend st6 ωR).rLo msg
          nodes := canonicalSigNodes (WidthAction.values (extend st6 ωR).v) gd cws
          ctrFts := BitVec.ofNat 26 ctrFts
          ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }), _) = _
      rw [hsigEq ωR]
    have hExt7 : ∀ ωR, extend st7 ωR = extend st6 ωR := fun _ => rfl
    have hd7 : ∀ ωR, DetDom st7 (signStepDetRaw (extend st7 ωR) (detSt (extend st7 ωR)) msg).2 (extend st7 ωR) := by
      intro ωR; rw [hExt7 ωR, hssSome ωR]
      have hd0 := hd6 ωR
      exact ⟨by simp [st7, hd0.hsd], by simp [st7, hd0.hsw], by simp [st7, hd0.hsm],
        by simp [st7, hd0.hlog], hd0.hseen, hd0.hbad, hd0.htag3, hd0.htag4⟩
    have hc7 : st7.cache = st.cache := by change st6.cache = st.cache; rw [hc6, hc5, hc3Eq]
    have hrew : ∀ ωR,
        kDet (extend st6 ωR)
          (signStepDetRaw (extend st6 ωR) (detSt (extend st6 ωR)) msg).1
          (signStepDetRaw (extend st6 ωR) (detSt (extend st6 ωR)) msg).2 st.cache =
        kDet (extend st7 ωR) (some sig) (signStepDetRaw (extend st7 ωR) (detSt (extend st7 ωR)) msg).2 st7.cache := by
      intro ωR; rw [hExt7 ωR, hc7, hssSome ωR]
    simp_rw [hrew]
    exact hk st7 (fun ω => (signStepDetRaw ω (detSt ω) msg).2) (some sig) hi7 hd7


end ShrincsGolfCandidate.Bgs4.WidthCouple
