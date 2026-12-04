import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthForge
import ShrincsGolfCandidate.Bgs4.WidthDetachInv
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
theorem verify_false_of_finalBad_false (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (st1 : DetState) (hdi1 : DetInv ω st1) (hbi1 : BadInv ω base st1)
    (forgery : Forgery bgs4Sizes) (remAfter : Nat)
    (hnotLog : ¬ st1.log.Contains forgery.message forgery.signature)
    (hfb : finalBadRaw (evalDetHash ω base
      (cut (fun _ => 1) (WidthProjected.verify (forgery.message, nodeLo (ω.v.nv topRootSite), forgery.signature)) remAfter) st1).2 = false) :
    evalWithAnswerFn (WidthFull.addressedTable base ω)
      (verifyTrimmed WidthFull.projectedProgram (nodeLo (ω.v.nv topRootSite)) st1.log forgery remAfter) = false := by
  set h := WidthFull.addressedTable base ω
  set pk := nodeLo (ω.v.nv topRootSite)
  set cutV := cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter
  obtain ⟨hdi2, hbi2, hsd2, hsw2, hsm2, hlg2, hgood2⟩ := evalDetHash_spec ω base cutV st1 hdi1 hbi1
  set st2 := (evalDetHash ω base cutV st1).2
  unfold finalBadRaw at hfb
  have hnb2 : st2.badNow = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).1
  have htag3F : st2.tag3Ans.any (fun y => decide (hMsgCovered st2.sd y)) = false :=
    (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hfb).1).2
  have htag4F : st2.tag4Ans.any (fun p => match st2.sw p.1 with | some (_, cw0) => decide (WidthBook.decode p.1.l.val p.2 = some cw0) | none => false) = false :=
    (Bool.or_eq_false_iff.mp hfb).2
  obtain ⟨_, hQcut⟩ := hgood2 hnb2
  unfold verifyTrimmed
  rw [evalWithAnswerFn_bind]
  change evalWithAnswerFn h (match evalWithAnswerFn h cutV with
    | some (some ()) => pure (decide (¬ st1.log.Contains forgery.message forgery.signature))
    | _ => pure false) = false
  cases hcut : evalWithAnswerFn h cutV with
  | none => rfl
  | some ou =>
    cases ou with
    | none => rfl
    | some u =>
      cases u
      exfalso
      obtain ⟨hver, hqSub⟩ := eval_cut_some_eq h (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter (some ()) hcut
      have hlogHas : st2.log.Contains forgery.message forgery.signature := by
        apply raw_no_forgery (h_real := h) (sk := ω.sk) (v := ω.v) (sd := st2.sd) (sw := st2.sw)
          (WidthFull.addressed_agrees base ω) hdi2.hcons
          (fun w ctr0 cw0 hw => by
          have hkEq : htMaxCtr w.l.val = htSearchCap M_WOTS w.l.val := (htSearchCap_M_WOTS w.l.val w.l.isLt).symm
          have hev := eval_searchLoop_eq_firstSome (WidthFull.addressedTable base ω)
            (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
            (WidthBook.decode w.l.val) (htSearchCap M_WOTS w.l.val) 0
            (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w))
            (fun c hc => by rw [Nat.zero_add]; exact WidthFull.addressedTable_wireHWots M_WOTS_le_pow24 base ω w c hc)
          rw [hkEq, hev]
          have hraw := hdi2.hswRaw w ctr0 cw0 hw
          rw [hraw]; simp)
          hver
          (fun q => allowedAnsRaw ω st1 q = some (h q) ∨ q ∈ st2.seenCase2)
          (fun q hq => hQcut q (hqSub q hq))
        · -- hCirc
          intro q s xs hQv hfr hmatch
          rcases hQv with hal | hseen
          · classical
            unfold allowedAnsRaw at hal; rw [hfr] at hal; dsimp only at hal
            split_ifs at hal with hcond
            exact ⟨hcond.1, fun u hu => hsd2.symm ▸ hsw2.symm ▸ hcond.2 u hu⟩
          · obtain ⟨hfo, hnoMatch, _, _⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hmatch
            rw [hnoMatch s xs hfr] at hmatch; cases hmatch
        · -- hWots
          intro q w c nd ctr0 cw0 hQv hwf hsw hdec
          rcases hQv with hal | hseen
          · classical
            unfold allowedAnsRaw at hal
            have htag : queryTag q = TAG_H_WOTS := queryTag_of_wotsFrame hwf
            have h0 : frame q = none := by
              cases hf : frame q with | none => rfl | some r =>
                have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_WOTS, TAG_CIRCUIT] at this
            have h3 : hMsgFrame q = none := by
              cases hm : hMsgFrame q with | none => rfl | some r =>
                have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_H_WOTS, TAG_H_MSG] at this
            rw [h0, h3, hwf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : WidthBook.decode w.l.val (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w) ⟨c, hcond.2.2.1⟩) = some cw0 := by
              change WidthBook.decode w.l.val (ω.wotsRaw w ⟨c, lt_of_lt_of_le hcond.2.2.1 (htSearchCap_le M_WOTS w.l.val)⟩) = some cw0
              rwa [hans]
            have hf1 := firstSome_eq_of_inSearchPrefix_some (WidthBook.decode w.l.val) (htSearchCap M_WOTS w.l.val)
              (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) c cw0 hcond.2.2 hdec'
            have hf2 := hdi2.hswRaw w ctr0 cw0 hsw
            rw [hf1] at hf2; injection hf2 with hp
            rcases Prod.mk.inj hp with ⟨hcEq, _⟩
            have hc24 : ctr0 < 2 ^ 24 :=
              lt_of_lt_of_le (lt_of_lt_of_le (hcEq ▸ hcond.2.2.1) (htSearchCap_le M_WOTS w.l.val)) M_WOTS_le_pow24
            exact ⟨by rw [hcEq, Nat.mod_eq_of_lt hc24], hcond.2.1⟩
          · exfalso
            obtain ⟨hfo, _, _, hmem4⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem4 w c nd hwf
            have hall := List.any_eq_false.mp htag4F (w, base q) hmem
            simp only [hsw, hdec, decide_true] at hall; exact hall trivial
        · -- hMsg
          intro q c r m gd hQv hmf hdec hcov
          rcases hQv with hal | hseen
          · classical
            unfold allowedAnsRaw at hal
            have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame hmf
            have h0 : frame q = none := by
              cases hf : frame q with | none => rfl | some rr =>
                have := queryTag_eq_zero_of_frame hf; rw [htag] at this; simp [TAG_H_MSG, TAG_CIRCUIT] at this
            rw [h0, hmf] at hal; dsimp only at hal
            split_ifs at hal with hcond
            injection hal with hans
            have hdec' : decodeHMsg (ω.ftsRaw m ⟨c, hcond.2.2.1⟩) = some gd := by rwa [hans]
            have hf1 := firstSome_eq_of_inSearchPrefix_some decodeHMsg M_FTS (ω.ftsRaw m) c gd hcond.2.2 hdec'
            obtain ⟨sig', hl', hs'⟩ := hdi2.hmsgs m (hsm2.symm ▸ hcond.1)
            refine ⟨sig', hl', (WidthFull.eval_signIdeal_addressedTable base ω m).trans hs', ?_, gd, ?_⟩
            · rw [hcond.2.1]; change ω.rLo m = ((WidthFull.addressedTable base ω) (wirePrfMsg (skPrfOf ω.sk) m)).extractLsb' 0 128
              rw [WidthFull.addressedTable_wirePrfMsg, extractLo_combinePrfAns]
            · rw [hcond.2.1]
              exact (eval_searchLoop_fts_addressed (show M_FTS < 2^32 by decide) base ω m).trans hf1
          · exfalso
            obtain ⟨hfo, _, hmem3, _⟩ := hbi2 hnb2 q hseen
            change h q = base q at hfo
            rw [hfo] at hdec
            have hmem := hmem3 c r m hmf
            have hall := List.any_eq_false.mp htag3F (base q) hmem
            have hmc : hMsgCovered st2.sd (base q) := by unfold hMsgCovered; rw [hdec]; exact hcov
            simp only [hmc, decide_true] at hall; exact hall trivial
      rw [hlg2] at hlogHas
      exact hnotLog hlogHas

end ShrincsGolfCandidate.Bgs4.WidthDetach
