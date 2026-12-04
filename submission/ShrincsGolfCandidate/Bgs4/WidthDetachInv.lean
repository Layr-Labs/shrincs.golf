import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthDetachStep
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
theorem detInv_signStepDet {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState)
    (hdi : DetInv ω st) (hbi : BadInv ω base st) (msg : Message) :
    DetInv ω (signStepDetRaw ω st msg).2 ∧ BadInv ω base (signStepDetRaw ω st msg).2 ∧
    (signStepDetRaw ω st msg).2.log = st.log ++ [⟨msg, WidthFull.signPlanted ω msg⟩] := by
  have hfst := signStepDet_fstRaw ω st msg
  have hlogMono : ∀ (x : SigningLog bgs4Sizes) (m : Message) (s' : Bytes S_BYTES),
      st.log.Contains m s' → (st.log ++ x).Contains m s' := by
    rintro x m s' ⟨e, he, h1, h2⟩
    exact ⟨e, List.mem_append_left x he, h1, h2⟩
  unfold signStepDetRaw at hfst ⊢
  generalize hf : firstSome decodeHMsg mFts (ω.ftsRaw msg) = oFts at hfst ⊢
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · dsimp only at hfst ⊢
    refine ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
      hbi, by rw [← hfst]⟩
  · dsimp only at hfst ⊢
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    generalize hw0 : firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
      (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0 at hfst ⊢
    generalize hw1 : firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
      (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1 at hfst ⊢
    generalize hw2 : firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
      (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2 at hfst ⊢
    generalize hw3 : firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
      (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3 at hfst ⊢
    rcases o0 with _ | ⟨c0, cw0⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o1 with _ | ⟨c1, cw1⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o2 with _ | ⟨c2, cw2⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    rcases o3 with _ | ⟨c3, cw3⟩
    · dsimp only at hfst ⊢
      exact ⟨⟨hdi.hcons, hdi.hswRaw, fun m hm => let ⟨s', hl, hs⟩ := hdi.hmsgs m hm; ⟨s', hlogMono _ m s' hl, hs⟩⟩,
        hbi, by rw [← hfst]⟩
    dsimp only at hfst ⊢
    let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
    let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
    have hFirst4 : ∀ l : Fin D_LAYERS,
        firstSome (WidthBook.decode l.val) (htSearchCap mWots l.val)
          (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) =
          some (ctrs l, cws l) := by
      intro l; fin_cases l
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st.sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      have h1 := hdi.hswRaw _ p.1 p.2 hp
      change firstSome (WidthBook.decode l.val) (htSearchCap mWots l.val)
        (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos))) = some (p.1, p.2) at h1
      rw [hFirst4 l] at h1
      have h2 := Option.some.inj h1
      exact Prod.ext (Prod.mk.inj h2).1.symm (Prod.mk.inj h2).2.symm
    have hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l) := by
      intro l
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (WidthBook.decode l.val) (htSearchCap mWots l.val) _ (ctrs l) (cws l) (hFirst4 l)
      exact ((WidthBook.some_iff l.val _ _).mp hdec).2.1
    refine ⟨⟨signedConsistent_updateSw4 hdi.hcons gd ctrs cws hagree hval, ?_, ?_⟩, hbi, by rw [← hfst]⟩
    · intro w ctr' cw' hw'
      change updateSw4 st.sw pos ctrs cws w = some (ctr', cw') at hw'
      by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
      · rcases hex with ⟨l, rfl⟩
        have hu := updateSw4_apply_layer st.sw pos ctrs cws l
        rw [hu] at hw'
        have hp := Option.some.inj hw'
        have h1 : ctrs l = ctr' := (Prod.mk.inj hp).1
        have h2 : cws l = cw' := (Prod.mk.inj hp).2
        rw [← h1, ← h2]; exact hFirst4 l
      · push Not at hex
        rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw'
        exact hdi.hswRaw w ctr' cw' hw'
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · refine ⟨_, ?_, hfst.symm⟩
        exact ⟨⟨m, some _⟩, List.mem_append_right st.log List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨s', hl, hs⟩ := hdi.hmsgs m hrest
        exact ⟨s', hlogMono _ m s' hl, hs⟩

theorem signStepDet_badNow {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (msg : Message) :
    (signStepDetRaw ω st msg).2.badNow = st.badNow := by
  unfold signStepDetRaw
  generalize firstSome decodeHMsg mFts (ω.ftsRaw msg) = oFts
  rcases oFts with _ | ⟨ctrFts, gd⟩
  · rfl
  · dsimp only
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    generalize firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
      (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos))) = o0
    generalize firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
      (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos))) = o1
    generalize firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
      (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos))) = o2
    generalize firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
      (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos))) = o3
    rcases o0 with _ | ⟨c0, cw0⟩; · rfl
    rcases o1 with _ | ⟨c1, cw1⟩; · rfl
    rcases o2 with _ | ⟨c2, cw2⟩; · rfl
    rcases o3 with _ | ⟨c3, cw3⟩; · rfl
    rfl

/-- Deterministic evaluation of `detachedRunHashRaw` under fixed `base`. -/
noncomputable def evalDetHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) :
    OracleComp HashSpec α → DetState → α × DetState :=
  OracleComp.construct
    (fun a st => (a, st))
    (fun q _ recur st =>
      match allowedAnsRaw ω st q with
      | some ans => recur ans st
      | none => recur (base q) (recordBadDetRaw ω st q (base q)))

theorem simulateQ_fixed_detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) (st : DetState) :
    simulateQ (fixed base) (detachedRunHashRaw ω p st) = pure (evalDetHash ω base p st) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [detachedRunHashRaw, evalDetHash]
  | query_bind q k ih =>
    change simulateQ (fixed base) (detachedQueryRaw ω st q >>= fun r => detachedRunHashRaw ω (k r.1) r.2) = _
    unfold detachedQueryRaw
    cases hal : allowedAnsRaw ω st q with
    | some ans =>
      simp only [pure_bind, ih ans st]
      simp [evalDetHash, hal]
    | none =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, fixed]
      rw [ih (base q) (recordBadDetRaw ω st q (base q))]
      simp [evalDetHash, hal]

theorem evalDetHash_query_bind {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : DetState) :
    evalDetHash ω base ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      match allowedAnsRaw ω st q with
      | some ans => evalDetHash ω base (k ans) st
      | none => evalDetHash ω base (k (base q)) (recordBadDetRaw ω st q (base q)) := by
  simp [evalDetHash]

theorem allowedAns_congr {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {st1 st2 : DetState} (hsd : st1.sd = st2.sd) (hsw : st1.sw = st2.sw)
    (hsm : st1.signedMsgs = st2.signedMsgs) (q : Query) :
    allowedAnsRaw ω st1 q = allowedAnsRaw ω st2 q := by
  cases st1; cases st2; dsimp only at hsd hsw hsm; subst hsd hsw hsm; rfl

theorem recordBadDet_badNow_false {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256)
    (h : (recordBadDetRaw ω st q y).badNow = false) : st.badNow = false := by
  unfold recordBadDetRaw at h
  by_cases hs : q ∈ st.seenCase2
  · rwa [if_pos hs] at h
  · rw [if_neg hs] at h; dsimp only at h
    cases h0 : frame q with
    | some p => rw [h0] at h; exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1).1
    | none =>
      rw [h0] at h; dsimp only at h
      split_ifs at h
      · exact (Bool.or_eq_false_iff.mp h).1
      · exact (Bool.or_eq_false_iff.mp h).1
      · cases h3 : hMsgFrame q with
        | some p => rw [h3] at h; exact (Bool.or_eq_false_iff.mp h).1
        | none =>
          rw [h3] at h; dsimp only at h
          cases h4 : wotsFrame q with
          | some p => rw [h4] at h; exact (Bool.or_eq_false_iff.mp h).1
          | none => rw [h4] at h; exact h

theorem evalDetHash_spec {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, DetInv ω st → BadInv ω base st →
      let r := evalDetHash ω base p st
      DetInv ω r.2 ∧ BadInv ω base r.2 ∧
      r.2.sd = st.sd ∧ r.2.sw = st.sw ∧ r.2.signedMsgs = st.signedMsgs ∧ r.2.log = st.log ∧
      (r.2.badNow = false →
        r.1 = evalWithAnswerFn (WidthFull.addressedTable base ω) p ∧
        ∀ q ∈ queriedOn (WidthFull.addressedTable base ω) p,
          allowedAnsRaw ω st q = some (WidthFull.addressedTable base ω q) ∨ q ∈ r.2.seenCase2) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st hdi hbi
    refine ⟨hdi, hbi, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun q hq => by simp [queriedOn] at hq⟩⟩
  | query_bind q k ih =>
    intro st hdi hbi
    dsimp only
    rw [evalDetHash_query_bind]
    cases hal : allowedAnsRaw ω st q with
    | some ans =>
      have hfo : WidthFull.addressedTable base ω q = ans := allowed_eq_addressed ω base st hal
      obtain ⟨hdi', hbi', hsd, hsw, hsm, hlg, hgood⟩ := ih ans st hdi hbi
      refine ⟨hdi', hbi', hsd, hsw, hsm, hlg, fun hnb => ?_⟩
      obtain ⟨hval, hqs⟩ := hgood hnb
      refine ⟨by change _ = evalWithAnswerFn (WidthFull.addressedTable base ω) (k (WidthFull.addressedTable base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (WidthFull.addressedTable base ω) (k (WidthFull.addressedTable base ω q)) at hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact Or.inl (by rw [hfo]; exact hal)
      · rw [hfo] at hrest; exact hqs q' hrest
    | none =>
      obtain ⟨hstep, hbi1, hsd1, hsw1, hsm1, hlg1⟩ := recordBadDet_step ω base st hbi q hal
      set st1 := recordBadDetRaw ω st q (base q)
      have hdi1 : DetInv ω st1 := ⟨hsd1 ▸ hsw1 ▸ hdi.hcons, hsw1 ▸ hdi.hswRaw, hsm1 ▸ hlg1 ▸ hdi.hmsgs⟩
      obtain ⟨hdi2, hbi2, hsd2, hsw2, hsm2, hlg2, hgood2⟩ := ih (base q) st1 hdi1 hbi1
      have hqSeen1 : q ∈ st1.seenCase2 := by
        dsimp only [st1]; unfold recordBadDetRaw
        by_cases hs : q ∈ st.seenCase2
        · rw [if_pos hs]; exact hs
        · rw [if_neg hs]; dsimp only
          cases frame q with
          | some _ => exact List.mem_cons_self
          | none =>
            split_ifs
            · exact List.mem_cons_self
            · exact List.mem_cons_self
            · cases hMsgFrame q with
              | some _ => exact List.mem_cons_self
              | none =>
                cases wotsFrame q with
                | some _ => exact List.mem_cons_self
                | none => exact List.mem_cons_self
      have hseenMono : ∀ x ∈ st1.seenCase2, x ∈ (evalDetHash ω base (k (base q)) st1).2.seenCase2 := by
        -- Monotonicity of seenCase2 along evalDetHash
        have hmono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState) (x : Query),
            x ∈ s0.seenCase2 → x ∈ (evalDetHash ω base p' s0).2.seenCase2 := by
          intro β p'
          induction p' using OracleComp.inductionOn with
          | pure _ => intro _ _ hx; exact hx
          | query_bind q0 k0 ih0 =>
            intro s0 x hx
            rw [evalDetHash_query_bind]
            cases allowedAnsRaw ω s0 q0 with
            | some a => exact ih0 a s0 x hx
            | none =>
              apply ih0 (base q0) (recordBadDetRaw ω s0 q0 (base q0)) x
              unfold recordBadDetRaw
              by_cases hs : q0 ∈ s0.seenCase2
              · rw [if_pos hs]; exact hx
              · rw [if_neg hs]; dsimp only
                cases frame q0 with
                | some _ => exact List.mem_cons_of_mem _ hx
                | none =>
                  split_ifs
                  · exact List.mem_cons_of_mem _ hx
                  · exact List.mem_cons_of_mem _ hx
                  · cases hMsgFrame q0 with
                    | some _ => exact List.mem_cons_of_mem _ hx
                    | none =>
                      cases wotsFrame q0 with
                      | some _ => exact List.mem_cons_of_mem _ hx
                      | none => exact List.mem_cons_of_mem _ hx
        exact hmono (k (base q)) st1
      have hbadMono : ∀ {β : Type} (p' : OracleComp HashSpec β) (s0 : DetState),
          (evalDetHash ω base p' s0).2.badNow = false → s0.badNow = false := by
        intro β p'
        induction p' using OracleComp.inductionOn with
        | pure _ => intro _ h; exact h
        | query_bind q0 k0 ih0 =>
          intro s0 h
          rw [evalDetHash_query_bind] at h
          cases hal0 : allowedAnsRaw ω s0 q0 with
          | some a => rw [hal0] at h; exact ih0 a s0 h
          | none =>
            rw [hal0] at h
            have h1 := ih0 (base q0) (recordBadDetRaw ω s0 q0 (base q0)) h
            exact recordBadDet_badNow_false ω s0 q0 (base q0) h1
      refine ⟨hdi2, hbi2, hsd2.trans hsd1, hsw2.trans hsw1, hsm2.trans hsm1, hlg2.trans hlg1, fun hnb2 => ?_⟩
      have hnb1 : st1.badNow = false := hbadMono (k (base q)) st1 hnb2
      have hfo : WidthFull.addressedTable base ω q = base q := (hstep hnb1).2
      obtain ⟨hval, hqs⟩ := hgood2 hnb2
      refine ⟨by change _ = evalWithAnswerFn (WidthFull.addressedTable base ω) (k (WidthFull.addressedTable base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (WidthFull.addressedTable base ω) (k (WidthFull.addressedTable base ω q)) at hq'
      rcases List.mem_cons.mp hq' with hEq | hrest
      · rw [hEq]; exact Or.inr (hseenMono q hqSeen1)
      · rw [hfo] at hrest
        rcases hqs q' hrest with hal' | hs'
        · exact Or.inl ((allowedAns_congr ω hsd1 hsw1 hsm1 q').symm.trans hal')
        · exact Or.inr hs'

end ShrincsGolfCandidate.Bgs4.WidthDetach
