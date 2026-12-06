import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimB1
import ShrincsGolfCandidate.Cubic3S.Security.NoForgery
import ShrincsGolfCandidate.Lib.QueriedOn

/-!
# Cubic3S Track S3: Detached Invariants, One-Query & One-Sign Steps, & Deterministic Hash Runs (`Sim/BlindSimB2.lean`)

Port of `Bgs4/Ext2899/BlindSim2899B2.lean` onto `Cubic3S`:
- `allowedAns_of_hMsgFrame`, `allowedAns_eq_fullOverlay`, `allowedAns_congr`.
- `DetInv` & `BadInv` (covering both `TAG_FTS_PRF` and `TAG_WOTS_PRF`), `recordBadDet_step`.
- `detInv_signStepDetFixed` (dependent `SignedWots`, using `SignIface.val_sound`).
- `evalDetHash`, `simulateQ_fixed_detachedRunHash`, `evalDetHash_mono`, `evalDetHash_spec`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Cubic3S.Security.Localize
open ShrincsGolfCandidate.Cubic3S.Security.NoForgery
open ShrincsGolfCandidate.Lib.FiniteTable
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. Small Helpers -/

theorem simulateQ_fixed_liftM' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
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

theorem eval_cut_some_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ (rem : Nat) (res : α),
      evalWithAnswerFn h (cut (fun _ => 1) p rem) = some res →
      evalWithAnswerFn h p = res ∧
      ∀ q ∈ queriedOn h p, q ∈ queriedOn h (cut (fun _ => 1) p rem) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem res hcut
    simp only [cut_pure, evalWithAnswerFn_pure, Option.some.injEq] at hcut
    exact ⟨hcut, fun q hq => by simp [queriedOn] at hq⟩
  | query_bind q k ih =>
    intro rem res hcut
    rw [cut_query] at hcut ⊢
    by_cases h1 : 1 ≤ rem
    · rw [if_pos h1] at hcut ⊢
      change evalWithAnswerFn h (cut (fun _ => 1) (k (h q)) (rem - 1)) = some res at hcut
      obtain ⟨heq, hsub⟩ := ih (h q) (rem - 1) res hcut
      refine ⟨heq, fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn h (k (h q)) at hq'
      change q' ∈ q :: queriedOn h (cut (fun _ => 1) (k (h q)) (rem - 1))
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem q (hsub q' hrest)
    · rw [if_neg h1, evalWithAnswerFn_pure] at hcut; cases hcut

theorem decodeHWots_valid {l : Nat} {a : BitVec 256} {d : WotsDigits l}
    (h : decodeHWots l a = some d) : ValidWots l d := by
  unfold decodeHWots at h
  dsimp only at h
  split_ifs at h with _ hv
  injection h with hd
  exact hd ▸ hv

theorem allowedAns_of_hMsgFrame {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    {q : Query} {res : RVal × Message} (h : hMsgFrame q = some res) : allowedAns ω st q = none := by
  unfold allowedAns
  rw [frame_eq_none_of_hMsgFrame h, wotsFrame_eq_none_of_hMsgFrame h]

theorem allowedAns_eq_fullOverlay {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAns ω st q = some ans) :
    fullOverlay base ω q = ans := by
  classical
  unfold allowedAns at hal
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩
    rw [h0] at hal; dsimp only at hal
    split_ifs at hal with hcond
    injection hal with hans; subst hans
    rw [fullOverlay_eq_circuitOverlay_of_frame base ω h0]
    unfold circuitOverlay
    rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
    rw [if_pos hcond.1]
  | none =>
    rw [h0] at hal
    cases h4 : wotsFrame q with
    | some p4 =>
      rcases p4 with ⟨w, c, lt, rt⟩
      rw [h4] at hal; dsimp only at hal
      split_ifs at hal with hcond
      injection hal with hans; subst hans
      rw [fullOverlay_of_wotsFrame base ω h4, dif_pos ⟨hcond.1, hcond.2.2⟩]
    | none =>
      rw [h4] at hal; cases hal

theorem allowedAns_congr {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {st1 st2 : DetState} (hsd : st1.sd = st2.sd) (hsw : st1.sw = st2.sw) (q : Query) :
    allowedAns ω st1 q = allowedAns ω st2 q := by
  cases st1; cases st2; dsimp only at hsd hsw; subst hsd hsw; rfl

private theorem undisclosedParentsMatch_of_canonical {v : CircuitVals} {sd : List HMsgOut}
    {sw : SignedWots} {s : Site} {xs : List Node}
    (hxs : xs = (parents s).map (labelNode v)) (hnot : ¬ ∀ u ∈ parents s, Disclosed sd sw u) :
    UndisclosedParentsMatch v sd sw s xs := by
  refine ⟨?_, fun i u hu _ => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hnot hcon
  · rw [hxs, List.getElem?_map, hu]; rfl

/-! ### 2. Invariants -/

structure DetInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hswRaw : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    firstSome (decodeHWots w.l.val) (htSearchCap M_WOTS w.l.val)
      (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) = some (ctr0, cw0)
  hsig : ∀ m r, st.sigPt m = some r →
    ∃ sig', st.log.Contains m sig' ∧ signFromSecrets base ω m = some sig' ∧
      ∃ j, (∀ k < j, trialFromSecrets base ω m k = none) ∧ (trialFromSecrets base ω m j).isSome = true ∧
        r = rAt (rOfAns (ω.prfMsg m)) j

def BadInv (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState) : Prop :=
  st.badNow = false → ∀ q ∈ st.seenCase2,
    fullOverlay base ω q = base q ∧
    (∀ s xs, frame q = some (s, xs) → ¬ matchesSite ω.v s (base q)) ∧
    (∀ r m, hMsgFrame q = some (r, m) → (r, m, base q) ∈ st.tag3) ∧
    (∀ w c lt rt, wotsFrame q = some (w, c, lt, rt) → (w, base q) ∈ st.tag4Ans)

theorem detInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : DetInv ω base initDetState :=
  ⟨signedConsistent_empty, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem badInv_init (ω : FullSecrets M_FTS M_WOTS) (base : Hash) : BadInv ω base initDetState :=
  fun _ _ h => (by cases h)

theorem detInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hdi : DetInv ω base st)
    (hsd : st'.sd = st.sd) (hsw : st'.sw = st.sw) (hsp : st'.sigPt = st.sigPt) (hlg : st'.log = st.log) :
    DetInv ω base st' :=
  ⟨hsd ▸ hsw ▸ hdi.hcons, hsw ▸ hdi.hswRaw, hsp ▸ hlg ▸ hdi.hsig⟩

theorem badInv_of_eq {ω : FullSecrets M_FTS M_WOTS} {base : Hash} {st st' : DetState} (hbi : BadInv ω base st)
    (hs : st'.seenCase2 = st.seenCase2) (h3 : st'.tag3 = st.tag3) (h4 : st'.tag4Ans = st.tag4Ans)
    (hb : st'.badNow = false → st.badNow = false) : BadInv ω base st' := by
  intro hnb q hq
  rw [hs] at hq
  obtain ⟨a, b, c, d⟩ := hbi (hb hnb) q hq
  exact ⟨a, b, fun r m hm => h3 ▸ c r m hm, fun w c' lt rt hw => h4 ▸ d w c' lt rt hw⟩

/-! ### 3. One Case-2 Query -/

theorem recordBadDet_step (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (st : DetState)
    (hbi : BadInv ω base st) (q : Query) (hnone : allowedAns ω st q = none) :
    let st' := recordBadDet ω st q (base q)
    (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
    BadInv ω base st' ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.sigPt = st.sigPt ∧ st'.log = st.log ∧
    st'.honestH = st.honestH := by
  classical
  dsimp only
  unfold recordBadDet
  by_cases hseen : q ∈ st.seenCase2
  · rw [if_pos hseen]
    exact ⟨fun hnb => ⟨hnb, (hbi hnb q hseen).1⟩, hbi, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hseen]; dsimp only
    have hcases : ∀ (bNew : Bool) (t3 : List (RVal × Message × BitVec 256)) (t4 : List (WotsLeaf × BitVec 256)),
        (∀ x ∈ st.tag3, x ∈ t3) → (∀ x ∈ st.tag4Ans, x ∈ t4) →
        ((st.badNow || bNew) = false →
          fullOverlay base ω q = base q ∧
          (∀ s xs, frame q = some (s, xs) → ¬ matchesSite ω.v s (base q)) ∧
          (∀ r m, hMsgFrame q = some (r, m) → (r, m, base q) ∈ t3) ∧
          (∀ w c lt rt, wotsFrame q = some (w, c, lt, rt) → (w, base q) ∈ t4)) →
        let st' : DetState :=
          { st with seenCase2 := q :: st.seenCase2, badNow := st.badNow || bNew, tag3 := t3, tag4Ans := t4 }
        (st'.badNow = false → st.badNow = false ∧ fullOverlay base ω q = base q) ∧
        BadInv ω base st' ∧
        st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.sigPt = st.sigPt ∧ st'.log = st.log ∧
        st'.honestH = st.honestH := by
      intro bNew t3 t4 ht3 ht4 hqProp
      refine ⟨fun hnb => ⟨(Bool.or_eq_false_iff.mp hnb).1, (hqProp hnb).1⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
      intro hnb q' hq'
      have hnb0 := (Bool.or_eq_false_iff.mp hnb).1
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact hqProp hnb
      · obtain ⟨h1, h2, h3, h4⟩ := hbi hnb0 q' hrest
        exact ⟨h1, h2, fun r m hm => ht3 _ (h3 r m hm), fun w c lt rt hw => ht4 _ (h4 w c lt rt hw)⟩
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩
      dsimp only
      rw [Bool.or_assoc]
      apply hcases _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
      intro hnb
      have hnb2 := (Bool.or_eq_false_iff.mp hnb).2
      have hparF := (Bool.or_eq_false_iff.mp hnb2).1
      have houtF := (Bool.or_eq_false_iff.mp hnb2).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fullOverlay_eq_circuitOverlay_of_frame base ω h0]
        unfold circuitOverlay
        rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
        by_cases hxs : xs = (parents s).map (labelNode ω.v)
        · exfalso
          have hnotAll : ¬ ∀ u ∈ parents s, Disclosed st.sd st.sw u := by
            intro hall
            unfold allowedAns at hnone
            rw [h0] at hnone; dsimp only at hnone
            rw [if_pos ⟨hxs, hall⟩] at hnone; cases hnone
          have hm := undisclosedParentsMatch_of_canonical (sd := st.sd) (sw := st.sw) hxs hnotAll
          simp [hm] at hparF
        · rw [if_neg hxs]
      · intro s' xs' h0'
        rw [h0] at h0'; injection h0' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simpa using houtF
      · intro r m hm
        exact absurd (frame_eq_none_of_hMsgFrame hm) (by rw [h0]; simp)
      · intro w c lt rt hw
        exact absurd (frame_eq_none_of_wotsFrame hw) (by rw [h0]; simp)
    | none =>
      by_cases htag1 : queryTag q = TAG_FTS_PRF ∨ queryTag q = TAG_WOTS_PRF
      · rw [if_pos htag1]
        apply hcases _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
        intro hnb
        have hskNe : extractSkSeed q ≠ skSeedOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
        have hhm : ∀ r m, hMsgFrame q ≠ some (r, m) := by
          intro r m hm; have ht := queryTag_of_hMsgFrame hm
          rcases htag1 with h1 | h1 <;> rw [ht] at h1 <;> simp [TAG_H_MSG, TAG_FTS_PRF, TAG_WOTS_PRF] at h1
        have hwf : ∀ w c lt rt, wotsFrame q ≠ some (w, c, lt, rt) := by
          intro w c lt rt hw; have ht := queryTag_of_wotsFrame hw
          rcases htag1 with h1 | h1 <;> rw [ht] at h1 <;> simp [TAG_H_WOTS, TAG_FTS_PRF, TAG_WOTS_PRF] at h1
        refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h), (fun r m hm => absurd hm (hhm r m)),
          (fun w c lt rt hw => absurd hw (hwf w c lt rt))⟩
        have h2 : prfMsgFrameSk (skPrf ω.sk) q = none := by
          cases hp : prfMsgFrameSk (skPrf ω.sk) q with
          | none => rfl
          | some m =>
            have ht := (queryTag_of_prfMsgFrameSk hp).1
            rcases htag1 with h1 | h1 <;> rw [ht] at h1 <;> simp [TAG_PRF_MSG, TAG_FTS_PRF, TAG_WOTS_PRF] at h1
        have h4 : wotsFrame q = none := by
          cases hw : wotsFrame q with
          | none => rfl
          | some p => exact absurd hw (hwf p.1 p.2.1 p.2.2.1 p.2.2.2)
        have h1 : prfFrameSk (skSeed ω.sk) q = none := by
          cases hp : prfFrameSk (skSeed ω.sk) q with
          | none => rfl
          | some p =>
            have hq := prfQuery_of_prfFrameSk hp
            have hex : extractSkSeed q = skSeed ω.sk := by rw [hq.1, extractSkSeed_prfQuery]
            exact absurd hex hskNe
        unfold fullOverlay; rw [h2, h4, circuitOverlay_eq_prfFrameSk, h1, h0]
      · rw [if_neg htag1]
        by_cases htag2 : queryTag q = TAG_PRF_MSG
        · rw [if_pos htag2]
          apply hcases _ st.tag3 st.tag4Ans (fun _ h => h) (fun _ h => h)
          intro hnb
          have hskNe : extractSkPrf q ≠ skPrfOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
          refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
            (fun r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this),
            (fun w c lt rt hw => by
              have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this)⟩
          have h2 : prfMsgFrameSk (skPrf ω.sk) q = none := by
            cases hp : prfMsgFrameSk (skPrf ω.sk) q with
            | none => rfl
            | some m => exact absurd (queryTag_of_prfMsgFrameSk hp).2.1 hskNe
          have h4 : wotsFrame q = none := by
            cases hw : wotsFrame q with
            | none => rfl
            | some r =>
              have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
          have h1 : prfFrame q = none := by
            cases hp : prfFrame q with
            | none => rfl
            | some r =>
              have ht := (queryTag_of_prfFrame hp).1
              rw [htag2] at ht; rcases ht with ht | ht <;> simp [TAG_PRF_MSG, TAG_FTS_PRF, TAG_WOTS_PRF] at ht
          unfold fullOverlay; rw [h2, h4]; unfold circuitOverlay; rw [h1, h0]
        · rw [if_neg htag2]
          cases h3 : hMsgFrame q with
          | some p3 =>
            rcases p3 with ⟨r, msg⟩
            dsimp only
            have hgoal := hcases false ((r, msg, base q) :: st.tag3) st.tag4Ans
              (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) (by
                intro _
                refine ⟨fullOverlay_of_hMsgFrame base ω h3, (fun s xs h => by rw [h0] at h; cases h),
                  (fun r' m' hm => by
                    rw [h3] at hm; injection hm with hp
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact List.mem_cons_self),
                  (fun w c' lt rt hw => absurd (wotsFrame_eq_none_of_hMsgFrame h3) (by rw [hw]; simp))⟩)
            simpa only [Bool.or_false] using hgoal
          | none =>
            cases h4 : wotsFrame q with
            | some p4 =>
              rcases p4 with ⟨w, c, lt, rt⟩
              dsimp only
              apply hcases _ st.tag3 ((w, base q) :: st.tag4Ans) (fun _ h => h)
                (fun _ h => List.mem_cons_of_mem _ h)
              intro hnb
              have hndNot : ¬ (wotsActive w ∧ st.sw w = none ∧ (lt, rt) = honestMsgChild ω.v w) := by
                simpa using (Bool.or_eq_false_iff.mp hnb).2
              refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
                (fun r' m' hm => by rw [h3] at hm; cases hm),
                (fun w' c' lt' rt' hw' => by
                  rw [h4] at hw'; injection hw' with hp; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self)⟩
              rw [fullOverlay_of_wotsFrame base ω h4]
              have hnot : ¬ (wotsActive w ∧ (lt, rt) = honestMsgChild ω.v w ∧ inSearchPrefix (decodeHWots w.l.val)
                  (htSearchCap M_WOTS w.l.val) (vecPrefix (htSearchCap M_WOTS w.l.val)
                    (htSearchCap_le M_WOTS w.l.val) (ω.wotsRaw w)) c) := by
                rintro ⟨ha, hpair, hpref⟩
                cases hsw : st.sw w with
                | none => exact hndNot ⟨ha, hsw, hpair⟩
                | some p =>
                  unfold allowedAns at hnone
                  rw [h0, h4] at hnone; dsimp only at hnone
                  rw [dif_pos ⟨ha, by rw [hsw]; rfl, hpair, hpref⟩] at hnone; cases hnone
              rw [dif_neg hnot]
            | none =>
              have h2 : prfMsgFrameSk (skPrf ω.sk) q = none := by
                cases hp : prfMsgFrameSk (skPrf ω.sk) q with
                | none => rfl
                | some m => exact absurd (queryTag_of_prfMsgFrameSk hp).1 htag2
              have h1 : prfFrame q = none := by
                cases hp : prfFrame q with
                | none => rfl
                | some r => exact absurd (queryTag_of_prfFrame hp).1 htag1
              have hfo : fullOverlay base ω q = base q := by
                unfold fullOverlay; rw [h2, h4]; unfold circuitOverlay; rw [h1, h0]
              dsimp only
              refine ⟨fun hnb => ⟨hnb, hfo⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
              intro hnb q' hq'
              rcases List.mem_cons.mp hq' with rfl | hrest
              · exact ⟨hfo, (fun s xs h => by rw [h0] at h; cases h),
                  (fun r m h => by rw [h3] at h; cases h),
                  (fun w c lt rt h => by rw [h4] at h; cases h)⟩
              · exact hbi hnb q' hrest

theorem recordBadDet_badNow_mono {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) (h : st.badNow = true) :
    (recordBadDet ω st q y).badNow = true := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · rw [if_pos hs]; exact h
  · rw [if_neg hs]; dsimp only
    cases frame q with
    | some p => simp [h]
    | none =>
      dsimp only
      by_cases h1 : queryTag q = TAG_FTS_PRF ∨ queryTag q = TAG_WOTS_PRF
      · rw [if_pos h1]; simp [h]
      · rw [if_neg h1]
        by_cases h2 : queryTag q = TAG_PRF_MSG
        · rw [if_pos h2]; simp [h]
        · rw [if_neg h2]
          cases hMsgFrame q with
          | some _ => exact h
          | none =>
            dsimp only
            cases wotsFrame q with
            | some p => simp [h]
            | none => exact h

theorem recordBadDet_badNow_false {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256)
    (h : (recordBadDet ω st q y).badNow = false) : st.badNow = false := by
  cases hb : st.badNow
  · rfl
  · rw [recordBadDet_badNow_mono ω st q y hb] at h; cases h

theorem recordBadDet_seen {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (st : DetState) (q : Query) (y : BitVec 256) :
    (∀ x ∈ st.seenCase2, x ∈ (recordBadDet ω st q y).seenCase2) ∧
    q ∈ (recordBadDet ω st q y).seenCase2 ∧
    (recordBadDet ω st q y).honestH = st.honestH := by
  classical
  unfold recordBadDet
  by_cases hs : q ∈ st.seenCase2
  · rw [if_pos hs]
    exact ⟨fun x hx => hx, hs, rfl⟩
  · rw [if_neg hs]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      split
      · exact List.mem_cons_of_mem _ hx
      · split_ifs
        · exact List.mem_cons_of_mem _ hx
        · exact List.mem_cons_of_mem _ hx
        · split
          · exact List.mem_cons_of_mem _ hx
          · split
            · exact List.mem_cons_of_mem _ hx
            · exact List.mem_cons_of_mem _ hx
    · split
      · exact List.mem_cons_self
      · split_ifs
        · exact List.mem_cons_self
        · exact List.mem_cons_self
        · split
          · exact List.mem_cons_self
          · split
            · exact List.mem_cons_self
            · exact List.mem_cons_self
    · split
      · rfl
      · split_ifs
        · rfl
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rfl

/-! ### 4. Signing Preserves `DetInv` & `BadInv` -/

theorem signFromFound_fields {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message)
    (found : Option (Nat × HMsgOut)) (out : Option (Bytes S_BYTES)) :
    let st' := (signFromFound ω st msg found out).2
    st'.seenCase2 = st.seenCase2 ∧ st'.tag3 = st.tag3 ∧ st'.tag4Ans = st.tag4Ans ∧ st'.honestH = st.honestH ∧
      (st'.badNow = false → st.badNow = false) := by
  classical
  dsimp only
  unfold signFromFound
  rcases out with _ | sig
  · exact ⟨rfl, rfl, rfl, rfl, id⟩
  · rcases found with _ | ⟨j, gd⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · dsimp only
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, id⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩

private theorem log_contains_mono {log : SigningLog cubicSizes} (x : SigningLog cubicSizes) {m : Message}
    {s' : Bytes S_BYTES} (h : log.Contains m s') : (log ++ x).Contains m s' := by
  rcases h with ⟨e, he, h1, h2⟩
  exact ⟨e, List.mem_append_left x he, h1, h2⟩

theorem signFromSecrets_of_out {sgn : SignProg} (hI : SignIface sgn) (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (msg : Message) {sig : Bytes S_BYTES}
    (hout : evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) = some sig) :
    signFromSecrets base ω msg = some sig := by
  have h1 := hI.val_sound (fullOverlay base ω) (ω.sk, msg) sig hout
  have h2 := eval_signIdealPlain_fullOverlay base ω msg
  change evalWithAnswerFn (fullOverlay base ω) (signIdealPlain (ω.sk, msg)) = some sig at h1
  rw [h2] at h1; exact h1

theorem detInv_signStepDetFixed {sgn : SignProg} (hI : SignIface sgn) (ω : FullSecrets M_FTS M_WOTS)
    (base : Hash) (st : DetState) (hdi : DetInv ω base st) (hbi : BadInv ω base st) (msg : Message) :
    DetInv ω base (signStepDetFixed sgn ω base st msg).2 ∧ BadInv ω base (signStepDetFixed sgn ω base st msg).2 := by
  classical
  set found := evalWithAnswerFn base (prSearch ω msg M_FTS 0) with hfound
  set out := evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) with hout
  set st0 : DetState := { st with honestH := queryTrace base (prSearch ω msg M_FTS 0) ++ st.honestH }
  have hdi0 : DetInv ω base st0 := ⟨hdi.hcons, hdi.hswRaw, hdi.hsig⟩
  have hbi0 : BadInv ω base st0 := hbi
  change DetInv ω base (signFromFound ω st0 msg found out).2 ∧ BadInv ω base (signFromFound ω st0 msg found out).2
  obtain ⟨hs1, ht31, ht41, _, hb1⟩ := signFromFound_fields ω st0 msg found out
  refine ⟨?_, badInv_of_eq hbi0 hs1 ht31 ht41 hb1⟩
  rcases hoEq : out with _ | sig
  · have hst : (signFromFound ω st0 msg found none).2 = { st0 with log := st0.log ++ [⟨msg, none⟩] } := rfl
    rw [hst]
    exact ⟨hdi0.hcons, hdi0.hswRaw, fun m r hm =>
      let ⟨s', hl, hs, hj⟩ := hdi0.hsig m r hm; ⟨s', log_contains_mono _ hl, hs, hj⟩⟩
  · have hsigS : signFromSecrets base ω msg = some sig := signFromSecrets_of_out hI ω base msg (hout ▸ hoEq)
    have hbind := signLoopFromSecrets_eq_prSearch base ω msg M_FTS 0
    change signFromSecrets base ω msg = _ at hbind
    rw [hsigS, ← hfound] at hbind
    rcases hfEq : found with _ | ⟨j, gd⟩
    · rw [hfEq] at hbind; cases hbind
    rw [hfEq] at hbind
    have hps : plantedSig ω msg j gd = some sig := hbind.symm
    obtain ⟨_, hjlt, hrej, hdj, hpj⟩ := prSearch_some base ω msg M_FTS 0 j gd (hfound ▸ hfEq)
    have hall : ∀ l : Fin D_LAYERS, (plantedWots ω l gd.pos).isSome := (plantedSig_isSome_iff ω msg j gd).mp hpj
    have htrialj : trialFromSecrets base ω msg j = some sig := by
      rw [trialFromSecrets_eq_plantedSig, hdj]; exact hps
    unfold signFromFound
    dsimp only
    rw [dif_pos hall]
    let ctrs : Fin D_LAYERS → Nat := fun l => ((plantedWots ω l gd.pos).get (hall l)).1
    let cws : (l : Fin D_LAYERS) → WotsDigits l.val := fun l => ((plantedWots ω l gd.pos).get (hall l)).2
    have hFirst4 : ∀ l : Fin D_LAYERS, plantedWots ω l gd.pos = some (ctrs l, cws l) :=
      fun l => (Option.some_get (hall l)).symm
    have hagree : ∀ l : Fin D_LAYERS, ∀ p, st0.sw (wotsLeafOfPos l gd.pos) = some p → p = (ctrs l, cws l) := by
      intro l p hp
      have h1 := hdi0.hswRaw _ p.1 p.2 hp
      have h2 := hFirst4 l
      unfold plantedWots at h2
      change firstSome (decodeHWots l.val) (htSearchCap M_WOTS l.val)
        (vecPrefix (htSearchCap M_WOTS l.val) (htSearchCap_le M_WOTS l.val) (ω.wotsRaw (wotsLeafOfPos l gd.pos))) =
          some (p.1, p.2) at h1
      rw [h2] at h1
      have h3 := Option.some.inj h1
      exact Prod.ext (Prod.mk.inj h3).1.symm (Prod.mk.inj h3).2.symm
    have hval : ∀ l : Fin D_LAYERS, ValidWots l.val (cws l) := by
      intro l
      have h2 := hFirst4 l
      unfold plantedWots at h2
      obtain ⟨_, hdec, _, _⟩ := firstSome_some_spec (decodeHWots l.val) (htSearchCap M_WOTS l.val) _ (ctrs l)
        (cws l) h2
      exact decodeHWots_valid hdec
    refine ⟨signedConsistent_updateSw4 hdi0.hcons gd ctrs cws hagree hval, ?_, ?_⟩
    · intro w ctr' cw' hw'
      change updateSw4 st0.sw gd.pos ctrs cws w = some (ctr', cw') at hw'
      by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l gd.pos
      · rcases hex with ⟨l, rfl⟩
        have hu := updateSw4_apply_layer st0.sw gd.pos ctrs cws l
        rw [hu] at hw'
        have hp := Option.some.inj hw'
        have h1 : ctrs l = ctr' := (Prod.mk.inj hp).1
        have h2 : cws l = cw' := (Prod.mk.inj hp).2
        rw [← h1, ← h2]
        have h3 := hFirst4 l
        unfold plantedWots at h3
        exact h3
      · push Not at hex
        rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw'
        exact hdi0.hswRaw w ctr' cw' hw'
    · intro m r hm
      have hm' : Function.update st0.sigPt msg (some (rAt (rOfAns (ω.prfMsg msg)) j)) m = some r := hm
      by_cases hmm : m = msg
      · subst hmm
        rw [Function.update_self] at hm'
        have hrEq := (Option.some.inj hm').symm
        refine ⟨sig, ⟨⟨m, some sig⟩, List.mem_append_right st0.log List.mem_cons_self, rfl, rfl⟩, hsigS, j,
          fun k hk => hrej k (Nat.zero_le k) hk, by rw [htrialj]; rfl, hrEq⟩
      · rw [Function.update_of_ne hmm] at hm'
        obtain ⟨s', hl, hs, hj⟩ := hdi0.hsig m r hm'
        exact ⟨s', log_contains_mono _ hl, hs, hj⟩

/-! ### 5. Deterministic Evaluation of Hash Runs -/

noncomputable def evalDetHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) :
    OracleComp HashSpec α → DetState → α × DetState :=
  OracleComp.construct
    (fun a st => (a, st))
    (fun q _ recur st =>
      match allowedAns ω st q with
      | some ans => recur ans st
      | none => recur (base q) (recordBadDet ω st q (base q)))

theorem simulateQ_fixed_detachedRunHash {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (p : OracleComp HashSpec α) (st : DetState) :
    simulateQ (fixed base) (detachedRunHash ω p st) = pure (evalDetHash ω base p st) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [detachedRunHash, evalDetHash]
  | query_bind q k ih =>
    change simulateQ (fixed base) (detachedQuery ω st q >>= fun r => detachedRunHash ω (k r.1) r.2) = _
    unfold detachedQuery
    cases hal : allowedAns ω st q with
    | some ans =>
      simp only [pure_bind, ih ans st]
      simp [evalDetHash, hal]
    | none =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, fixed]
      rw [ih (base q) (recordBadDet ω st q (base q))]
      simp [evalDetHash, hal]

theorem evalDetHash_query_bind {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (base : Hash) (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (st : DetState) :
    evalDetHash ω base ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      match allowedAns ω st q with
      | some ans => evalDetHash ω base (k ans) st
      | none => evalDetHash ω base (k (base q)) (recordBadDet ω st q (base q)) := by
  simp [evalDetHash]

theorem evalDetHash_mono {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, (∀ x ∈ st.seenCase2, x ∈ (evalDetHash ω base p st).2.seenCase2) ∧
      (evalDetHash ω base p st).2.honestH = st.honestH ∧
      ((evalDetHash ω base p st).2.badNow = false → st.badNow = false) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; exact ⟨fun x hx => hx, rfl, id⟩
  | query_bind q k ih =>
    intro st
    rw [evalDetHash_query_bind]
    cases allowedAns ω st q with
    | some a => exact ih a st
    | none =>
      obtain ⟨h1, h2, h3⟩ := ih (base q) (recordBadDet ω st q (base q))
      obtain ⟨hs1, _, hh1⟩ := recordBadDet_seen ω st q (base q)
      exact ⟨fun x hx => h1 x (hs1 x hx), h2.trans hh1,
        fun h => recordBadDet_badNow_false ω st q (base q) (h3 h)⟩

theorem evalDetHash_spec {α : Type} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (p : OracleComp HashSpec α) :
    ∀ st, DetInv ω base st → BadInv ω base st →
      let r := evalDetHash ω base p st
      DetInv ω base r.2 ∧ BadInv ω base r.2 ∧
      r.2.sd = st.sd ∧ r.2.sw = st.sw ∧ r.2.sigPt = st.sigPt ∧ r.2.log = st.log ∧
      r.2.honestH = st.honestH ∧
      (r.2.badNow = false →
        r.1 = evalWithAnswerFn (fullOverlay base ω) p ∧
        ∀ q ∈ queriedOn (fullOverlay base ω) p,
          allowedAns ω st q = some (fullOverlay base ω q) ∨ q ∈ r.2.seenCase2) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro st hdi hbi
    refine ⟨hdi, hbi, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun q hq => by simp [queriedOn] at hq⟩⟩
  | query_bind q k ih =>
    intro st hdi hbi
    dsimp only
    rw [evalDetHash_query_bind]
    cases hal : allowedAns ω st q with
    | some ans =>
      have hfo : fullOverlay base ω q = ans := allowedAns_eq_fullOverlay ω base st hal
      obtain ⟨hdi', hbi', hsd, hsw, hsp, hlg, hhh, hgood⟩ := ih ans st hdi hbi
      refine ⟨hdi', hbi', hsd, hsw, hsp, hlg, hhh, fun hnb => ?_⟩
      obtain ⟨hval, hqs⟩ := hgood hnb
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact Or.inl (by rw [hfo]; exact hal)
      · rw [hfo] at hrest; exact hqs q' hrest
    | none =>
      obtain ⟨hstep, hbi1, hsd1, hsw1, hsp1, hlg1, hhh1⟩ := recordBadDet_step ω base st hbi q hal
      set st1 := recordBadDet ω st q (base q)
      have hdi1 : DetInv ω base st1 := detInv_of_eq hdi hsd1 hsw1 hsp1 hlg1
      obtain ⟨hdi2, hbi2, hsd2, hsw2, hsp2, hlg2, hhh2, hgood2⟩ := ih (base q) st1 hdi1 hbi1
      obtain ⟨_, hqSeen1, _⟩ := recordBadDet_seen ω st q (base q)
      obtain ⟨hseenMono, _, hbadMono⟩ := evalDetHash_mono ω base (k (base q)) st1
      refine ⟨hdi2, hbi2, hsd2.trans hsd1, hsw2.trans hsw1, hsp2.trans hsp1, hlg2.trans hlg1,
        hhh2.trans hhh1, fun hnb2 => ?_⟩
      have hnb1 : st1.badNow = false := hbadMono hnb2
      have hfo : fullOverlay base ω q = base q := (hstep hnb1).2
      obtain ⟨hval, hqs⟩ := hgood2 hnb2
      refine ⟨by change _ = evalWithAnswerFn (fullOverlay base ω) (k (fullOverlay base ω q)); rw [hfo]; exact hval,
        fun q' hq' => ?_⟩
      change q' ∈ q :: queriedOn (fullOverlay base ω) (k (fullOverlay base ω q)) at hq'
      rcases List.mem_cons.mp hq' with hEq | hrest
      · rw [hEq]; exact Or.inr (hseenMono q hqSeen1)
      · rw [hfo] at hrest
        rcases hqs q' hrest with hal' | hs'
        · exact Or.inl ((allowedAns_congr ω hsd1 hsw1 q').symm.trans hal')
        · exact Or.inr hs'

end ShrincsGolfCandidate.Cubic3S.Security.Sim
