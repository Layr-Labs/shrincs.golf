import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthDetach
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
attribute [local instance 100000] Classical.propDecidable

theorem canonical_parent_hit (v : CircuitVals) (u : Label) :
    WidthPending.same (decide (WidthEdges.short u)) (labelNode (WidthAction.values v) u) (labelNode v u) = true := by
  cases u with
  | inl sd => simp [WidthPending.same,WidthEdges.short,labelNode,WidthAction.values]
  | inr s =>
    by_cases hn : WidthEdges.narrow s
    · simp [WidthPending.same,WidthEdges.short,hn,labelNode,WidthAction.values_nv]
    · simp [WidthPending.same,WidthEdges.short,hn,labelNode,WidthAction.values_nv,WidthAction.node_wide]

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

/-- Invariant on `DetState` independent of `base`. -/
structure DetInv {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hswRaw : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    firstSome (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) = some (ctr0, cw0)
  hmsgs : ∀ m ∈ st.signedMsgs, ∃ sig', st.log.Contains m sig' ∧ WidthFull.signPlanted ω m = some sig'

/-- Invariant holding on all logged Case-2 queries whenever `st.badNow = false`. -/
def BadInv {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState) : Prop :=
  st.badNow = false →
    ∀ q ∈ st.seenCase2,
      WidthFull.addressedTable base ω q = base q ∧
      (∀ s xs, frame q = some (s, xs) → WidthPending.outputHit s (ansNode (base q)) (ω.v.nv s) = false) ∧
      (∀ c r m, hMsgFrame q = some (c, r, m) → base q ∈ st.tag3Ans) ∧
      (∀ w c nd, wotsFrame q = some (w, c, nd) → (w, base q) ∈ st.tag4Ans)

theorem detInv_init {mFts mWots : Nat} (ω : FullSecrets mFts mWots) : DetInv ω initDetState :=
  ⟨signedConsistent_empty, fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem badInv_init {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) : BadInv ω base initDetState :=
  fun _ _ h => by cases h

theorem allowed_eq_addressed {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash)
    (st : DetState) {q : Query} {ans : BitVec 256} (hal : allowedAnsRaw ω st q = some ans) :
    WidthFull.addressedTable base ω q = ans := by
  classical
  unfold allowedAnsRaw at hal
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩
    rw [h0] at hal; dsimp only at hal
    split_ifs at hal with hcond
    injection hal with hans; subst hans
    have htag : queryTag q = TAG_CIRCUIT := queryTag_eq_zero_of_frame h0
    have hfo := WidthFull.addressedTable_of_queryTag_lt_two base ω (by rw [htag]; simp [TAG_CIRCUIT])
    rw [hfo]
    unfold WidthAction.overlay
    rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
    rw [if_pos hcond.1]
  | none =>
    rw [h0] at hal
    cases h3 : hMsgFrame q with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩
      rw [h3] at hal; dsimp only at hal
      split_ifs at hal with hcond
      injection hal with hans; subst hans
      rw [WidthFull.addressedTable_of_hMsgFrame base ω h3, dif_pos hcond.2]
    | none =>
      rw [h3] at hal
      cases h4 : wotsFrame q with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩
        rw [h4] at hal; dsimp only at hal
        split_ifs at hal with hcond
        injection hal with hans; subst hans
        rw [WidthFull.addressedTable_of_wotsFrame base ω h4, dif_pos hcond.2]
      | none =>
        rw [h4] at hal; cases hal

theorem recordBadDet_step {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (base : Hash) (st : DetState)
    (hbi : BadInv ω base st) (q : Query) (hnone : allowedAnsRaw ω st q = none) :
    let st' := recordBadDetRaw ω st q (base q)
    (st'.badNow = false → st.badNow = false ∧ WidthFull.addressedTable base ω q = base q) ∧
    BadInv ω base st' ∧
    st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.log = st.log := by
  classical
  dsimp only
  unfold recordBadDetRaw
  by_cases hseen : q ∈ st.seenCase2
  · rw [if_pos hseen]
    refine ⟨fun hnb => ⟨hnb, (hbi hnb q hseen).1⟩, hbi, rfl, rfl, rfl, rfl⟩
  · rw [if_neg hseen]; dsimp only
    have hcases : ∀ (bNew : Bool) (t3 : List (BitVec 256)) (t4 : List (WotsLeaf × BitVec 256)),
        (∀ x ∈ st.tag3Ans, x ∈ t3) → (∀ x ∈ st.tag4Ans, x ∈ t4) →
        ((st.badNow || bNew) = false →
          WidthFull.addressedTable base ω q = base q ∧
          (∀ s xs, frame q = some (s, xs) → WidthPending.outputHit s (ansNode (base q)) (ω.v.nv s) = false) ∧
          (∀ c r m, hMsgFrame q = some (c, r, m) → base q ∈ t3) ∧
          (∀ w c nd, wotsFrame q = some (w, c, nd) → (w, base q) ∈ t4)) →
        let st' : DetState := { st with seenCase2 := q :: st.seenCase2, badNow := st.badNow || bNew, tag3Ans := t3, tag4Ans := t4 }
        (st'.badNow = false → st.badNow = false ∧ WidthFull.addressedTable base ω q = base q) ∧
        BadInv ω base st' ∧
        st'.sd = st.sd ∧ st'.sw = st.sw ∧ st'.signedMsgs = st.signedMsgs ∧ st'.log = st.log := by
      intro bNew t3 t4 ht3 ht4 hqProp
      refine ⟨fun hnb => ⟨(Bool.or_eq_false_iff.mp hnb).1, (hqProp hnb).1⟩, ?_, rfl, rfl, rfl, rfl⟩
      intro hnb q' hq'
      rcases List.mem_cons.mp hq' with rfl | hrest
      · exact hqProp hnb
      · obtain ⟨h1, h2, h3, h4⟩ := hbi (Bool.or_eq_false_iff.mp hnb).1 q' hrest
        exact ⟨h1, h2, fun c r m hm => ht3 _ (h3 c r m hm), fun w c nd hw => ht4 _ (h4 w c nd hw)⟩
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s, xs⟩
      dsimp only
      rw [Bool.or_assoc]
      apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
      intro hnb
      have hnb2 := (Bool.or_eq_false_iff.mp hnb).2
      have hparF := (Bool.or_eq_false_iff.mp hnb2).1
      have houtF := (Bool.or_eq_false_iff.mp hnb2).2
      have htag : queryTag q = TAG_CIRCUIT := queryTag_eq_zero_of_frame h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [WidthFull.addressedTable_of_queryTag_lt_two base ω (by rw [htag]; simp [TAG_CIRCUIT])]
        unfold WidthAction.overlay
        rw [prfFrame_eq_none_of_frame h0, h0]; dsimp only
        by_cases hxs : xs = (parents s).map (labelNode (WidthAction.values ω.v))
        · exfalso
          have hnotAll : ¬ ∀ u ∈ parents s, Disclosed st.sd st.sw u := by
            intro hall
            unfold allowedAnsRaw at hnone
            rw [h0] at hnone; dsimp only at hnone
            rw [if_pos ⟨hxs, hall⟩] at hnone; cases hnone
          cases hfu : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
          | none => exact hnotAll ((firstUndisclosedIdx_eq_none_iff st.sd st.sw (parents s) 0).mp hfu)
          | some p =>
            rcases p with ⟨i, u⟩
            obtain ⟨_, hlt, hget, _, _⟩ := firstUndisclosedIdx_eq_some st.sd st.sw (parents s) 0 i u hfu
            simp only [Nat.sub_zero] at hlt hget
            have hxsGet : xs[i]? = some (labelNode (WidthAction.values ω.v) u) := by
              rw [hxs, List.getElem?_map, hget]; rfl
            rw [hfu] at hparF; simp [hxsGet, canonical_parent_hit] at hparF
        · rw [if_neg hxs]
      · intro s' xs' h0'
        rw [h0] at h0'; injection h0' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        simpa using houtF
      · intro c r m hm
        have := queryTag_of_hMsgFrame hm; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_MSG] at this
      · intro w c nd hw
        have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_CIRCUIT, TAG_H_WOTS] at this
    | none =>
      by_cases htag1 : queryTag q = TAG_PRF
      · rw [if_pos htag1]
        apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
        intro hnb
        have hskNe : extractSkSeed q ≠ skSeedOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
        refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
          (fun c r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag1] at this; simp [TAG_PRF, TAG_H_MSG] at this),
          (fun w c nd hw => by have := queryTag_of_wotsFrame hw; rw [htag1] at this; simp [TAG_PRF, TAG_H_WOTS] at this)⟩
        rw [WidthFull.addressedTable_of_queryTag_lt_two base ω (by rw [htag1]; simp [TAG_PRF])]
        unfold WidthAction.overlay
        have hprfNone : prfFrame (skSeedOf ω.sk) q = none := by
          cases hp : prfFrame (skSeedOf ω.sk) q with
          | none => rfl
          | some r => exact absurd (extractSkSeed_of_prfFrame hp).2 hskNe
        rw [hprfNone, h0]
      · rw [if_neg htag1]
        by_cases htag2 : queryTag q = TAG_PRF_MSG
        · rw [if_pos htag2]
          apply hcases _ st.tag3Ans st.tag4Ans (fun _ h => h) (fun _ h => h)
          intro hnb
          have hskNe : extractSkPrf q ≠ skPrfOf ω.sk := by simpa using (Bool.or_eq_false_iff.mp hnb).2
          refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
            (fun c r m hm => by have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this),
            (fun w c nd hw => by have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this)⟩
          have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
            cases hp : prfMsgFrame (skPrfOf ω.sk) q with
            | none => rfl
            | some m => exact absurd (queryTag_of_prfMsgFrame hp).2 hskNe
          have h3 : hMsgFrame q = none := by
            cases hm : hMsgFrame q with
            | none => rfl
            | some r => have := queryTag_of_hMsgFrame hm; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_MSG] at this
          have h4 : wotsFrame q = none := by
            cases hw : wotsFrame q with
            | none => rfl
            | some r => have := queryTag_of_wotsFrame hw; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_H_WOTS] at this
          have h1 : prfFrame (skSeedOf ω.sk) q = none := by
            cases hp : prfFrame (skSeedOf ω.sk) q with
            | none => rfl
            | some r => have := queryTag_eq_prf_of_prfFrame hp; rw [htag2] at this; simp [TAG_PRF_MSG, TAG_PRF] at this
          unfold WidthFull.addressedTable; rw [h2, h3, h4]; unfold WidthAction.overlay; rw [h1, h0]
        · rw [if_neg htag2]
          cases h3 : hMsgFrame q with
          | some p3 =>
            rcases p3 with ⟨c, r, msg⟩
            dsimp only
            apply hcases _ (base q :: st.tag3Ans) st.tag4Ans (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
            intro hnb
            have hrNot : ¬ (msg ∉ st.signedMsgs ∧ r = ω.rLo msg) := by
              simpa using (Bool.or_eq_false_iff.mp hnb).2
            have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame h3
            refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
              (fun _ _ _ _ => List.mem_cons_self),
              (fun w c' nd hw => by have := queryTag_of_wotsFrame hw; rw [htag] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this)⟩
            rw [WidthFull.addressedTable_of_hMsgFrame base ω h3]
            have hnot : ¬ (r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) := by
              rintro ⟨hrEq, hpref⟩
              by_cases hm : msg ∈ st.signedMsgs
              · unfold allowedAnsRaw at hnone
                rw [h0, h3] at hnone; dsimp only at hnone
                rw [dif_pos ⟨hm, hrEq, hpref⟩] at hnone; cases hnone
              · exact hrNot ⟨hm, hrEq⟩
            rw [dif_neg hnot]
          | none =>
            cases h4 : wotsFrame q with
            | some p4 =>
              rcases p4 with ⟨w, c, nd⟩
              dsimp only
              apply hcases _ st.tag3Ans ((w, base q) :: st.tag4Ans) (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
              intro hnb
              have hndNot : ¬ (st.sw w = none ∧ nd = ω.v.nv (honestMsgSite w)) := by
                simpa using (Bool.or_eq_false_iff.mp hnb).2
              refine ⟨?_, (fun s xs h => by rw [h0] at h; cases h),
                (fun c' r' m' hm => by rw [h3] at hm; cases hm),
                (fun w' c' nd' hw' => by
                  rw [h4] at hw'; injection hw' with hp; rw [(Prod.mk.inj hp).1]; exact List.mem_cons_self)⟩
              rw [WidthFull.addressedTable_of_wotsFrame base ω h4]
              have hnot : ¬ (nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) := by
                rintro ⟨hndEq, hpref⟩
                cases hsw : st.sw w with
                | none => exact hndNot ⟨hsw, hndEq⟩
                | some p =>
                  unfold allowedAnsRaw at hnone
                  rw [h0, h3, h4] at hnone; dsimp only at hnone
                  rw [dif_pos ⟨by rw [hsw]; rfl, hndEq, hpref⟩] at hnone; cases hnone
              rw [dif_neg hnot]
            | none =>
              have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
                cases hp : prfMsgFrame (skPrfOf ω.sk) q with
                | none => rfl
                | some m => exact absurd (queryTag_of_prfMsgFrame hp).1 htag2
              have h1 : prfFrame (skSeedOf ω.sk) q = none := by
                cases hp : prfFrame (skSeedOf ω.sk) q with
                | none => rfl
                | some r => exact absurd (queryTag_eq_prf_of_prfFrame hp) htag1
              dsimp only
              refine ⟨fun hnb => ⟨hnb, by unfold WidthFull.addressedTable; rw [h2, h3, h4]; unfold WidthAction.overlay; rw [h1, h0]⟩,
                ?_, rfl, rfl, rfl, rfl⟩
              intro hnb q' hq'
              rcases List.mem_cons.mp hq' with rfl | hrest
              · exact ⟨by unfold WidthFull.addressedTable; rw [h2, h3, h4]; unfold WidthAction.overlay; rw [h1, h0],
                  (fun s xs h => by rw [h0] at h; cases h),
                  (fun c r m h => by rw [h3] at h; cases h),
                  (fun w c nd h => by rw [h4] at h; cases h)⟩
              · exact hbi hnb q' hrest


end ShrincsGolfCandidate.Bgs4.WidthDetach
