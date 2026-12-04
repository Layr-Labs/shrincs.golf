import ShrincsGolfCandidate.Bgs4.WidthCoupleBase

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
theorem disclosed_empty_iff (u : Label) :
    Disclosed [] (fun _ => none) u ↔ u = .inr topRootSite := by
  cases u with
  | inl sd =>
    cases sd <;> simp [Disclosed]
  | inr s =>
    cases s <;> simp [Disclosed, topRootSite]

theorem blindInv_tapeRest {mFts mWots : Nat} {st : BlindState mFts mWots}
    (h : BlindInv st) (t : List GoodDigest) : BlindInv { st with tapeRest := t } :=
  ⟨h.hcons, h.hsv, h.hnv, h.hrLo, h.hftsSigned, h.hwotsSigned, h.hwotsRawPatch, h.hpending⟩

theorem detDom_tapeRest {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ω : FullSecrets mFts mWots}
    (h : DetDom st detSt ω) (t : List GoodDigest) : DetDom { st with tapeRest := t } detSt ω :=
  ⟨h.hsd, h.hsw, h.hsm, h.hlog, h.hseen, h.hbad, h.htag3, h.htag4⟩

theorem blindInv_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest) :
    BlindInv (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) := by
  refine ⟨signedConsistent_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sd; simp [initBlindState, disclosed_empty_iff]
  · intro s
    dsimp only [initBlindState]
    rw [disclosed_empty_iff]
    simp only [Sum.inr.injEq]
    by_cases h : s = topRootSite <;> simp [h]
  · intro m; simp [initBlindState]
  · intro m hm; cases hm
  · intro w ctr0 cw0 h; cases h
  · intro w raw h; cases h
  · intro g hg; cases hg

theorem detDom_init {mFts mWots : Nat} (topNd : Node) (tape : List GoodDigest)
    (ω : FullSecrets mFts mWots) :
    DetDom (initBlindState (mFts := mFts) (mWots := mWots) topNd tape) initDetState ω := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    change q ∈ ([] : List Query) ↔ ((∅ : QueryCache HashSpec) q).isSome = true
    have hnone : (∅ : QueryCache HashSpec) q = none := rfl
    simp [hnone]
  · intro h; cases h
  · intro y hy; cases hy
  · intro p hp; cases hp

theorem finalBad_le_blindBad {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ω : FullSecrets mFts mWots}
    (hi : BlindInv st) (hd : DetDom st detSt ω)
    (hfb : finalBadRaw detSt = true) : blindBad st ω = true := by
  unfold finalBadRaw at hfb
  unfold blindBad
  rcases Bool.or_eq_true_iff.mp hfb with h12 | h4
  · rcases Bool.or_eq_true_iff.mp h12 with hbad | h3
    · have hb := hd.hbad hbad
      rcases Bool.or_eq_true_iff.mp hb with hnt3 | hpend
      · simp [hnt3]
      · simp [hpend]
    · obtain ⟨y, hyMem, hyCov⟩ := List.any_eq_true.mp h3
      have hyMem' := hd.htag3 y hyMem
      rw [hd.hsd] at hyCov
      have hany : st.tag3Ans.any (fun y => decide (hMsgCovered st.sd y)) = true :=
        List.any_eq_true.mpr ⟨y, hyMem', hyCov⟩
      simp [hany]
  · obtain ⟨p, hpMem, hpHit⟩ := List.any_eq_true.mp h4
    cases hsw : detSt.sw p.1 with
    | none => rw [hsw] at hpHit; cases hpHit
    | some pair =>
      rcases pair with ⟨ctr0, cw0⟩
      rw [hsw] at hpHit
      have hdec : WidthBook.decode p.1.l.val p.2 = some cw0 := of_decide_eq_true hpHit
      rw [hd.hsw] at hsw
      obtain ⟨_, tgt0, _, htgt0, _, hcw0⟩ := hi.hwotsSigned p.1 ctr0 cw0 hsw
      rcases hd.htag4 p hpMem with hnt3 | ⟨tgt, htgt, hne⟩
      · simp [hnt3]
      · rw [htgt0] at htgt; injection htgt with htEq; subst htEq
        rw [hcw0] at hdec; exfalso; exact hne ((decodeWots_some_iff _ _ _).mpr ⟨((WidthBook.some_iff _ _ _).mp hdec).1,((WidthBook.some_iff _ _ _).mp hdec).2.1⟩)
theorem partialCircuitVals_eq_extend {mFts mWots : Nat} {st : BlindState mFts mWots}
    (hi : BlindInv st) (ωRest : FullSecrets mFts mWots) (u : Label)
    (hdis : Disclosed st.sd st.sw u) :
    labelNode (WidthAction.values (partialCircuitVals st)) u = labelNode (WidthAction.values (extend st ωRest).v) u := by
  cases u with
  | inl sd =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hi.hsv sd).mpr hdis)
    simp [labelNode, WidthAction.values, partialCircuitVals, extend, hx]
  | inr s =>
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp ((hi.hnv s).mpr hdis)
    simp [labelNode, WidthAction.values, partialCircuitVals, extend, hnd]

theorem disclosed_honestMsgSite_of_sw {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    {w : WotsLeaf} (hw : (sw w).isSome = true) :
    Disclosed sd sw (.inr (honestMsgSite w)) := by
  obtain ⟨gd, hmem, hwEq⟩ := hcons.toDigest w hw
  unfold honestMsgSite
  split_ifs with h0
  · simp only [forestRootSite, Disclosed]
    refine ⟨gd, hmem, ?_, Or.inl (Nat.div_eq_of_lt (by simp [BGS_U, BGS_O]))⟩
    have htr : w.tree.val = htTree 0 gd.pos.toNat := by
      have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hwEq
      dsimp only [wotsLeafOfPos] at h1
      exact h1.trans (congrArg (fun a => htTree a gd.pos.toNat) h0)
    have hlf : w.leaf.val = htLeaf 0 gd.pos.toNat := by
      have h1 := congrArg (fun x : WotsLeaf => x.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at h1
      exact h1.trans (congrArg (fun a => htLeaf a gd.pos.toNat) h0)
    have hdiv := htTree_zero_mul_add_leaf gd.pos.toNat
    rw [htr, hlf]; exact hdiv.symm
  · right
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    let lPrev : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; unfold D_LAYERS at *; omega⟩
    have hprevIs := hcons.ofDigest gd hmem lPrev
    have hltPrev : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val < 2 ^ htTreeBits lPrev.val := by
      have ht := w.tree.isLt; have hl := w.leaf.isLt
      have h1 : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val <
          2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := by nlinarith
      have h2 : htTreeBits lPrev.val = htTreeBits w.l.val + htHeight w.l.val := by
        rcases w with ⟨⟨lv, hlv⟩, _, _⟩; dsimp only at h0; unfold D_LAYERS at hlv
        interval_cases lv <;> simp [lPrev, htTreeBits, htHeight] at h0 ⊢
      rw [h2, pow_add]; exact h1
    have htrEq : (wotsLeafOfPos lPrev pos).tree =
        ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, hltPrev⟩ := by
      apply Fin.ext; dsimp only [wotsLeafOfPos, lPrev, pos]
      have hsucc := htTree_succ_mul_add_leaf (w.l.val - 1) (by have := w.l.isLt; unfold D_LAYERS at *; omega) gd.pos.toNat
      rw [show w.l.val - 1 + 1 = w.l.val by omega] at hsucc
      have htr := congrArg (fun x : WotsLeaf => x.tree.val) hwEq
      have hlf := congrArg (fun x : WotsLeaf => x.leaf.val) hwEq
      dsimp only [wotsLeafOfPos] at htr hlf
      rw [htr, hlf]; exact hsucc.symm
    refine ⟨(wotsLeafOfPos lPrev pos).leaf, ?_, Or.inl ?_⟩
    · have hwPrev : (⟨lPrev, ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, hltPrev⟩,
          (wotsLeafOfPos lPrev pos).leaf⟩ : WotsLeaf) = wotsLeafOfPos lPrev pos := by
        unfold wotsLeafOfPos at htrEq ⊢
        congr 1; exact htrEq.symm
      rw [hwPrev]; exact hprevIs
    · have hlfLt := (wotsLeafOfPos lPrev pos).leaf.isLt
      have hpos : htHeight lPrev.val - 1 + 1 = htHeight lPrev.val := by
        have := htHeight_pos lPrev.val; omega
      rw [hpos]
      exact Nat.div_eq_of_lt hlfLt

theorem bgsEdgeLabel_congr_st {pos layer owner depth nodeIdx}
    {st1 st2 : Nat} (h : st1 = st2) (h1 : st1 ≤ bgsCap depth.val) (h2 : st2 ≤ bgsCap depth.val) :
    bgsEdgeLabel pos layer owner depth nodeIdx st1 h1 =
    bgsEdgeLabel pos layer owner depth nodeIdx st2 h2 := by
  subst h; rfl

theorem bgsLeafLabel_congr_st {pos layer owner lf}
    {st1 st2 : Nat} (h : st1 = st2) (h1 : st1 ≤ bgsCap BGS_L) (h2 : st2 ≤ bgsCap BGS_L) :
    bgsLeafLabel pos layer owner lf st1 h1 =
    bgsLeafLabel pos layer owner lf st2 h2 := by
  subst h; rfl

theorem blindAllowed_none_iff {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ωRest : FullSecrets mFts mWots}
    (hi : BlindInv st) (hd : DetDom st detSt (extend st ωRest)) (q : Query) :
    blindAllowedRaw st q = none ↔ allowedAnsRaw (extend st ωRest) detSt q = none := by
  classical
  set ω := extend st ωRest
  unfold blindAllowedRaw allowedAnsRaw
  cases h0 : frame q with
  | some p0 =>
    rcases p0 with ⟨s, xs⟩; dsimp only
    rw [hd.hsd, hd.hsw]
    by_cases hall : ∀ u ∈ parents s, Disclosed st.sd st.sw u
    · have hmap : (parents s).map (labelNode (WidthAction.values (partialCircuitVals st))) = (parents s).map (labelNode (WidthAction.values ω.v)) := by
        apply List.map_congr_left; intro u hu
        exact partialCircuitVals_eq_extend hi ωRest u (hall u hu)
      rw [hmap]
      by_cases hxs : xs = (parents s).map (labelNode (WidthAction.values ω.v))
      · rw [if_pos ⟨hxs, hall⟩, if_pos ⟨hxs, hall⟩]; simp
      · rw [if_neg (fun h => hxs h.1), if_neg (fun h => hxs h.1)]
        simp
    · rw [if_neg (fun h => hall h.2), if_neg (fun h => hall h.2)]
      simp
  | none =>
    cases h3 : hMsgFrame q with
    | some p3 =>
      rcases p3 with ⟨c, r, msg⟩; dsimp only
      by_cases hm : msg ∈ st.signedMsgs
      · obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp (hi.hftsSigned msg hm)
        obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp ((hi.hrLo msg).mpr hm)
        rw [hraw]; dsimp only
        have hftsEq : ω.ftsRaw msg = raw := by simp [ω, extend, hraw]
        have hrEq : ω.rLo msg = r0 := by simp [ω, extend, hr0]
        by_cases hcond : r = r0 ∧ inSearchPrefix decodeHMsg mFts raw c
        · have h1 : msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧ inSearchPrefix decodeHMsg mFts raw c :=
            ⟨hm, hr0.trans (congrArg some hcond.1.symm), hcond.2⟩
          have h2 : msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c :=
            ⟨hd.hsm.symm ▸ hm, hrEq.symm ▸ hcond.1, hftsEq.symm ▸ hcond.2⟩
          rw [dif_pos h1, dif_pos h2]; simp
        · have h1 : ¬ (msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧ inSearchPrefix decodeHMsg mFts raw c) := by
            rintro ⟨_, heq, hp⟩; rw [hr0] at heq; exact hcond ⟨(Option.some.inj heq).symm, hp⟩
          have h2 : ¬ (msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) := by
            rintro ⟨_, heq, hp⟩; rw [hrEq] at heq; rw [hftsEq] at hp; exact hcond ⟨heq, hp⟩
          rw [dif_neg h1, dif_neg h2]
          simp
      · have h2 : ¬ (msg ∈ detSt.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c) :=
          fun h => hm (hd.hsm ▸ h.1)
        rw [dif_neg h2]
        cases hraw : st.ftsMap msg with
        | none => dsimp only; simp
        | some raw => dsimp only; rw [dif_neg (fun h => hm h.1)]; simp
    | none =>
      cases h4 : wotsFrame q with
      | some p4 =>
        rcases p4 with ⟨w, c, nd⟩; dsimp only
        by_cases hsw : (st.sw w).isSome = true
        · obtain ⟨⟨ctr0, cw0⟩, hswEq⟩ := Option.isSome_iff_exists.mp hsw
          obtain ⟨raw, _, hraw, _, _, _⟩ := hi.hwotsSigned w ctr0 cw0 hswEq
          have hdis := disclosed_honestMsgSite_of_sw hi.hcons hsw
          obtain ⟨nd0, hnd0⟩ := Option.isSome_iff_exists.mp ((hi.hnv (honestMsgSite w)).mpr hdis)
          rw [hraw]; dsimp only
          have hrawEq : ω.wotsRaw w = raw := by simp [ω, extend, hraw]
          have hndEq : ω.v.nv (honestMsgSite w) = nd0 := by simp [ω, extend, hnd0]
          by_cases hcond : nd = nd0 ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c
          · have h1 : (st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c :=
              ⟨hsw, hnd0.trans (congrArg some hcond.1.symm), hcond.2⟩
            have h2 : (detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c :=
              ⟨hd.hsw.symm ▸ hsw, hndEq.symm ▸ hcond.1, hrawEq.symm ▸ hcond.2⟩
            rw [dif_pos h1, dif_pos h2]; simp
          · have h1 : ¬ ((st.sw w).isSome = true ∧ st.nvMap (honestMsgSite w) = some nd ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c) := by
              rintro ⟨_, heq, hp⟩; rw [hnd0] at heq; exact hcond ⟨(Option.some.inj heq).symm, hp⟩
            have h2 : ¬ ((detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) := by
              rintro ⟨_, heq, hp⟩; rw [hndEq] at heq; rw [hrawEq] at hp; exact hcond ⟨heq, hp⟩
            rw [dif_neg h1, dif_neg h2]
            simp
        · have h2 : ¬ ((detSt.sw w).isSome = true ∧ nd = ω.v.nv (honestMsgSite w) ∧ inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c) :=
            fun h => hsw (hd.hsw ▸ h.1)
          rw [dif_neg h2]
          cases hraw : st.wotsRawMap w with
          | none => dsimp only; simp
          | some raw => dsimp only; rw [dif_neg (fun h => hsw h.1)]; simp
      | none => simp

end ShrincsGolfCandidate.Bgs4.WidthCouple
