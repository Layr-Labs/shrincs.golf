import ShrincsGolfCandidate.Bgs4.WidthPending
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
theorem updateSw4_apply_layer (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :
    updateSw4 sw pos ctrs cws (wotsLeafOfPos l pos) = some (ctrs l, cws l) := by
  unfold updateSw4
  have hl : (wotsLeafOfPos l pos).l = l := rfl
  simp [hl]

theorem updateSw4_apply_of_ne (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits) {w : WotsLeaf}
    (hne : ∀ l : Fin D_LAYERS, w ≠ wotsLeafOfPos l pos) :
    updateSw4 sw pos ctrs cws w = sw w := by
  unfold updateSw4
  rw [if_neg (hne w.l)]

theorem updateSw4_mono_some {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {pos : Fin (2 ^ H_TOTAL)} {ctrs : Fin D_LAYERS → Nat} {cws : Fin D_LAYERS → WotsDigits}
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l pos) = some p → p = (ctrs l, cws l))
    {w : WotsLeaf} {p : Nat × WotsDigits} (hw : sw w = some p) :
    updateSw4 sw pos ctrs cws w = some p := by
  by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
  · rcases hex with ⟨l, rfl⟩
    rw [updateSw4_apply_layer, hagree l p hw]
  · push Not at hex
    rw [updateSw4_apply_of_ne _ _ _ _ hex, hw]

theorem signedConsistent_empty : SignedConsistent [] (fun _ => none) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem signedConsistent_updateSw4 {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw)
    (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits)
    (hagree : ∀ l : Fin D_LAYERS, ∀ p, sw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some p → p = (ctrs l, cws l))
    (hval : ∀ l : Fin D_LAYERS, wotsValid l.val (cws l)) :
    SignedConsistent (gd :: sd) (updateSw4 sw ⟨gd.pos.toNat, gd.pos.isLt⟩ ctrs cws) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro gd' hmem l
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [updateSw4_apply_layer]; rfl
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcons.ofDigest gd' hrest l)
      rw [updateSw4_mono_some hagree hp]; rfl
  · intro w hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      exact ⟨gd, List.mem_cons_self, rfl⟩
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      obtain ⟨gd', hm', heq'⟩ := hcons.toDigest w hw
      exact ⟨gd', List.mem_cons_of_mem gd hm', heq'⟩
  · intro w ctr0 cw0 hw
    by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
    · rcases hex with ⟨l, rfl⟩
      have hu := updateSw4_apply_layer sw pos ctrs cws l
      rw [hu] at hw
      have hcw : cws l = cw0 := (Prod.mk.inj (Option.some.inj hw)).2
      rw [← hcw]; exact hval l
    · push Not at hex
      rw [updateSw4_apply_of_ne _ _ _ _ hex] at hw
      exact hcons.validWots w ctr0 cw0 hw

theorem disclosed_mono {sd1 sd2 : List GoodDigest}
    {sw1 sw2 : WotsLeaf → Option (Nat × WotsDigits)}
    (hsd : ∀ gd ∈ sd1, gd ∈ sd2)
    (hsw : ∀ w p, sw1 w = some p → sw2 w = some p)
    {u : Label} (hu : Disclosed sd1 sw1 u) : Disclosed sd2 sw2 u := by
  cases u with
  | inl sd =>
    cases sd with
    | bgs pos layer owner leaf =>
      rcases hu with ⟨gd, hm, h1, h2, h3, h4⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3, h4⟩
    | ht l tr lf ci =>
      rcases hu with ⟨ctr, cw, hw, h1⟩
      exact ⟨ctr, cw, hsw _ _ hw, h1⟩
  | inr s =>
    cases s with
    | bgsLeafChain pos layer owner leaf step =>
      rcases hu with ⟨gd, hm, h1, h2, h3, h4⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3, h4⟩
    | bgsLeaf pos layer owner leaf =>
      rcases hu with ⟨gd, hm, h1, h2, h3⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3⟩
    | bgsEdgeChain pos layer owner depth nodeIdx step =>
      rcases hu with ⟨gd, hm, h1, h2, h3⟩
      exact ⟨gd, hsd gd hm, h1, h2, h3⟩
    | bgsNode pos layer owner depth nodeIdx =>
      rcases hu with ⟨gd, hm, h1, h2⟩
      exact ⟨gd, hsd gd hm, h1, h2⟩
    | bgsMerkle pos h idx =>
      rcases hu with ⟨gd, hm, h1, h2⟩
      exact ⟨gd, hsd gd hm, h1, h2⟩
    | htF l tr lf ci st =>
      rcases hu with ⟨ctr, cw, hw, h1⟩
      exact ⟨ctr, cw, hsw _ _ hw, h1⟩
    | htLeaf l tr lf =>
      rcases hu with ⟨lf', h1, h2⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h1
      exact ⟨lf', by rw [hsw _ _ hp]; rfl, h2⟩
    | htH l tr h idx =>
      rcases hu with htop | ⟨lf', h1, h2⟩
      · exact Or.inl htop
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h1
        exact Or.inr ⟨lf', by rw [hsw _ _ hp]; rfl, h2⟩

theorem eval_searchLoop_eq_firstSome_zero {β : Type} (h : Hash) (inputs : Nat → Query)
    (dec : BitVec 256 → Option β) (M : Nat) (raw : Fin M → BitVec 256)
    (hag : ∀ (c : Fin M), inSearchPrefix dec M raw c.val → h (inputs c.val) = raw c) :
    evalWithAnswerFn h (searchLoop inputs dec M 0) = firstSome dec M raw := by
  rw [eval_searchLoop_eq_firstSome h inputs dec M 0 raw (fun c hc => by rw [Nat.zero_add]; exact hag c hc)]
  generalize firstSome dec M raw = o
  cases o with
  | none => rfl
  | some p => simp only [Option.map_eq_map, Option.map_some, Nat.zero_add]

theorem eval_searchLoop_fts_addressed {mFts mWots : Nat} (hmFts : mFts < 2 ^ 32)
    (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    evalWithAnswerFn (WidthFull.addressedTable base ω)
      (searchLoop (fun c => wireHMsg c (ω.rLo msg) msg) decodeHMsg mFts 0) =
    firstSome decodeHMsg mFts (ω.ftsRaw msg) :=
  eval_searchLoop_eq_firstSome_zero (WidthFull.addressedTable base ω) (fun c => wireHMsg c (ω.rLo msg) msg)
    decodeHMsg mFts (ω.ftsRaw msg) (fun c hc => WidthFull.addressedTable_wireHMsg hmFts base ω msg c hc)

theorem eval_searchLoop_wots_addressed {mFts mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (base : Hash) (ω : FullSecrets mFts mWots) (w : WotsLeaf) :
    evalWithAnswerFn (WidthFull.addressedTable base ω)
      (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
        (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val) 0) =
    firstSome (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) :=
  eval_searchLoop_eq_firstSome_zero (WidthFull.addressedTable base ω)
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (ω.v.nv (honestMsgSite w)))
    (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
    (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w))
    (fun c hc => WidthFull.addressedTable_wireHWots hmWots base ω w c hc)

theorem firstSome_eq_of_inSearchPrefix_some {β : Type} (dec : BitVec 256 → Option β)
    (M : Nat) (raw : Fin M → BitVec 256) (c : Nat) (b : β)
    (hpref : inSearchPrefix dec M raw c) (hdec : dec (raw ⟨c, hpref.1⟩) = some b) :
    firstSome dec M raw = some (c, b) := by
  cases hf : firstSome dec M raw with
  | none =>
    exfalso
    have hnone := (firstSome_none_spec dec M raw hf).1 c hpref.1
    rw [hdec] at hnone; cases hnone
  | some p =>
    rcases p with ⟨c0, b0⟩
    obtain ⟨hc0Lt, hdec0, hpre0, _⟩ := firstSome_some_spec dec M raw c0 b0 hf
    have hcEq : c = c0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnone := hpre0 c hlt
        rw [hdec] at hnone; cases hnone
      · have hnone := hpref.2 c0 hgt
        rw [hdec0] at hnone; cases hnone
    subst hcEq
    rw [hdec] at hdec0; injection hdec0 with hb; subst hb; rfl

/-- State carried by the detached game (Section 5b). -/
noncomputable def allowedAnsRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    Option (BitVec 256) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if xs = (parents s).map (labelNode (WidthAction.values ω.v)) ∧ ∀ u ∈ parents s, Disclosed st.sd st.sw u then
          some (combineSiteAns (ω.v.nv s) (ω.v.nh s))
        else none
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          if h : msg ∈ st.signedMsgs ∧ r = ω.rLo msg ∧ inSearchPrefix decodeHMsg mFts (ω.ftsRaw msg) c then
            some (ω.ftsRaw msg ⟨c, h.2.2.1⟩)
          else none
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            if h : (st.sw w).isSome ∧ nd = ω.v.nv (honestMsgSite w) ∧
                inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c then
              some (ω.wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩)
            else none
        | none => none

/-- Update `DetState` upon observing a Case-2 query `q` with answer `y`. Only fires on the FIRST
    occurrence of `q` (`q ∉ st.seenCase2`). -/
noncomputable def recordBadDetRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState)
    (q : Query) (y : BitVec 256) : DetState := by
  classical
  exact
    if q ∈ st.seenCase2 then st
    else
      let st0 := { st with seenCase2 := q :: st.seenCase2 }
      match frame q with
      | some (s, xs) =>
          let parentHit : Bool :=
            match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
            | none => false
            | some (i, u) => (xs[i]?).any (fun x => WidthPending.same (decide (WidthEdges.short u)) x (labelNode ω.v u))
          let outputHit : Bool := WidthPending.outputHit s (ansNode y) (ω.v.nv s)
          { st0 with badNow := st.badNow || parentHit || outputHit }
      | none =>
        if queryTag q = TAG_PRF then
          { st0 with badNow := st.badNow || decide (extractSkSeed q = skSeedOf ω.sk) }
        else if queryTag q = TAG_PRF_MSG then
          { st0 with badNow := st.badNow || decide (extractSkPrf q = skPrfOf ω.sk) }
        else
          match hMsgFrame q with
          | some (_, r, msg) =>
              let rHit : Bool := decide (msg ∉ st.signedMsgs ∧ r = ω.rLo msg)
              { st0 with badNow := st.badNow || rHit, tag3Ans := y :: st.tag3Ans }
          | none =>
            match wotsFrame q with
            | some (w, _, nd) =>
                let ndHit : Bool := decide (st.sw w = none ∧ nd = ω.v.nv (honestMsgSite w))
                { st0 with badNow := st.badNow || ndHit, tag4Ans := (w, y) :: st.tag4Ans }
            | none => st0

/-- Final bad predicate of the detached game, combining immediate hits with end-of-game
    BGS coverage (`tag3Ans`) and WOTS codeword collisions (`tag4Ans`). -/
def finalBadRaw (st : DetState) : Bool :=
  st.badNow ||
  st.tag3Ans.any (fun y => decide (hMsgCovered st.sd y)) ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (WidthBook.decode p.1.l.val p.2 = some cw0)
    | none => false)

/-- Pure detached signing step from `ω` updating `(sd, sw, signedMsgs, log)`. -/
noncomputable def signStepDetRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message) :
    Option (Bytes S_BYTES) × DetState :=
  match firstSome decodeHMsg mFts (ω.ftsRaw msg) with
  | none => (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (ctrFts, gd) =>
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let w0 := firstSome (WidthBook.decode 0) (htSearchCap mWots 0)
        (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) (ω.wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos)))
      let w1 := firstSome (WidthBook.decode 1) (htSearchCap mWots 1)
        (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) (ω.wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos)))
      let w2 := firstSome (WidthBook.decode 2) (htSearchCap mWots 2)
        (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) (ω.wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos)))
      let w3 := firstSome (WidthBook.decode 3) (htSearchCap mWots 3)
        (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) (ω.wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos)))
      match w0, w1, w2, w3 with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) =>
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          let sig := encodeSig {
            r := ω.rLo msg
            nodes := canonicalSigNodes (WidthAction.values ω.v) gd cws
            ctrFts := BitVec.ofNat 26 ctrFts
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
          }
          (some sig, { st with
            sd := gd :: st.sd
            sw := updateSw4 st.sw pos ctrs cws
            signedMsgs := msg :: st.signedMsgs
            log := st.log ++ [⟨msg, some sig⟩] })
      | _, _, _, _ => (none, { st with log := st.log ++ [⟨msg, none⟩] })

theorem signStepDet_fstRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (msg : Message) :
    (signStepDetRaw ω st msg).1 = WidthFull.signPlanted ω msg := by
  unfold signStepDetRaw WidthFull.signPlanted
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

/-- Single hash query step in `detachedGameRaw`. -/
noncomputable def detachedQueryRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (st : DetState) (q : Query) :
    OracleComp World (BitVec 256 × DetState) :=
  match allowedAnsRaw ω st q with
  | some ans => pure (ans, st)
  | none => do
      let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
      pure (y, recordBadDetRaw ω st q y)

/-- Run a `HashSpec` computation (such as cut verification) through `detachedQueryRaw`. -/
noncomputable def detachedRunHashRaw {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st =>
      detachedQueryRaw ω st q >>= fun p => recur p.1 p.2)

/-- Run `adv` in the detached game with budget `rem` and lifetime cap `srem`. -/
noncomputable def detachedInteractRaw {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQueryRaw ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDetRaw ω st msg
            recur p.1 (rem - 1) (srem - 1) p.2)

theorem detachedInteract_pureRaw {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (a : α) (rem srem : Nat) (st : DetState) :
    detachedInteractRaw ω (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [detachedInteractRaw]

theorem detachedInteract_queryRaw {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : DetState) :
    detachedInteractRaw ω ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteractRaw ω (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQueryRaw ω st hq >>= fun p => detachedInteractRaw ω (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDetRaw ω st msg
            detachedInteractRaw ω (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [detachedInteractRaw]
  | inr _ => simp [detachedInteractRaw]

/-- Full detached game returning `finalBadRaw stFinal : Bool`. -/
noncomputable def detachedGameRaw {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (Q : Nat) (adv : Adversary bgs4Sizes) :
    OracleComp World Bool := do
  let pk := nodeLo (ω.v.nv topRootSite)
  let (res, st1) ← detachedInteractRaw ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure (finalBadRaw st1)
      else
        let (_, st2) ← detachedRunHashRaw ω
          (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st1
        pure (finalBadRaw st2)
  | _ => pure (finalBadRaw st1)


end ShrincsGolfCandidate.Bgs4.WidthDetach
