import ShrincsGolfCandidate.M167_2832.SecProjO2Factor

/-!
# `M167_2832` Lazy-Secret Simulator & Exact Coupling (`SecProjO2Couple.lean`)

Zero dependency on `Bgs4.Scheme`. Defines `LazySt`, `reconstructDet`, `LazyInv`,
`lazyQuery`, `lazySignStep`, `lazyRunHash`, `lazyInteract`, `lazyFinal`, and proves:
- `finalBadOSafe_reconstructDet_imp`
- `lazyQuery_preserves_inv`, `lazySignStep_preserves_inv`
- `lazyQuery_couple`, `lazySignStep_couple`, `lazyRunHash_couple`, `lazyInteract_couple`, `lazyFinal_couple`.
-/

namespace ShrincsGolfCandidate.M167_2832.SecProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes tableDraw extend idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecHonest
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecExtract (queriedOn)
open ShrincsGolfCandidate.M167_2832.SecDetached
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] canonicalParsedSig encodeSig mkParsedSig fullOverlay
attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry

/-! ### 1. Lazy state, exact `DetState` reconstruction, and `LazyInv` -/

/-- One recorded first-time Case-2 non-`H_msg` query check: `(sd, sw, q, y)`. -/
abbrev Check : Type :=
  List GoodDigest × (WotsLeaf → Option (Nat × WotsDigits)) × Query × BitVec 256

/-- State of the lazy-secret / lazy-`baseO` simulator for fixed `(baseH, prfMsg, wotsRaw)`. -/
structure LazySt where
  sd : List GoodDigest
  sw : WotsLeaf → Option (Nat × WotsDigits)
  sigPt : Message → Option RVal
  log : SigningLog M167Sizes
  seenCase2 : List Query
  honestH : List Query
  tag3 : List (RVal × Message × Option GoodDigest)
  v : CircuitVals
  cache : QueryCache HashSpec
  checks : List Check

def initLazySt (v0 : CircuitVals) : LazySt :=
  { sd := [], sw := fun _ => none, sigPt := fun _ => none, log := [],
    seenCase2 := [], honestH := [], tag3 := [], v := v0, cache := ∅, checks := [] }

/-- `repFirst` entry of one check. -/
def repFirstStep (ch : Check) : Option (Site × BitVec 256) :=
  match frame ch.2.2.1 with
  | some (s, _) => if siteExtra s = 0 then none else some (s, ch.2.2.2)
  | none => none

/-- `repMid` entry of one check. -/
def repMidStep (ch : Check) : Option (Site × Nat × BitVec 256 × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none => (repFrame ch.2.2.1).map fun p => (p.1, p.2.1, p.2.2, ch.2.2.2)

/-- `DetState.repFirst` as a function of the checks (newest first). Independent of the secrets. -/
def repFirstOf (checks : List Check) : List (Site × BitVec 256) := checks.filterMap repFirstStep

/-- `DetState.repMid` as a function of the checks (newest first). Independent of the secrets. -/
def repMidOf (checks : List Check) : List (Site × Nat × BitVec 256 × BitVec 256) := checks.filterMap repMidStep

/-- Immediate `badNow` contribution of one non-`H_msg` check `ch` made after the checks `rest`. In the repeat
branch `¬ MidDisclosed` is free: a call on the honest `x` with all parents disclosed is Case 1. -/
noncomputable def badNowStep (ch : Check) (rest : List Check) (sk : SecretKey) (v : CircuitVals) : Bool := by
  classical
  exact
    match frame ch.2.2.1 with
    | some (s, xs) =>
        decide (UndisclosedParentsMatch v ch.1 ch.2.1 s xs) ||
          if siteExtra s = 0 then decide (matchesSite v s ch.2.2.2)
          else decide (RepWin v (repFirstOf (ch :: rest)) (repMidOf (ch :: rest)) s)
    | none =>
      match repFrame ch.2.2.1 with
      | some (s, i, x) =>
          decide (¬ MidDisclosed ch.1 ch.2.1 (s, i) ∧ x = callAns v s i) ||
            decide (RepWin v (repFirstOf (ch :: rest)) (repMidOf (ch :: rest)) s)
      | none =>
      if queryTag ch.2.2.1 = TAG_PRF then decide (extractSkSeed ch.2.2.1 = skSeedOf sk)
      else if queryTag ch.2.2.1 = TAG_PRF_MSG then decide (extractSkPrf ch.2.2.1 = skPrfOf sk)
      else
        match wotsFrame ch.2.2.1 with
        | some (w, _, lt, rt) => decide (ch.2.1 w = none ∧ (lt, rt) = honestMsgPair v w)
        | none => false

/-- Causal safe `badNowSafe` contribution of one non-`H_msg` check. -/
noncomputable def badNowSafeStep (ch : Check) (rest : List Check) (sk : SecretKey) (v : CircuitVals) : Bool := by
  classical
  exact !decide (BadHalfCasc ch.1) && badNowStep ch rest sk v

/-- `List.any` where the test of an entry also sees the older entries. -/
def anyRest (f : Check → List Check → Bool) : List Check → Bool
  | [] => false
  | ch :: rest => f ch rest || anyRest f rest

theorem exists_of_anyRest {f : Check → List Check → Bool} : ∀ {l : List Check}, anyRest f l = true →
    ∃ ch rest, (ch :: rest) <:+ l ∧ f ch rest = true
  | ch :: rest, h => by
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact ⟨ch, rest, List.suffix_rfl, h⟩
    · obtain ⟨c, r, hs, hf⟩ := exists_of_anyRest h
      exact ⟨c, r, hs.trans (List.suffix_cons _ _), hf⟩

/-- `tag4Ans` entry produced by one non-`H_msg` check, if any. -/
noncomputable def tag4Step (ch : Check) (v : CircuitVals) : Option (WotsLeaf × BitVec 256) :=
  match frame ch.2.2.1 with
  | some _ => none
  | none =>
    match repFrame ch.2.2.1 with
    | some _ => none
    | none =>
    if queryTag ch.2.2.1 = TAG_PRF ∨ queryTag ch.2.2.1 = TAG_PRF_MSG then none
    else
      match wotsFrame ch.2.2.1 with
      | some (w, _, _, _) => some (w, (carryShift w.l.val (auth0CarryOf v w)).symm ch.2.2.2)
      | none => none

/-- Exact `DetState` reconstructed from a `LazySt` and full secrets `(sk, v)`. -/
noncomputable def reconstructDet (ls : LazySt) (sk : SecretKey) (v : CircuitVals) : DetState :=
  { sd := ls.sd
    sw := ls.sw
    sigPt := ls.sigPt
    log := ls.log
    seenCase2 := ls.seenCase2
    honestH := ls.honestH
    badNow := anyRest (fun ch rest => badNowStep ch rest sk v) ls.checks
    badNowSafe := anyRest (fun ch rest => badNowSafeStep ch rest sk v) ls.checks
    tag3 := ls.tag3
    tag4Ans := ls.checks.filterMap (fun ch => tag4Step ch v)
    repFirst := repFirstOf ls.checks
    repMid := repMidOf ls.checks }

theorem reconstructDet_log (ls : LazySt) (sk : SecretKey) (v : CircuitVals) :
    (reconstructDet ls sk v).log = ls.log := rfl

/-- Count of first-time non-`H_msg` Case-2 queries (definitionally equal to `SecProjH.otherCount`). -/
def otherCountO (st : DetState) : Nat :=
  (st.seenCase2.filter fun q => (hMsgFrame q).isNone).length

/-- Every check is a recorded query, and no query is checked twice. -/
def ChecksOk (seen : List Query) (checks : List Check) : Prop :=
  (∀ ch ∈ checks, ch.2.2.1 ∈ seen) ∧ (checks.map fun ch => ch.2.2.1).Nodup

/-- Invariant maintained by the lazy simulator. -/
structure LazyInv (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) : Prop where
  hcons : SignedConsistent ls.sd ls.sw
  hsw : ∀ w p, ls.sw w = some p → wotsTarget wotsRaw w = some p
  hcache : ∀ q, (hMsgFrame q).isNone → (ls.cache q = none ↔ q ∉ ls.seenCase2)
  hcnt : ls.checks.length = (ls.seenCase2.filter (fun q => (hMsgFrame q).isNone)).length
  hchk : ChecksOk ls.seenCase2 ls.checks

theorem lazyInv_init (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (v0 : CircuitVals) :
    LazyInv wotsRaw (initLazySt v0) where
  hcons := signedConsistent_empty
  hsw _ _ h := by cases h
  hcache _ _ := by simp [initLazySt]
  hcnt := rfl
  hchk := ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem mem_repMidOf {checks : List Check} {s : Site} {i : Nat} {x y : BitVec 256}
    (h : (s, i, x, y) ∈ repMidOf checks) : ∃ ch ∈ checks, ch.2.2.1 = siteRepQuery s i x := by
  obtain ⟨ch, hmem, hst⟩ := List.mem_filterMap.mp h
  refine ⟨ch, hmem, ?_⟩
  unfold repMidStep at hst
  cases hfr : frame ch.2.2.1 with
  | some _ => rw [hfr] at hst; cases hst
  | none =>
    rw [hfr] at hst
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hst
    obtain ⟨rfl, rfl, rfl, rfl⟩ : p.1 = s ∧ p.2.1 = i ∧ p.2.2 = x ∧ ch.2.2.2 = y := by simpa using he
    exact (siteRepQuery_of_repFrame hp).1

theorem repLookup_repMidOf_eq_none {checks : List Check} {s : Site} {i : Nat} {x : BitVec 256}
    (h : ∀ ch ∈ checks, ch.2.2.1 ≠ siteRepQuery s i x) : repLookup (repMidOf checks) s i x = none := by
  unfold repLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  rintro ⟨s', i', x', y'⟩ he hd
  obtain ⟨rfl, rfl, rfl⟩ : s' = s ∧ i' = i ∧ x' = x := by simpa using hd
  obtain ⟨ch, hmem, hq⟩ := mem_repMidOf he
  exact h ch hmem hq

theorem repLookup_cons_self (s : Site) (i : Nat) (x y : BitVec 256)
    (rm : List (Site × Nat × BitVec 256 × BitVec 256)) (j : Nat) (z : BitVec 256) :
    repLookup ((s, i, x, y) :: rm) s j z = if i = j ∧ x = z then some y else repLookup rm s j z := by
  unfold repLookup
  by_cases h : i = j ∧ x = z
  · rw [if_pos h, List.find?_cons_of_pos (by simp [h])]; rfl
  · rw [if_neg h, List.find?_cons_of_neg (by simpa using h)]

theorem repLookup_suffix {seen : List Query} : ∀ {l l' : List Check}, ChecksOk seen l → l' <:+ l →
    ∀ {s : Site} {i : Nat} {x y : BitVec 256}, repLookup (repMidOf l') s i x = some y →
      repLookup (repMidOf l) s i x = some y
  | [], l', _, hsuf, _, _, _, _, h => by rw [List.suffix_nil.mp hsuf] at h; exact h
  | ch :: rest, l', hok, hsuf, s, i, x, y, h => by
    rcases List.suffix_cons_iff.mp hsuf with rfl | hsuf
    · exact h
    have hnd := List.nodup_cons.mp (show (ch.2.2.1 :: rest.map fun c => c.2.2.1).Nodup from hok.2)
    have hr := repLookup_suffix (seen := seen) ⟨fun c hc => hok.1 c (List.mem_cons_of_mem _ hc), hnd.2⟩ hsuf h
    cases hst : repMidStep ch with
    | none => rw [repMidOf, List.filterMap_cons_none hst]; exact hr
    | some e =>
      obtain ⟨t, j, z, w⟩ := e
      rw [repMidOf, List.filterMap_cons_some hst]
      by_cases hts : s = t
      · subst hts
        change repLookup ((s, j, z, w) :: repMidOf rest) s i x = some y
        rw [repLookup_cons_self, if_neg]
        · exact hr
        rintro ⟨rfl, rfl⟩
        obtain ⟨c, hc, hq⟩ := mem_repMidOf (checks := [ch]) (s := s) (i := j) (x := z) (y := w)
          (List.mem_filterMap.mpr ⟨ch, List.mem_singleton_self _, hst⟩)
        rw [List.mem_singleton] at hc; subst hc
        rw [repLookup_repMidOf_eq_none (checks := rest) fun c' hc' he =>
          hnd.1 (List.mem_map.mpr ⟨c', hc', he.trans hq.symm⟩)] at hr
        cases hr
      · exact (repLookup_cons_ne hts _ _ _ _ _ _).trans hr

theorem endOf_zero_mono {c c' : RepeatCore.Mid (BitVec 256)} (h : ∀ r x y, c r x = some y → c' r x = some y) :
    ∀ (n : Nat) (x z : BitVec 256), RepeatCore.endOf c n x = (0, z) → RepeatCore.endOf c' n x = (0, z)
  | 0, _, _, he => he
  | n + 1, x, z, he => by
    cases hc : c n x with
    | none => rw [RepeatCore.endOf_none hc] at he; cases he
    | some y =>
      rw [RepeatCore.endOf_some hc] at he
      rw [RepeatCore.endOf_some (h _ _ _ hc)]
      exact endOf_zero_mono h n y z he

/-- A win on an older check list is a win on the full one: `repMid` has one entry per query, so lookups are stable. -/
theorem repWin_suffix {seen : List Query} {l l' : List Check} (hok : ChecksOk seen l) (hsuf : l' <:+ l)
    {v : CircuitVals} {s : Site} (h : RepWin v (repFirstOf l') (repMidOf l') s) :
    RepWin v (repFirstOf l) (repMidOf l) s := by
  obtain ⟨y, hy, z, he, hz⟩ := h
  refine ⟨y, (hsuf.sublist.filterMap _).subset hy, z, endOf_zero_mono (fun r x w hm => ?_) _ _ _ he, hz⟩
  unfold midOf at hm ⊢
  split_ifs at hm ⊢
  · exact hm
  · exact repLookup_suffix hok hsuf hm

theorem finalBadOSafe_reconstructDet_imp {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (sk : SecretKey) (v : CircuitVals)
    (hbad : finalBadOSafe (reconstructDet ls sk v) = true) :
    (∃ ch ∈ ls.checks, queryBadOSafe wotsRaw ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 sk v) ∨
      ∃ s, RepWin v (repFirstOf ls.checks) (repMidOf ls.checks) s := by
  classical
  unfold finalBadOSafe reconstructDet at hbad
  simp only [Bool.or_eq_true, List.any_eq_true] at hbad
  rcases hbad with hbs | ⟨p, hp, hdec⟩
  · obtain ⟨ch, rest, hsuf, hbs⟩ := exists_of_anyRest hbs
    have hmem : ch ∈ ls.checks := hsuf.subset List.mem_cons_self
    unfold badNowSafeStep at hbs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbs
    rcases hbs with ⟨hnoHC, hb⟩
    unfold badNowStep at hb
    cases hfr : frame ch.2.2.1 with
    | some sxs =>
      rcases sxs with ⟨s, xs⟩
      rw [hfr] at hb
      by_cases h0 : siteExtra s = 0
      · refine Or.inl ⟨ch, hmem, ?_⟩
        unfold queryBadOSafe; rw [hfr]
        exact ⟨hnoHC, by simpa [Bool.or_eq_true, h0] using hb⟩
      · simp only [if_neg h0, Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | hb
        · refine Or.inl ⟨ch, hmem, ?_⟩
          unfold queryBadOSafe; rw [hfr]
          exact ⟨hnoHC, Or.inl hb⟩
        · exact Or.inr ⟨s, repWin_suffix hinv.hchk hsuf hb⟩
    | none =>
      rw [hfr] at hb
      dsimp only at hb
      cases hrf : repFrame ch.2.2.1 with
      | some sx =>
        rcases sx with ⟨s, i, x⟩
        rw [hrf] at hb
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | hb
        · refine Or.inl ⟨ch, hmem, ?_⟩
          unfold queryBadOSafe; rw [hfr]; dsimp only; rw [hrf]
          exact ⟨hnoHC, hb⟩
        · exact Or.inr ⟨s, repWin_suffix hinv.hchk hsuf hb⟩
      | none =>
      refine Or.inl ⟨ch, hmem, ?_⟩
      unfold queryBadOSafe; rw [hfr]; dsimp only; rw [hrf]
      rw [hrf] at hb
      dsimp only at hb ⊢
      split_ifs at hb ⊢ with h1 h2
      · exact ⟨hnoHC, of_decide_eq_true hb⟩
      · exact ⟨hnoHC, of_decide_eq_true hb⟩
      · cases hwf : wotsFrame ch.2.2.1 with
        | none => rw [hwf] at hb; cases hb
        | some wf =>
          rw [hwf] at hb
          rcases wf with ⟨w, c, lt, rt⟩
          exact Or.inl ⟨hnoHC, of_decide_eq_true hb⟩
  · rw [List.mem_filterMap] at hp
    rcases hp with ⟨ch, hmem, htag⟩
    refine Or.inl ⟨ch, hmem, ?_⟩
    unfold tag4Step at htag
    unfold queryBadOSafe
    cases hfr : frame ch.2.2.1 with
    | some _ => rw [hfr] at htag; cases htag
    | none =>
      rw [hfr] at htag
      dsimp only at htag ⊢
      cases hrf : repFrame ch.2.2.1 with
      | some _ => rw [hrf] at htag; cases htag
      | none =>
      rw [hrf] at htag
      dsimp only at htag ⊢
      by_cases h1 : queryTag ch.2.2.1 = TAG_PRF
      · rw [if_pos (Or.inl h1)] at htag; cases htag
      · by_cases h2 : queryTag ch.2.2.1 = TAG_PRF_MSG
        · rw [if_pos (Or.inr h2)] at htag; cases htag
        · rw [if_neg (by simp [h1, h2])] at htag
          rw [if_neg h1, if_neg h2]
          cases hwf : wotsFrame ch.2.2.1 with
          | none => rw [hwf] at htag; cases htag
          | some wf =>
            rcases wf with ⟨w, _, lt, rt⟩
            rw [hwf] at htag
            injection htag with hpEq; subst hpEq
            cases hsw : ls.sw w with
            | none => rw [hsw] at hdec; cases hdec
            | some ccw =>
              rcases ccw with ⟨ctr0, cw0⟩
              rw [hsw] at hdec
              have hwt := hinv.hsw w (ctr0, cw0) hsw
              dsimp only
              rw [hwt, decodeHWotsTarget_eq_V0_symm w.l.val (auth0CarryOf v w) (auth0CarryOf_lt v w)]
              exact Or.inr (decodeHWotsTarget0_of_decodeHWots0 (of_decide_eq_true hdec))

theorem otherCountO_reconstructDet {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt}
    (hinv : LazyInv wotsRaw ls) (sk : SecretKey) (v : CircuitVals) :
    otherCountO (reconstructDet ls sk v) = ls.checks.length :=
  hinv.hcnt.symm

/-! ### 2. Lazy simulator steps (`lazyQuery`, `lazySignStep`, `lazyRunHash`, `lazyInteract`, `lazyFinal`) -/

noncomputable def lazyAllowed (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (ls : LazySt) (q : Query) :
    Option (BitVec 256) :=
  allowedAns (⟨0, ls.v, fun _ => 0, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) (reconstructDet ls 0 ls.v) q

noncomputable def lazyQuery (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (q : Query) : ProbComp (BitVec 256 × LazySt) := by
  classical
  exact
    match lazyAllowed wotsRaw ls q with
    | some ans => pure (ans, ls)
    | none =>
      match hMsgFrame q with
      | some (r, m) =>
          if q ∈ ls.seenCase2 then pure (baseH q, ls)
          else pure (baseH q, { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, decodeHMsgTarget (l3CarryOf ls.v) (baseH q)) :: ls.tag3 })
      | none =>
          match ls.cache q with
          | some y => pure (y, ls)
          | none => do
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, { ls with
                seenCase2 := q :: ls.seenCase2
                cache := ls.cache.cacheQuery q y
                checks := (ls.sd, ls.sw, q, y) :: ls.checks })

noncomputable def lazySignStep (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (ls : LazySt) (msg : Message) : ProbComp (Option Sig × LazySt) :=
  let ω0 : FullSecrets M_FTS M_WOTS := ⟨0, ls.v, prfMsg, wotsRaw⟩
  let found := evalWithAnswerFn baseH (prSearch ω0 msg M_FTS 0)
  let htrace := queriedOn baseH (prSearch ω0 msg M_FTS 0)
  let lsH := { ls with honestH := htrace ++ ls.honestH }
  match found with
  | none => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })
  | some (j, gd) =>
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    match wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos),
          wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
    | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) => do
        let sd' := gd :: lsH.sd
        let sw' := updateSw4 lsH.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]
        let v1 ← revealStep D ls.sd ls.sw sd' sw' ls.v
        let sig := encodeSig (canonicalParsedSig v1 gd ![cw0, cw1, cw2, cw3]
          (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3])
        pure (some sig, { lsH with
          sd := sd'
          sw := sw'
          sigPt := Function.update lsH.sigPt msg (some (rAt (rOfAns (prfMsg msg)) j))
          log := lsH.log ++ [⟨msg, some sig⟩]
          v := v1 })
    | _, _, _, _ => pure (none, { lsH with log := lsH.log ++ [⟨msg, none⟩] })

noncomputable def lazyRunHash {α : Type} (baseH : Hash)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp HashSpec α → LazySt → ProbComp (α × LazySt) :=
  OracleComp.construct
    (fun a ls => pure (a, ls))
    (fun q _ recur ls => lazyQuery baseH wotsRaw ls q >>= fun p => recur p.1 p.2)

noncomputable def lazyInteract {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) :
    OracleComp (World + SigningSpec M167Sizes) α → Nat → Nat → LazySt →
    ProbComp (Option (α × Nat) × LazySt) :=
  OracleComp.construct
    (fun a rem _ ls => pure (some (a, rem), ls))
    (fun q _ recur rem srem ls =>
      match q with
      | .inl (.inl coin) =>
          (query (spec := unifSpec) coin : ProbComp _) >>= fun x => recur x rem srem ls
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, ls)
          else lazyQuery baseH wotsRaw ls hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, ls)
          else lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun p =>
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def lazyFinal (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) : ProbComp LazySt := do
  let pk := pkRootOf (v0.av topRootSite)
  let (res, ls1) ← lazyInteract D baseH prfMsg wotsRaw (adv pk) Q (min Q LIFETIME) (initLazySt v0)
  match res with
  | some (some forgery, remAfter) =>
      if ls1.log.Contains forgery.message forgery.signature then pure ls1
      else
        let (_, ls2) ← lazyRunHash baseH wotsRaw
          (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) ls1
        pure ls2
  | _ => pure ls1

/-! ### 3. Invariant preservation and exact `evalSPMF` coupling -/

theorem lazyQuery_preserves_inv {baseH : Hash} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (q : Query) {r : BitVec 256 × LazySt}
    (hr : r ∈ support (lazyQuery baseH wotsRaw ls q)) :
    LazyInv wotsRaw r.2 ∧ ls.checks.length ≤ r.2.checks.length := by
  classical
  unfold lazyQuery at hr
  cases ha : lazyAllowed wotsRaw ls q with
  | some ans =>
    rw [ha, support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨hinv, le_rfl⟩
  | none =>
    rw [ha] at hr
    cases hh : hMsgFrame q with
    | some rm =>
      rw [hh] at hr
      split_ifs at hr with hmem
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, le_rfl⟩
      · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨⟨hinv.hcons, hinv.hsw, ?_, ?_,
          ⟨fun c hc => List.mem_cons_of_mem _ (hinv.hchk.1 c hc), hinv.hchk.2⟩⟩, le_rfl⟩
        · intro q' hq'
          have hne : q' ≠ q := fun he => by subst he; simp [hh] at hq'
          simpa [hne] using hinv.hcache q' hq'
        · simp [hh, hinv.hcnt]
    | none =>
      rw [hh] at hr
      cases hc : ls.cache q with
      | some y =>
        rw [hc, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, le_rfl⟩
      | none =>
        rw [hc, mem_support_bind_iff] at hr
        rcases hr with ⟨y, _, hy⟩
        rw [support_pure, Set.mem_singleton_iff] at hy; subst hy
        refine ⟨⟨hinv.hcons, hinv.hsw, ?_, ?_, ⟨fun c hc => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hinv.hchk.2⟩⟩⟩,
          Nat.le_succ _⟩
        · intro q' hq'
          by_cases he : q' = q
          · subst he; simp [QueryCache.cacheQuery]
          · simp only [QueryCache.cacheQuery, Function.update_of_ne he, List.mem_cons, he, false_or]
            exact hinv.hcache q' hq'
        · simp [hh, hinv.hcnt]
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hinv.hchk.1 c hc)
        · obtain ⟨c, hc', he⟩ := List.mem_map.mp hm
          have he' : c.2.2.1 = q := he
          exact (hinv.hcache q (by simp [hh])).mp hc (he' ▸ hinv.hchk.1 c hc')

theorem lazySignStep_preserves_inv {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message)
    {r : Option Sig × LazySt}
    (hr : r ∈ support (lazySignStep D baseH prfMsg wotsRaw ls msg)) :
    LazyInv wotsRaw r.2 ∧ r.2.checks.length = ls.checks.length := by
  unfold lazySignStep at hr
  dsimp only at hr
  cases hf : evalWithAnswerFn baseH (prSearch ⟨0, ls.v, prfMsg, wotsRaw⟩ msg M_FTS 0) with
  | none =>
    rw [hf, support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
  | some jgd =>
    rcases jgd with ⟨j, gd⟩
    rw [hf] at hr; dsimp only at hr
    let pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => rw [h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => rw [h0, h1, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => rw [h0, h1, h2, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => rw [h0, h1, h2, h3, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨⟨hinv.hcons, hinv.hsw, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            rw [h0, h1, h2, h3] at hr; dsimp only at hr
            rw [mem_support_bind_iff] at hr
            rcases hr with ⟨v1, _, hv1⟩
            rw [support_pure, Set.mem_singleton_iff] at hv1; subst hv1
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l; exact h0; exact h1; exact h2; exact h3
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := fun l p hp =>
              Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hval : ∀ l : Fin D_LAYERS, wotsValidX l.val (![cw0, cw1, cw2, cw3] l) := by
              intro l
              exact wotsTarget_validX (hwt l)
            refine ⟨⟨signedConsistent_updateSw4 hinv.hcons gd _ _ hagree hval, ?_, hinv.hcache, hinv.hcnt, hinv.hchk⟩, rfl⟩
            intro w p hp
            dsimp only at hp
            by_cases hex : ∃ l : Fin D_LAYERS, w = wotsLeafOfPos l pos
            · rcases hex with ⟨l, rfl⟩
              have hl1 := updateSw4_apply_layer ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3] l
              have hpe := Option.some.inj (hp.symm.trans hl1)
              subst hpe; exact hwt l
            · push Not at hex
              exact hinv.hsw w p ((updateSw4_apply_of_ne ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3] hex).symm.trans hp)

theorem recordBadDet_reconstructDet_nonHMsg {ls : LazySt} {q : Query} {y : BitVec 256}
    (hnot : q ∉ ls.seenCase2) (hnone : hMsgFrame q = none)
    (ω : FullSecrets M_FTS M_WOTS) (hcase : allowedAns ω (reconstructDet ls ω.sk ω.v) q = none) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with
        seenCase2 := q :: ls.seenCase2
        cache := ls.cache.cacheQuery q y
        checks := (ls.sd, ls.sw, q, y) :: ls.checks } ω.sk ω.v := by
  classical
  unfold recordBadDet
  rw [if_neg (show q ∉ (reconstructDet ls ω.sk ω.v).seenCase2 from hnot)]
  unfold allowedAns at hcase
  simp only [reconstructDet, anyRest] at hcase ⊢
  generalize anyRest (fun ch rest => badNowStep ch rest ω.sk ω.v) ls.checks = B
  generalize anyRest (fun ch rest => badNowSafeStep ch rest ω.sk ω.v) ls.checks = B'
  cases hfr : frame q with
  | some sxs =>
    rcases sxs with ⟨s, xs⟩
    dsimp only
    by_cases h0 : siteExtra s = 0
    · simp only [if_pos h0, badNowSafeStep, badNowStep, repFirstOf, repMidOf,
        List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr]
      congr 1 <;> rw [Bool.or_comm] <;> congr!
    · simp only [if_neg h0, badNowSafeStep, badNowStep, repFirstOf, repMidOf,
        List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr]
      congr 1 <;> rw [Bool.or_comm] <;> congr!
  | none =>
    rw [hfr] at hcase
    dsimp only at hcase ⊢
    cases hrf : repFrame q with
    | some sx =>
      rcases sx with ⟨s, i, x⟩
      rw [hrf] at hcase
      dsimp only at hcase ⊢
      have hx : decide (x = callAns ω.v s i) =
          decide (¬ MidDisclosed ls.sd ls.sw (s, i) ∧ x = callAns ω.v s i) := by
        refine decide_eq_decide.mpr ⟨fun h => ⟨fun hm => ?_, h⟩, fun h => h.2⟩
        exact Option.some_ne_none _ (ite_eq_right_iff.mp hcase ⟨h, hm⟩)
      simp only [hx, badNowSafeStep, badNowStep, repFirstOf, repMidOf,
        List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr, hrf, Option.map_some]
      congr 1 <;> rw [Bool.or_comm] <;> congr!
    | none =>
    dsimp only
    by_cases h1 : queryTag q = TAG_PRF
    · simp only [eq_true h1, true_or, ↓reduceIte, badNowSafeStep, badNowStep, repFirstOf,
        repMidOf, List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr, hrf, Option.map_none]
      congr 1 <;> rw [Bool.or_comm] <;> congr!
    · by_cases h2 : queryTag q = TAG_PRF_MSG
      · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte, badNowSafeStep,
          badNowStep, repFirstOf, repMidOf, List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr, hrf,
          Option.map_none]
        congr 1 <;> rw [Bool.or_comm] <;> congr!
      · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, hnone]
        cases hwf : wotsFrame q with
        | none =>
          simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, badNowSafeStep,
            badNowStep, repFirstOf, repMidOf, List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr, hrf,
            hwf, Option.map_none, Bool.false_or, Bool.and_false]
        | some wf =>
          rcases wf with ⟨w, c, lt, rt⟩
          simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, badNowSafeStep,
            badNowStep, repFirstOf, repMidOf, List.filterMap_cons, tag4Step, repFirstStep, repMidStep, hfr, hrf,
            hwf, Option.map_none]
          congr 1 <;> rw [Bool.or_comm] <;> congr!

theorem recordBadDet_reconstructDet_hMsg {ls : LazySt} {q : Query} {r : RVal} {m : Message}
    {y : BitVec 256} (hnot : q ∉ ls.seenCase2) (hh : hMsgFrame q = some (r, m))
    (ω : FullSecrets M_FTS M_WOTS) (hc : l3CarryOf ω.v = l3CarryOf ls.v) :
    recordBadDet ω (reconstructDet ls ω.sk ω.v) q y =
      reconstructDet { ls with seenCase2 := q :: ls.seenCase2, tag3 := (r, m, decodeHMsgTarget (l3CarryOf ls.v) y) :: ls.tag3 } ω.sk ω.v := by
  classical
  have htag : queryTag q = TAG_H_MSG := queryTag_of_hMsgFrame hh
  have hfr : frame q = none := frame_eq_none_of_queryTag_ne (by rw [htag]; decide)
  have h1 : queryTag q ≠ TAG_PRF := by rw [htag]; decide
  have h2 : queryTag q ≠ TAG_PRF_MSG := by rw [htag]; decide
  unfold recordBadDet reconstructDet
  dsimp only
  rw [if_neg hnot, hfr, repFrame_none_of_hMsgFrame' hh]; dsimp only
  rw [if_neg h1, if_neg h2, hh, hc]

theorem allowedAns_reconstructDet_congr (ω : FullSecrets M_FTS M_WOTS) (ls : LazySt)
    (sk₁ : SecretKey) (v₁ : CircuitVals) (sk₂ : SecretKey) (v₂ : CircuitVals) (q : Query) :
    allowedAns ω (reconstructDet ls sk₁ v₁) q = allowedAns ω (reconstructDet ls sk₂ v₂) q := by
  unfold allowedAns reconstructDet; rfl

theorem lazyQuery_couple {D : Finset Query} {baseH : Hash} {prfMsg : Message → BitVec 256}
    {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256} {ls : LazySt} (hinv : LazyInv wotsRaw ls)
    (q : Query) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        (simulateQ shared (detachedQueryPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 p.2) q)).run ls.cache >>= fun res =>
          pure (res, p)] =
      𝒮[lazyQuery baseH wotsRaw ls q >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  classical
  have hall : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      allowedAns (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) (reconstructDet ls p.1 p.2) q =
        lazyAllowed wotsRaw ls q := fun p hp =>
    (allowedAns_congr_disclosed (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, fun _ => 0, wotsRaw⟩)
      (st := reconstructDet ls p.1 p.2) hinv.hcons rfl (vAgreeOn_of_mem_support_sampleRem hp) q).trans
      (allowedAns_reconstructDet_congr _ ls p.1 p.2 0 ls.v q)
  unfold lazyQuery
  cases hla : lazyAllowed wotsRaw ls q with
  | some ans =>
    simp only [pure_bind]
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedQueryPure
    rw [hall p hp, hla]
    simp [StateT.run_pure]
  | none =>
    cases hh : hMsgFrame q with
    | some rm =>
      rcases rm with ⟨r, m⟩
      dsimp only
      by_cases hmem : q ∈ ls.seenCase2
      · rw [if_pos hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        have : recordBadDet (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 p.2) q (baseH q) = reconstructDet ls p.1 p.2 := by
          unfold recordBadDet; exact if_pos hmem
        rw [this]
      · rw [if_neg hmem]; simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_pos (by simp [hh])]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        rw [recordBadDet_reconstructDet_hMsg hmem hh _ (l3CarryOf_congr_of_vAgreeOn (vAgreeOn_of_mem_support_sampleRem hp))]
    | none =>
      have hnotSome : ¬ (hMsgFrame q).isSome := by simp [hh]
      cases hc : ls.cache q with
      | some y =>
        have hmem : q ∈ ls.seenCase2 := by
          by_contra hnot
          have := (hinv.hcache q (by simp [hh])).mpr hnot
          rw [hc] at this; cases this
        simp only [pure_bind]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache = pure (y, ls.cache) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]; simp only [pure_bind]
        have : recordBadDet (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
            (reconstructDet ls p.1 p.2) q y = reconstructDet ls p.1 p.2 := by
          unfold recordBadDet; exact if_pos hmem
        rw [this]
      | none =>
        have hnot : q ∉ ls.seenCase2 := (hinv.hcache q (by simp [hh])).mp hc
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr_support; intro p hp
        unfold detachedQueryPure
        rw [hall p hp, hla, if_neg hnotSome]
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
        have hsh : (shared (.inr q)).run ls.cache =
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, ls.cache.cacheQuery q y) := by
          change (HashSpec.randomOracle q).run ls.cache = _
          rw [randomOracle.run_eq, hc]
        rw [hsh]; simp only [bind_assoc, pure_bind]
        apply evalSPMF_bind_congr' _; intro y
        rw [recordBadDet_reconstructDet_nonHMsg hnot hh ⟨p.1, p.2, prfMsg, wotsRaw⟩ ((hall p hp).trans hla)]

theorem lazySignStep_couple {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    {ls : LazySt} (hinv : LazyInv wotsRaw ls) (msg : Message) :
    𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
        pure ((signStepDetPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
          (reconstructDet ls p.1 p.2) msg, ls.cache), p)] =
      𝒮[lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun res =>
        sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
          pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  have hpr1 : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      evalWithAnswerFn baseH (prSearch (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p hp => (prSearch_congr (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl (l3CarryOf_congr_of_vAgreeOn (vAgreeOn_of_mem_support_sampleRem hp)) msg M_FTS 0).1
  have hpr2 : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      queriedOn baseH (prSearch (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) =
        queriedOn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) :=
    fun p hp => (prSearch_congr (ω₁ := ⟨p.1, p.2, prfMsg, wotsRaw⟩) (ω₂ := ⟨0, ls.v, prfMsg, wotsRaw⟩)
      (fun _ _ => rfl) rfl rfl (l3CarryOf_congr_of_vAgreeOn (vAgreeOn_of_mem_support_sampleRem hp)) msg M_FTS 0).2
  have hstep : ∀ p ∈ support (sampleRem D ls.sd ls.sw ls.v),
      signStepDetPure baseH (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) (reconstructDet ls p.1 p.2) msg =
        let found := evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0)
        let htrace := queriedOn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0)
        signFromFound (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)
          { reconstructDet ls p.1 p.2 with honestH := htrace ++ (reconstructDet ls p.1 p.2).honestH } msg found := by
    intro p hp; unfold signStepDetPure; simp only [hpr1 p hp, hpr2 p hp]
  refine (evalSPMF_bind_congr_support (sampleRem D ls.sd ls.sw ls.v) _ _ fun p hp => by
    rw [hstep p hp]).trans ?_
  unfold lazySignStep signFromFound
  simp only [plantedWots_eq_wotsTarget]
  cases hf : evalWithAnswerFn baseH (prSearch (⟨0, ls.v, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS) msg M_FTS 0) with
  | none =>
    simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
  | some jgd =>
    rcases jgd with ⟨j, gd⟩; dsimp only
    set pos : Fin (2 ^ H_TOTAL) := htPosToFin gd.htPos with hpos
    cases h0 : wotsTarget wotsRaw (wotsLeafOfPos ⟨0, by decide⟩ pos) with
    | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
    | some p0 =>
      cases h1 : wotsTarget wotsRaw (wotsLeafOfPos ⟨1, by decide⟩ pos) with
      | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
      | some p1 =>
        cases h2 : wotsTarget wotsRaw (wotsLeafOfPos ⟨2, by decide⟩ pos) with
        | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
        | some p2 =>
          cases h3 : wotsTarget wotsRaw (wotsLeafOfPos ⟨3, by decide⟩ pos) with
          | none => simp only [pure_bind]; apply evalSPMF_bind_congr' _; intro p; rfl
          | some p3 =>
            rcases p0 with ⟨c0, cw0⟩; rcases p1 with ⟨c1, cw1⟩; rcases p2 with ⟨c2, cw2⟩; rcases p3 with ⟨c3, cw3⟩
            dsimp only
            have hwt : ∀ l : Fin D_LAYERS, wotsTarget wotsRaw (wotsLeafOfPos l pos) =
                some ((![c0, c1, c2, c3] l), (![cw0, cw1, cw2, cw3] l)) := by
              intro l; fin_cases l; exact h0; exact h1; exact h2; exact h3
            have hagree : ∀ l : Fin D_LAYERS, ∀ p, ls.sw (wotsLeafOfPos l pos) = some p →
                p = (![c0, c1, c2, c3] l, ![cw0, cw1, cw2, cw3] l) := fun l p hp =>
              Option.some.inj ((hinv.hsw _ p hp).symm.trans (hwt l))
            have hmono : ∀ u, Disclosed ls.sd ls.sw u →
                Disclosed (gd :: ls.sd) (updateSw4 ls.sw pos ![c0, c1, c2, c3] ![cw0, cw1, cw2, cw3]) u :=
              disclosed_mono (fun _ h => List.mem_cons_of_mem gd h) (fun _ _ h => updateSw4_mono_some hagree h)
            rw [← evalSPMF_bind_left (reveal_sampleRem_law D hmono ls.v)]
            simp only [bind_assoc, pure_bind]
            apply evalSPMF_bind_congr' _; intro v1
            apply evalSPMF_bind_congr_support; intro p hp
            have hv := vAgreeOn_of_mem_support_sampleRem hp
            have hsig : canonicalParsedSig p.2 gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] =
              canonicalParsedSig v1 gd ![cw0, cw1, cw2, cw3]
                (rAt (rOfAns (prfMsg msg)) j) ![c0, c1, c2, c3] :=
              canonicalParsedSig_congr_disclosed gd _ _ _ List.mem_cons_self
                (fun l => updateSw4_apply_layer ls.sw pos _ _ l) hv
            rw [hsig]; rfl

theorem detachedRunHashPure_query_bind {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (st : DetState) :
    detachedRunHashPure baseH ω ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) st =
      detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2 := rfl

theorem lazyRunHash_query_bind {α : Type} (baseH : Hash) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) (k : HashSpec.Range q → OracleComp HashSpec α) (ls : LazySt) :
    lazyRunHash baseH wotsRaw ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) ls =
      lazyQuery baseH wotsRaw ls q >>= fun p => lazyRunHash baseH wotsRaw (k p.1) p.2 := rfl

theorem detachedInteractPure_hq {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (hq : Query) (k : (World + SigningSpec M167Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inr hq)))) >>= k) rem srem st =
      if rem = 0 then pure (none, st)
      else detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure baseH ω (k p.1) (rem - 1) srem p.2 :=
  rfl

theorem lazyInteract_hq {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (hq : Query) (k : (World + SigningSpec M167Sizes).Range (.inl (.inr hq)) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inl (.inr hq)))) >>= k) rem srem ls =
      if rem = 0 then pure (none, ls)
      else lazyQuery baseH wotsRaw ls hq >>= fun p => lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) srem p.2 :=
  rfl

theorem detachedInteractPure_msg {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (msg : Message) (k : (World + SigningSpec M167Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (st : DetState) :
    detachedInteractPure baseH ω
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inr msg))) >>= k) rem srem st =
      if rem = 0 ∨ srem = 0 then pure (none, st)
      else detachedInteractPure baseH ω (k (signStepDetPure baseH ω st msg).1) (rem - 1) (srem - 1)
        (signStepDetPure baseH ω st msg).2 :=
  rfl

theorem lazyInteract_msg {α : Type} (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (msg : Message) (k : (World + SigningSpec M167Sizes).Range (.inr msg) →
      OracleComp (World + SigningSpec M167Sizes) α) (rem srem : Nat) (ls : LazySt) :
    lazyInteract D baseH prfMsg wotsRaw
      ((liftM (OracleSpec.query (spec := World + SigningSpec M167Sizes) (.inr msg))) >>= k) rem srem ls =
      if rem = 0 ∨ srem = 0 then pure (none, ls)
      else lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun p =>
        lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) (srem - 1) p.2 :=
  rfl

theorem lazyRunHash_couple {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp HashSpec α) :
    ∀ ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedRunHashPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ prog
            (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyRunHash baseH wotsRaw prog ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro ls _; simp [detachedRunHashPure, lazyRunHash, StateT.run_pure]
  | query_bind q k ih =>
    intro ls hinv
    simp only [detachedRunHashPure_query_bind, lazyRunHash_query_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
    have hq := evalSPMF_bind_left (lazyQuery_couple (D := D) (baseH := baseH) (prfMsg := prfMsg) hinv q)
      (fun x => (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
        (k x.1.1.1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
    simp only [bind_assoc, pure_bind] at hq
    rw [hq]
    apply evalSPMF_bind_congr_support; intro u hu
    exact ih u.1 u.2 (lazyQuery_preserves_inv hinv q hu).1

theorem lazyInteract_couple {α : Type} {D : Finset Query} {baseH : Hash}
    {prfMsg : Message → BitVec 256} {wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256}
    (prog : OracleComp (World + SigningSpec M167Sizes) α) :
    ∀ rem srem ls, LazyInv wotsRaw ls →
      𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          (simulateQ shared (detachedInteractPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ prog rem srem
            (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
      𝒮[lazyInteract D baseH prfMsg wotsRaw prog rem srem ls >>= fun res =>
          sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
            pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)] := by
  induction prog using OracleComp.inductionOn with
  | pure a =>
    intro rem srem ls _; simp [detachedInteractPure, lazyInteract, StateT.run_pure]
  | query_bind q k ih =>
    intro rem srem ls hinv
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change 𝒮[sampleRem D ls.sd ls.sw ls.v >>= fun p =>
            (query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            (simulateQ shared (detachedInteractPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ (k x) rem srem
              (reconstructDet ls p.1 p.2))).run ls.cache >>= fun res => pure (res, p)] =
          𝒮[(query (spec := unifSpec) coin : ProbComp _) >>= fun x =>
            lazyInteract D baseH prfMsg wotsRaw (k x) rem srem ls >>= fun res =>
            sampleRem D res.2.sd res.2.sw res.2.v >>= fun p =>
              pure (((res.1, reconstructDet res.2 p.1 p.2), res.2.cache), p)]
        rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro x
        exact ih x rem srem ls hinv
      | inr hq =>
        by_cases h0 : rem = 0
        · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
        · simp only [detachedInteractPure_hq, lazyInteract_hq, if_neg h0, simulateQ_bind, StateT.run_bind, bind_assoc]
          have hqc := evalSPMF_bind_left (lazyQuery_couple (D := D) (baseH := baseH) (prfMsg := prfMsg) hinv hq)
            (fun x => (simulateQ shared (detachedInteractPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
              (k x.1.1.1) (rem - 1) srem x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
          simp only [bind_assoc, pure_bind] at hqc
          rw [hqc]
          apply evalSPMF_bind_congr_support; intro u hu
          exact ih u.1 (rem - 1) srem u.2 (lazyQuery_preserves_inv hinv hq hu).1
    | inr msg =>
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp [detachedInteractPure, lazyInteract, h0, StateT.run_pure]
      · simp only [detachedInteractPure_msg, lazyInteract_msg, if_neg h0, bind_assoc]
        have hsc := evalSPMF_bind_left (lazySignStep_couple (D := D) (baseH := baseH) (prfMsg := prfMsg) hinv msg)
          (fun x => (simulateQ shared (detachedInteractPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
            (k x.1.1.1) (rem - 1) (srem - 1) x.1.1.2)).run x.1.2 >>= fun res => pure (res, x.2))
        simp only [bind_assoc, pure_bind] at hsc
        rw [hsc]
        apply evalSPMF_bind_congr_support; intro u hu
        exact ih u.1 (rem - 1) (srem - 1) u.2 (lazySignStep_preserves_inv hinv msg hu).1

theorem lazyFinal_couple (D : Finset Query) (baseH : Hash)
    (prfMsg : Message → BitVec 256) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (Q : Nat) (adv : Adversary M167Sizes) (v0 : CircuitVals) :
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
      𝒮[lazyFinal D baseH prfMsg wotsRaw Q adv v0 >>= fun ls =>
        sampleRem D ls.sd ls.sw ls.v >>= fun p =>
          pure (reconstructDet ls p.1 p.2)] := by
  have hpk : ∀ p ∈ support (sampleRem D [] (fun _ => none) v0),
      p.2.av topRootSite = v0.av topRootSite := fun p hp =>
    (vAgreeOn_of_mem_support_sampleRem hp).2.1 topRootSite (disclosed_topRootSite [] (fun _ => none))
  have h1 : 𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
    𝒮[sampleRem D [] (fun _ => none) v0 >>= fun p =>
      let pk := pkRootOf (v0.av topRootSite)
      (simulateQ shared (detachedInteractPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩ (adv pk) Q (min Q LIFETIME)
        (reconstructDet (initLazySt v0) p.1 p.2))).run ∅ >>= fun u =>
        match u.1.1 with
        | some (some forgery, remAfter) =>
            if u.1.2.log.Contains forgery.message forgery.signature then pure u.1.2
            else
              (simulateQ shared (detachedRunHashPure baseH ⟨p.1, p.2, prfMsg, wotsRaw⟩
                (cut (fun _ => 1) (idealProgram .verify (forgery.message, pk, forgery.signature)) remAfter) u.1.2)).run u.2 >>=
              fun u2 => pure u2.1.2
        | _ => pure u.1.2] := by
    apply evalSPMF_bind_congr_support; intro p hp
    unfold detachedFinalPure
    rw [hpk p hp, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
    apply evalSPMF_bind_congr' _; intro u
    rcases u with ⟨⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩, c1⟩
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs
      · simp [StateT.run_pure]
      · rw [simulateQ_bind, StateT.run_bind, map_bind]
        apply evalSPMF_bind_congr' _; intro u2
        simp [StateT.run_pure]
  rw [h1]
  have hint := evalSPMF_bind_left (lazyInteract_couple (D := D) (baseH := baseH)
    (prfMsg := prfMsg) (adv (pkRootOf (v0.av topRootSite))) Q (min Q LIFETIME) (initLazySt v0) (lazyInv_init wotsRaw v0))
    (fun x => match x.1.1.1 with
      | some (some forgery, remAfter) =>
          if x.1.1.2.log.Contains forgery.message forgery.signature then pure x.1.1.2
          else
            (simulateQ shared (detachedRunHashPure baseH ⟨x.2.1, x.2.2, prfMsg, wotsRaw⟩
              (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
              x.1.1.2)).run x.1.2 >>= fun u2 => pure u2.1.2
      | _ => pure x.1.1.2)
  simp only [bind_assoc, pure_bind, initLazySt] at hint
  simp only [initLazySt] at hint ⊢
  rw [hint]
  unfold lazyFinal
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr_support; intro u hu
  have hinv1 : LazyInv wotsRaw u.2 := by
    have hpres : ∀ {α : Type} (prog : OracleComp (World + SigningSpec M167Sizes) α) rem srem ls,
        LazyInv wotsRaw ls → ∀ r ∈ support (lazyInteract D baseH prfMsg wotsRaw prog rem srem ls),
        LazyInv wotsRaw r.2 := by
      intro α prog
      induction prog using OracleComp.inductionOn with
      | pure a => intro _ _ ls hi r hr; simp only [lazyInteract, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
      | query_bind q k ih =>
        intro rem srem ls hi r hr
        cases q with
        | inl qW =>
          cases qW with
          | inl coin =>
            change r ∈ support ((query (spec := unifSpec) coin : ProbComp _) >>= fun x => lazyInteract D baseH prfMsg wotsRaw (k x) rem srem ls) at hr
            rcases (mem_support_bind_iff _ _ _).mp hr with ⟨x, _, hx⟩
            exact ih x rem srem ls hi r hx
          | inr hq =>
            change r ∈ support (if rem = 0 then pure (none, ls) else lazyQuery baseH wotsRaw ls hq >>= fun p => lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) srem p.2) at hr
            split_ifs at hr
            · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
            · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨p, hp, hkp⟩
              exact ih p.1 (rem - 1) srem p.2 (lazyQuery_preserves_inv hi hq hp).1 r hkp
        | inr msg =>
          change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, ls) else lazySignStep D baseH prfMsg wotsRaw ls msg >>= fun p => lazyInteract D baseH prfMsg wotsRaw (k p.1) (rem - 1) (srem - 1) p.2) at hr
          split_ifs at hr
          · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
          · rcases (mem_support_bind_iff _ _ _).mp hr with ⟨p, hp, hkp⟩
            exact ih p.1 (rem - 1) (srem - 1) p.2 (lazySignStep_preserves_inv hi msg hp).1 r hkp
    exact hpres _ _ _ _ (lazyInv_init wotsRaw v0) u hu
  rcases u with ⟨_ | ⟨_ | forgery, remAfter⟩, ls1⟩
  · rfl
  · rfl
  · dsimp only
    by_cases hc : ls1.log.Contains forgery.message forgery.signature
    · rw [if_pos hc]; simp only [pure_bind]
      apply evalSPMF_bind_congr' _; intro x
      rw [if_pos (show (reconstructDet ls1 x.1 x.2).log.Contains forgery.message forgery.signature from hc)]
    · rw [if_neg hc]
      have hr := evalSPMF_bind_left (lazyRunHash_couple (D := D) (baseH := baseH) (prfMsg := prfMsg)
        (cut (fun _ => 1) (idealProgram .verify (forgery.message, pkRootOf (v0.av topRootSite), forgery.signature)) remAfter)
        ls1 hinv1) (fun x => pure x.1.1.2)
      simp only [bind_assoc, pure_bind] at hr ⊢
      refine Eq.trans ?_ hr
      apply evalSPMF_bind_congr' _; intro x
      rw [if_neg (show ¬ (reconstructDet ls1 x.1 x.2).log.Contains forgery.message forgery.signature from hc)]

end ShrincsGolfCandidate.M167_2832.SecProjO2
