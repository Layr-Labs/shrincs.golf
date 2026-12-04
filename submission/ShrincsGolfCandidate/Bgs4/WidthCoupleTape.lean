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
theorem map_ensureNh_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (t : List GoodDigest) :
    ensureNh { st with tapeRest := t } s =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureNh st s := by
  unfold ensureNh
  cases st.nhMap s with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_ensureWotsTgt_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (t : List GoodDigest) :
    ensureWotsTgtRaw { st with tapeRest := t } w =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureWotsTgtRaw st w := by
  unfold ensureWotsTgtRaw
  cases st.wotsTgtMap w with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_ensureWotsRaw_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (w : WotsLeaf) (t : List GoodDigest) :
    ensureWotsRawRaw { st with tapeRest := t } w =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> ensureWotsRawRaw st w := by
  unfold ensureWotsRawRaw
  cases st.wotsRawMap w with
  | some _ => simp only [map_pure]
  | none =>
    dsimp only
    rw [map_ensureWotsTgt_tapeRest]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_revealSeed_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (sd : Seed) (t : List GoodDigest) :
    revealSeed { st with tapeRest := t } sd =
      (fun st' => { st' with tapeRest := t }) <$> revealSeed st sd := by
  unfold revealSeed
  cases st.svMap sd with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_revealSite_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (s : Site) (t : List GoodDigest) :
    revealSite { st with tapeRest := t } s =
      (fun st' => { st' with tapeRest := t }) <$> revealSite st s := by
  unfold revealSite
  cases st.nvMap s with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_revealLabels_tapeRest {mFts mWots : Nat} (L : List Label)
    (st : BlindState mFts mWots) (t : List GoodDigest) :
    revealLabels { st with tapeRest := t } L =
      (fun st' => { st' with tapeRest := t }) <$> revealLabels st L := by
  induction L generalizing st with
  | nil => simp only [revealLabels, map_pure]
  | cons u rest ih =>
    simp only [revealLabels]
    cases u with
    | inl sd =>
      simp only [revealLabel, map_revealSeed_tapeRest, map_eq_pure_bind, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext st'; rw [ih st', map_eq_pure_bind]
    | inr s =>
      simp only [revealLabel, map_revealSite_tapeRest, map_eq_pure_bind, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext st'; rw [ih st', map_eq_pure_bind]

theorem map_revealRLo_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (msg : Message) (t : List GoodDigest) :
    revealRLo { st with tapeRest := t } msg =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> revealRLo st msg := by
  unfold revealRLo
  cases st.rLoMap msg with
  | some _ => simp only [map_pure]
  | none => simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem blindAllowed_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (t : List GoodDigest) :
    blindAllowedRaw { st with tapeRest := t } q =
      (Option.map (fun act => (fun p => (p.1, { p.2 with tapeRest := t })) <$> act)) (blindAllowedRaw st q) := by
  classical
  unfold blindAllowedRaw
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩; dsimp only
    have hpcv : partialCircuitVals { st with tapeRest := t } = partialCircuitVals st := rfl
    rw [hpcv]
    split_ifs
    · dsimp only [Option.map_some]; congr 1
      rw [map_ensureNh_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    · rfl
  | none =>
    cases hMsgFrame q with
    | some p =>
      rcases p with ⟨c, r, msg⟩; dsimp only
      cases st.ftsMap msg with
      | none => rfl
      | some raw => dsimp only; split_ifs <;> simp only [Option.map_some, Option.map_none, map_pure]
    | none =>
      cases wotsFrame q with
      | some p =>
        rcases p with ⟨w, c, nd⟩; dsimp only
        cases st.wotsRawMap w with
        | none => rfl
        | some raw => dsimp only; split_ifs <;> simp only [Option.map_some, Option.map_none, map_pure]
      | none => rfl
private theorem old_record_tape {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (y : BitVec 256) (t : List GoodDigest) :
    blindRecordBad { st with tapeRest := t } q y = { blindRecordBad st q y with tapeRest := t } := by
  classical
  unfold blindRecordBad; dsimp only
  cases frame q with
  | some p =>
    rcases p with ⟨s, xs⟩; dsimp only
    split_ifs
    · rfl
    · cases st.nvMap s <;> rfl
  | none =>
    split_ifs
    · rfl
    · rfl
    · cases hMsgFrame q with
      | some _ => rfl
      | none =>
        cases wotsFrame q with
        | some _ => rfl
        | none => rfl

theorem blindRecordBad_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query)
    (y : BitVec 256) (t : List GoodDigest) :
    WidthPending.recordBad {st with tapeRest:=t} q y = {WidthPending.recordBad st q y with tapeRest:=t} := by
  unfold WidthPending.recordBad
  cases h : frame q with
  | none => exact old_record_tape st q y t
  | some p =>
    rcases p with ⟨s,xs⟩
    change WidthPending.recordFrame {st with tapeRest:=t} q y s xs = {WidthPending.recordFrame st q y s xs with tapeRest:=t}
    cases hn : st.nvMap s <;> simp only [WidthPending.recordFrame,WidthPending.parentList,hn]
theorem map_blindQuery_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (q : Query) (t : List GoodDigest) :
    blindQueryRaw { st with tapeRest := t } q =
      (fun p => (p.1, { p.2 with tapeRest := t })) <$> blindQueryRaw st q := by
  unfold blindQueryRaw
  rw [blindAllowed_tapeRest]
  cases blindAllowedRaw st q with
  | some act => rfl
  | none =>
    simp only [Option.map_none]
    cases st.cache q with
    | some y => simp only [map_pure]
    | none =>
      cases wotsFrame q with
      | some p =>
        rcases p with ⟨w, _, _⟩; dsimp only
        rw [map_ensureWotsTgt_tapeRest]
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, blindRecordBad_tapeRest]
      | none =>
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, blindRecordBad_tapeRest]

theorem map_blindRunHash_tapeRest {α : Type} {mFts mWots : Nat}
    (p : OracleComp HashSpec α) (st : BlindState mFts mWots) (t : List GoodDigest) :
    blindRunHashRaw p { st with tapeRest := t } =
      (fun r => (r.1, { r.2 with tapeRest := t })) <$> blindRunHashRaw p st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp only [blindRunHash_pureRaw, map_pure]
  | query_bind q k ih =>
    rw [blindRunHash_queryRaw, blindRunHash_queryRaw, map_blindQuery_tapeRest]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r; rw [ih r.1 r.2, map_eq_pure_bind]

theorem map_blindSignFromRaw_tapeRest {mFts mWots : Nat} (st : BlindState mFts mWots)
    (msg : Message) (rawFts : Fin mFts → BitVec 256) (t : List GoodDigest) :
    blindSignFromRawRaw { st with tapeRest := t } msg rawFts =
      (fun r => (r.1, { r.2 with tapeRest := t })) <$> blindSignFromRawRaw st msg rawFts := by
  unfold blindSignFromRawRaw
  generalize firstSome decodeHMsg mFts rawFts = oFts
  cases oFts with
  | none => simp only [map_pure]
  | some p =>
    rcases p with ⟨ctrFts, gd⟩; dsimp only
    simp only [map_eq_pure_bind, bind_assoc]
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r0
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r1
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r2
    rw [map_ensureWotsRaw_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r3
    generalize firstSome (WidthBook.decode 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0.1) = o0
    generalize firstSome (WidthBook.decode 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1.1) = o1
    generalize firstSome (WidthBook.decode 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2.1) = o2
    generalize firstSome (WidthBook.decode 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3.1) = o3
    rcases o0 with _ | ⟨c0, cw0⟩; · simp only [pure_bind]
    rcases o1 with _ | ⟨c1, cw1⟩; · simp only [pure_bind]
    rcases o2 with _ | ⟨c2, cw2⟩; · simp only [pure_bind]
    rcases o3 with _ | ⟨c3, cw3⟩; · simp only [pure_bind]
    dsimp only
    rw [map_revealRLo_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext r5
    rw [map_revealLabels_tapeRest]; simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    apply congrArg (Bind.bind _); funext st6; rfl


end ShrincsGolfCandidate.Bgs4.WidthCouple
