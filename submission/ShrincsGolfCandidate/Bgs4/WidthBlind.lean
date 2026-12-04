import ShrincsGolfCandidate.Bgs4.WidthPending
import ShrincsGolfCandidate.Bgs4.WidthTargets
import ShrincsGolfCandidate.Bgs4.WidthHonest
import ShrincsGolfCandidate.Bgs4.WidthFullSign

namespace ShrincsGolfCandidate.Bgs4.WidthBlind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered)
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw extend
noncomputable def ensureWotsTgtRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (w : WotsLeaf) :
    ProbComp (ValidWots w.l.val × BlindState mFts mWots) :=
  match st.wotsTgtMap w with
  | some tgt => pure (tgt, st)
  | none => do
      let tgt ← WidthTargets.sample w.l.val
      pure (tgt, { st with wotsTgtMap := Function.update st.wotsTgtMap w (some tgt) })

noncomputable def ensureWotsRawRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (w : WotsLeaf) :
    ProbComp ((Fin mWots → BitVec 256) × BlindState mFts mWots) :=
  match st.wotsRawMap w with
  | some raw => pure (raw, st)
  | none => do
      let (tgt, st1) ← ensureWotsTgtRaw st w
      let raw0 ← sampleVec mWots
      let raw := WidthTargets.patch w mWots raw0 tgt
      pure (raw, { st1 with wotsRawMap := Function.update st1.wotsRawMap w (some raw) })

/-! #### 5c (cont.). Online Blind Query, Sign Step, Interact, and Full Blind Game -/

noncomputable def blindAllowedRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query) :
    Option (ProbComp (BitVec 256 × BlindState mFts mWots)) := by
  classical
  exact
    match frame q with
    | some (s, xs) =>
        if xs = (parents s).map (labelNode (WidthAction.values (partialCircuitVals st))) ∧
            ∀ u ∈ parents s, Disclosed st.sd st.sw u then
          some (ensureNh st s >>= fun p =>
            pure (combineSiteAns ((st.nvMap s).getD 0) p.1, p.2))
        else none
    | none =>
      match hMsgFrame q with
      | some (c, r, msg) =>
          match st.ftsMap msg with
          | some raw =>
              if h : msg ∈ st.signedMsgs ∧ st.rLoMap msg = some r ∧
                  inSearchPrefix decodeHMsg mFts raw c then
                some (pure (raw ⟨c, h.2.2.1⟩, st))
              else none
          | none => none
      | none =>
        match wotsFrame q with
        | some (w, c, nd) =>
            match st.wotsRawMap w with
            | some raw =>
                if h : (st.sw w).isSome ∧ st.nvMap (honestMsgSite w) = some nd ∧
                    inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                      (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) c then
                  some (pure (raw ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩, st))
                else none
            | none => none
        | none => none

noncomputable def blindQueryRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (q : Query) :
    ProbComp (BitVec 256 × BlindState mFts mWots) :=
  match blindAllowedRaw st q with
  | some act => act
  | none =>
      match st.cache q with
      | some y => pure (y, st)
      | none =>
          match wotsFrame q with
          | some (w, _, _) => do
              let (_, st1) ← ensureWotsTgtRaw st w
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, WidthPending.recordBad st1 q y)
          | none => do
              let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              pure (y, WidthPending.recordBad st q y)

noncomputable def blindRunHashRaw {α : Type} {mFts mWots : Nat} :
    OracleComp HashSpec α → BlindState mFts mWots → ProbComp (α × BlindState mFts mWots) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st => blindQueryRaw st q >>= fun p => recur p.1 p.2)

theorem blindRunHash_pureRaw {α : Type} {mFts mWots : Nat} (a : α) (st : BlindState mFts mWots) :
    blindRunHashRaw (pure a) st = pure (a, st) := by
  simp [blindRunHashRaw]

theorem blindRunHash_queryRaw {α : Type} {mFts mWots : Nat} (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) (st : BlindState mFts mWots) :
    blindRunHashRaw ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      blindQueryRaw st q >>= fun p => blindRunHashRaw (k p.1) p.2 := by
  simp [blindRunHashRaw]

noncomputable def blindSignFromRawRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message)
    (rawFts : Fin mFts → BitVec 256) :
    ProbComp (Option (Bytes S_BYTES) × BlindState mFts mWots) :=
  match firstSome decodeHMsg mFts rawFts with
  | none => pure (none, { st with log := st.log ++ [⟨msg, none⟩] })
  | some (ctrFts, gd) => do
      let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
      let (r0, st0) ← ensureWotsRawRaw st (wotsLeafOfPos ⟨0, by decide⟩ pos)
      let (r1, st1) ← ensureWotsRawRaw st0 (wotsLeafOfPos ⟨1, by decide⟩ pos)
      let (r2, st2) ← ensureWotsRawRaw st1 (wotsLeafOfPos ⟨2, by decide⟩ pos)
      let (r3, st3) ← ensureWotsRawRaw st2 (wotsLeafOfPos ⟨3, by decide⟩ pos)
      match firstSome (WidthBook.decode 0) (htSearchCap mWots 0) (vecPrefix (htSearchCap mWots 0) (htSearchCap_le mWots 0) r0),
            firstSome (WidthBook.decode 1) (htSearchCap mWots 1) (vecPrefix (htSearchCap mWots 1) (htSearchCap_le mWots 1) r1),
            firstSome (WidthBook.decode 2) (htSearchCap mWots 2) (vecPrefix (htSearchCap mWots 2) (htSearchCap_le mWots 2) r2),
            firstSome (WidthBook.decode 3) (htSearchCap mWots 3) (vecPrefix (htSearchCap mWots 3) (htSearchCap_le mWots 3) r3) with
      | some (c0, cw0), some (c1, cw1), some (c2, cw2), some (c3, cw3) => do
          let ctrs : Fin D_LAYERS → Nat := ![c0, c1, c2, c3]
          let cws : Fin D_LAYERS → WotsDigits := ![cw0, cw1, cw2, cw3]
          let (r, st5) ← revealRLo st3 msg
          let st6 ← revealLabels st5 (sigDisclosedLabels gd cws)
          let sig := encodeSig
            { r := r
              nodes := canonicalSigNodes (WidthAction.values (partialCircuitVals st6)) gd cws
              ctrFts := BitVec.ofNat 26 ctrFts
              ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
          pure (some sig,
            { st6 with
              sd := gd :: st6.sd
              sw := updateSw4 st6.sw pos ctrs cws
              signedMsgs := msg :: st6.signedMsgs
              log := st6.log ++ [⟨msg, some sig⟩] })
      | _, _, _, _ =>
          pure (none, { st3 with log := st3.log ++ [⟨msg, none⟩] })

noncomputable def blindSignStepRaw {mFts mWots : Nat} (st : BlindState mFts mWots) (msg : Message) :
    ProbComp (Option (Bytes S_BYTES) × BlindState mFts mWots) :=
  blindEnsureFts st msg >>= fun p => blindSignFromRawRaw p.2 msg p.1

noncomputable def blindInteractRaw {α : Type} {mFts mWots : Nat} :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → BlindState mFts mWots →
    ProbComp (Option (α × Nat) × BlindState mFts mWots) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          query (spec := unifSpec) coin >>= fun x => recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else blindQueryRaw st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else blindSignStepRaw st msg >>= fun p => recur p.1 (rem - 1) (srem - 1) p.2)

theorem blindInteract_pureRaw {α : Type} {mFts mWots : Nat} (a : α) (rem srem : Nat)
    (st : BlindState mFts mWots) :
    blindInteractRaw (pure a) rem srem st = pure (some (a, rem), st) := by
  simp [blindInteractRaw]

theorem blindInteract_queryRaw {α : Type} {mFts mWots : Nat}
    (q : (World + SigningSpec bgs4Sizes).Domain)
    (k : (World + SigningSpec bgs4Sizes).Range q → OracleComp (World + SigningSpec bgs4Sizes) α)
    (rem srem : Nat) (st : BlindState mFts mWots) :
    blindInteractRaw ((liftM (OracleSpec.query (spec := World + SigningSpec bgs4Sizes) q) :
        OracleComp (World + SigningSpec bgs4Sizes) _) >>= k) rem srem st =
      match q with
      | .inl (.inl coin) =>
          query (spec := unifSpec) coin >>= fun x => blindInteractRaw (k x) rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else blindQueryRaw st hq >>= fun p => blindInteractRaw (k p.1) (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else blindSignStepRaw st msg >>= fun p => blindInteractRaw (k p.1) (rem - 1) (srem - 1) p.2 := by
  cases q with
  | inl qW => cases qW <;> simp [blindInteractRaw]
  | inr _ => simp [blindInteractRaw]

/-- Full online blind game parameterized by a fixed pre-sampled digest tape. -/
noncomputable def runBlindGameRaw (mFts mWots Q : Nat) (adv : Adversary bgs4Sizes)
    (tape : List GoodDigest) : ProbComp (BlindState mFts mWots) := do
  let topNd ← ($ᵗ Node : ProbComp Node)
  let pk := nodeLo topNd
  let (res, st1) ← blindInteractRaw (adv pk) Q (min Q LIFETIME) (initBlindState topNd tape)
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← blindRunHashRaw
          (cut (fun _ => 1) (WidthProjected.verify (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1


end ShrincsGolfCandidate.Bgs4.WidthBlind
