import ShrincsGolfCandidate.Bgs4.WidthBlind
import ShrincsGolfCandidate.Bgs4.WidthDetach
import ShrincsGolfCandidate.Bgs4.WidthRealDomain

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
/-- Complete partial secrets in `st` using an independent `ωRest : FullSecrets mFts mWots`. -/
noncomputable def extend {mFts mWots : Nat} (st : BlindState mFts mWots)
    (ωRest : FullSecrets mFts mWots) : FullSecrets mFts mWots :=
  { sk := ωRest.sk
    v :=
      { sv := fun sd => (st.svMap sd).getD (ωRest.v.sv sd)
        nv := fun s => (st.nvMap s).getD (ωRest.v.nv s)
        nh := fun s => (st.nhMap s).getD (ωRest.v.nh s) }
    rLo := fun m => (st.rLoMap m).getD (ωRest.rLo m)
    rHi := ωRest.rHi
    ftsRaw := fun m => (st.ftsMap m).getD (ωRest.ftsRaw m)
    wotsRaw := fun w =>
      match st.wotsRawMap w with
      | some raw => raw
      | none =>
          match st.wotsTgtMap w with
          | some tgt => WidthTargets.patch w mWots (ωRest.wotsRaw w) tgt
          | none => ωRest.wotsRaw w }
structure BlindInv {mFts mWots : Nat} (st : BlindState mFts mWots) : Prop where
  hcons : SignedConsistent st.sd st.sw
  hsv : ∀ sd, (st.svMap sd).isSome ↔ Disclosed st.sd st.sw (.inl sd)
  hnv : ∀ s, (st.nvMap s).isSome ↔ Disclosed st.sd st.sw (.inr s)
  hrLo : ∀ m, (st.rLoMap m).isSome ↔ m ∈ st.signedMsgs
  hftsSigned : ∀ m ∈ st.signedMsgs, (st.ftsMap m).isSome
  hwotsSigned : ∀ w ctr0 cw0, st.sw w = some (ctr0, cw0) →
    ∃ raw, ∃ tgt : ValidWots w.l.val, st.wotsRawMap w = some raw ∧ st.wotsTgtMap w = some tgt ∧
      firstSome (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (ctr0, cw0) ∧ cw0 = tgt.1
  hwotsRawPatch : ∀ w raw, st.wotsRawMap w = some raw →
    ∃ tgt : ValidWots w.l.val, st.wotsTgtMap w = some tgt ∧
      ∀ c cw, firstSome (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) raw) = some (c, cw) → cw = tgt.1
  hpending : ∀ g ∈ st.pending, PendingUnsampled st g

/-- Coupling invariant: `BlindState` faithfully tracks `DetState` and dominates `finalBadRaw`. -/
structure DetDom {mFts mWots : Nat} (st : BlindState mFts mWots) (detSt : DetState)
    (ω : FullSecrets mFts mWots) : Prop where
  hsd : detSt.sd = st.sd
  hsw : detSt.sw = st.sw
  hsm : detSt.signedMsgs = st.signedMsgs
  hlog : detSt.log = st.log
  hseen : ∀ q, q ∈ detSt.seenCase2 ↔ (st.cache q).isSome
  hbad : detSt.badNow = true → (st.badNonTag3 || st.pending.any (pendingHit ω)) = true
  htag3 : ∀ y ∈ detSt.tag3Ans, y ∈ st.tag3Ans
  htag4 : ∀ p ∈ detSt.tag4Ans,
    st.badNonTag3 = true ∨ ∃ tgt : ValidWots p.1.l.val, st.wotsTgtMap p.1 = some tgt ∧ decodeWots p.1.l.val p.2 ≠ some tgt.1


end ShrincsGolfCandidate.Bgs4.WidthCouple
