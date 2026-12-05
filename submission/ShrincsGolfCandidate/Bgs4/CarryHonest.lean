import ShrincsGolfCandidate.Bgs4.CarrySignTop

namespace ShrincsGolfCandidate.Bgs4.CarryHonest

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Security.Circuit CarryOracle

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] Scheme.signIdeal Scheme.signIdealPlain

/-- The carry transformation changes no canonical secret or circuit query. -/
theorem agrees_twist (nodes : HMsgCarry.TopPair) {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h seed v) : AgreesOnCircuit (twistHash nodes h) seed v where
  prfBgsLo pos layer owner pair := by
    rw [twistHash_other nodes h _ (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsLo pos layer owner pair
  prfBgsHi pos layer owner pair := by
    rw [twistHash_other nodes h _ (by rw [queryTag_wireBgsPrf]; decide)]
    exact hag.prfBgsHi pos layer owner pair
  prfHtLo l tree leaf pair := by
    rw [twistHash_other nodes h _ (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtLo l tree leaf pair
  prfHtHi l tree leaf pair hi := by
    rw [twistHash_other nodes h _ (by rw [queryTag_wirePrfHt]; decide)]
    exact hag.prfHtHi l tree leaf pair hi
  site s := by
    rw [twistHash_other nodes h _ (by
      unfold canonicalQuery
      rw [queryTag_eq_zero_of_frame (frame_siteQuery s ((parents s).map (labelNode v)) (List.length_map _))]
      decide)]
    exact hag.site s

theorem honestWotsSearch_twist (nodes : HMsgCarry.TopPair) (h : Hash) (v : CircuitVals) (w : WotsLeaf) :
    honestWotsSearch (twistHash nodes h) v w = honestWotsSearch h v w :=
  eval_search nodes h w.l.val w.tree.val w.leaf.val (honestMsgPair v w) (auth0CarryOf v w) (htMaxCtr w.l.val) 0

/-- Rejection is measured by the strict key-dependent decoder. -/
def TrialRejected (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) : Prop :=
  ∀ gd, HMsgCarry.strict (CarryCircuit.topPair v) (h (wireHMsg (rAt r0 i) msg)) = some gd →
    ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = none

theorem trialRejected_twist (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (i : Nat) :
    Security.Circuit.TrialRejected (twistHash (CarryCircuit.topPair v) h) v r0 msg i ↔
      TrialRejected h v r0 msg i := by
  simp only [Security.Circuit.TrialRejected, TrialRejected, twistHash_hmsg, HMsgCarry.strict,
    honestWotsSearch_twist]

theorem cachedHash_eq {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h seed v) :
    CarrySignTop.cachedHash h seed = twistHash (CarryCircuit.topPair v) h := by
  unfold CarrySignTop.cachedHash
  rw [CarryCacheCircuit.halves_eq hag]

theorem eval_sign_plain {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) (msg : Message) :
    evalWithAnswerFn h (CarryScheme.signIdealPlain (sk, msg)) =
      (evalWithAnswerFn (twistHash (CarryCircuit.topPair v) h) (Scheme.signIdealPlain (sk, msg))).map
        CarryWire.skeleton := by
  rw [CarrySignTop.eval_sign_plain, cachedHash_eq hag]

theorem eval_sign_some (h : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (CarryScheme.signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (CarryScheme.signIdealPlain (sk, msg)) = some sig := by
  rw [CarrySignTop.eval_sign] at hs
  obtain ⟨full, hf, he⟩ := Option.map_eq_some_iff.mp hs
  rw [CarrySignTop.eval_sign_plain, evalWithAnswerFn_signIdeal_some _ _ full hf]
  exact congrArg some he

/-- The cached plain signer still returns the canonical signature for its first
strict accepted trial, now projected to the canonical internal skeleton. -/
theorem eval_sign_plain_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES} (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (CarryScheme.signIdealPlain (sk, msg)) = some sig) :
    let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
    ∃ (i : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      i < M_FTS ∧ (∀ k < i, TrialRejected h v r0 msg k) ∧
      HMsgCarry.strict (CarryCircuit.topPair v) (h (wireHMsg (rAt r0 i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS,
        honestWotsSearch h v (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      sig = CarryWire.skeleton (encodeSig (canonicalParsedSig v gd cws (rAt r0 i) ctrs)) := by
  rw [eval_sign_plain hag] at hsg
  obtain ⟨full, hf, he⟩ := Option.map_eq_some_iff.mp hsg
  have hh := eval_signIdealPlain_honest (agrees_twist (CarryCircuit.topPair v) hag) hf
  have hprf := twistHash_other (CarryCircuit.topPair v) h (wirePrfMsg (skPrfOf sk) msg)
    (by rw [queryTag_wirePrfMsg]; decide)
  simp only [hprf, trialRejected_twist, twistHash_hmsg, honestWotsSearch_twist] at hh
  obtain ⟨i, gd, ctrs, cws, hi, hrej, hd, hsw, hfull⟩ := hh
  refine ⟨i, gd, ctrs, cws, hi, hrej, ?_, hsw, ?_⟩
  · change decodeHMsg (HMsgCarry.twist (CarryCircuit.topPair v) (h (wireHMsg _ msg))) = some gd
    exact (congrArg (fun ans => decodeHMsg (HMsgCarry.twist (CarryCircuit.topPair v)
      (h (wireHMsg (rAt (rOfAns ans) i) msg)))) hprf).symm.trans hd
  · exact he.symm.trans (congrArg CarryWire.skeleton hfull)

end ShrincsGolfCandidate.Bgs4.CarryHonest
