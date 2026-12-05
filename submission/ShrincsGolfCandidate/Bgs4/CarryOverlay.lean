import ShrincsGolfCandidate.Bgs4.CarrySignTop
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.SignSecrets

namespace ShrincsGolfCandidate.Bgs4.CarryOverlay

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- An overlay's dependence on the base oracle is pointwise. -/
theorem fullOverlay_base_point {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    {h₁ h₂ : Hash} {q : Query} (he : h₁ q = h₂ q) : fullOverlay h₁ ω q = fullOverlay h₂ ω q := by
  simp only [fullOverlay, circuitOverlay, he]

theorem fullOverlay_tag3 {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    {q : Query} (hq : queryTag q = TAG_H_MSG) : fullOverlay base ω q = base q := by
  have h2 : prfMsgFrame (skPrfOf ω.sk) q = none := by
    cases hf : prfMsgFrame (skPrfOf ω.sk) q with
    | none => rfl
    | some msg => have ht := (queryTag_of_prfMsgFrame hf).1; rw [hq] at ht; contradiction
  have h4 : wotsFrame q = none := by
    cases hf : wotsFrame q with
    | none => rfl
    | some w => have ht := queryTag_of_wotsFrame hf; rw [hq] at ht; contradiction
  unfold fullOverlay
  rw [h2, h4]
  exact circuitOverlay_other_tag base (skSeedOf ω.sk) ω.v (by rw [hq]; decide) (by rw [hq]; decide)

theorem twist_fullOverlay {mFts mWots : Nat} (nodes : HMsgCarry.TopPair) (base : Hash)
    (ω : FullSecrets mFts mWots) :
    CarryOracle.twistHash nodes (fullOverlay base ω) = fullOverlay (CarryOracle.twistHash nodes base) ω := by
  funext q
  by_cases hq : queryTag q = TAG_H_MSG
  · rw [CarryOracle.twistHash, if_pos hq, fullOverlay_tag3 base ω hq,
      fullOverlay_tag3 (CarryOracle.twistHash nodes base) ω hq]
    rw [CarryOracle.twistHash, if_pos hq]
  · rw [CarryOracle.twistHash_other nodes (fullOverlay base ω) q hq]
    exact fullOverlay_base_point ω (CarryOracle.twistHash_other nodes base q hq).symm

theorem cachedHash_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    CarrySignTop.cachedHash (fullOverlay base ω) (skSeedOf ω.sk) =
      fullOverlay (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω := by
  unfold CarrySignTop.cachedHash
  rw [CarryCacheCircuit.halves_eq (fullOverlay_agrees base ω), twist_fullOverlay]

/-- The carry-aware plain signer is the planted first strict hit, encoded as the
canonical skeleton. The transformation knows the planted pair, not just the key. -/
theorem eval_sign_plain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (CarryScheme.signIdealPlain (ω.sk, msg)) =
      (signFromSecrets (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω msg).map CarryWire.skeleton := by
  rw [CarrySignTop.eval_sign_plain, cachedHash_fullOverlay, eval_signIdealPlain_fullOverlay]

end ShrincsGolfCandidate.Bgs4.CarryOverlay
