import ShrincsGolfCandidate.Bgs4.CarryGame.Secrets

namespace ShrincsGolfCandidate.Bgs4.CarryGame

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Security.Circuit Ext2899.BlindGame2899
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] M_FTS M_WOTS

/-- The new deterministic trial is the projection of the old trial in the
strict per-key H_MSG coordinates. -/
theorem trial_eq_map {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i =
      (Ext2899.BlindGame2899.trialFromSecrets
        (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω msg i).map CarryWire.skeleton := by
  let h := CarryOracle.twistHash (CarryCircuit.topPair ω.v) base
  cases ht : Ext2899.BlindGame2899.trialFromSecrets h ω msg i with
  | none =>
    have hn := (Ext2899.BlindGame2899.trialFromSecrets_eq_none_iff h ω msg i).mp ht
    have hn' : trialFromSecrets base ω msg i = none := by
      apply (trialFromSecrets_eq_none_iff base ω msg i).mpr
      intro gd hd
      apply hn gd
      change decodeHMsg (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base _) = some gd
      rw [CarryOracle.twistHash_hmsg]
      exact hd
    rw [hn']
    rfl
  | some full =>
    obtain ⟨gd, ctrs, cws, hd, hw, he⟩ := Ext2899.BlindGame2899.trialFromSecrets_some ht
    have hd' : HMsgCarry.strict (CarryCircuit.topPair ω.v)
        (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd := by
      change decodeHMsg (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base _) = some gd at hd
      rw [CarryOracle.twistHash_hmsg] at hd
      exact hd
    have hn := trialFromSecrets_of_accept hd' hw
    exact hn.trans (congrArg some (congrArg CarryWire.skeleton he.symm))

end ShrincsGolfCandidate.Bgs4.CarryGame
