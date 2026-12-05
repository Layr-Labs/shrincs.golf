import ShrincsGolfCandidate.Bgs4.CarryCorrectnessTransport

namespace ShrincsGolfCandidate.Bgs4.CarryCorrectness
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook CarryOracle
set_option maxRecDepth 16000
set_option maxHeartbeats 100000
attribute [local irreducible] bgsVerifyFtsM verifyHtLoop decodeHMsg Scheme.signIdeal
  CarryScheme.signIdeal encodeSig decodeSig HMsgCarry.weak
  HMsgCarry.strict CarryWire.skeleton CarryWire.restore CarrySignTop.cachedHash

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (CarryScheme.signIdeal (sk,msg)) = some sig) :
    evalWithAnswerFn h (CarryScheme.verifyIdeal (msg,pk,sig)) = some () := by
  rw [CarrySignTop.eval_sign] at hsg
  obtain ⟨full,hfull,hs⟩ := Option.map_eq_some_iff.mp hsg
  obtain ⟨p,gd,hp,he,hd,hc⟩ := CarryHonestAuth.sign_witness h sk msg full hfull
  have hkg' : evalWithAnswerFn (CarrySignTop.cachedHash h (skSeedOf sk)) (keygenIdeal sk) = some pk :=
    by
      unfold CarrySignTop.cachedHash
      rw [CarryVerifyOracle.eval_keygen]
      exact hkg
  have hv := Scheme.honest_correct _ sk msg pk full hkg' hfull
  unfold CarrySignTop.cachedHash at hv
  have hdecode : decodeSig full = some p := by rw [he]; exact decodeSig_encodeSig p hp
  rw [← hs,verify_transport _ h msg pk full p gd hdecode hd hc]
  exact hv

theorem public_honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : CarryPublicWire.Compact)
    (hkg : evalWithAnswerFn h (CarryPublicScheme.publicProgram .keygen sk) = some pk)
    (hsg : evalWithAnswerFn h (CarryPublicScheme.publicProgram .sign (sk,msg)) = some sig) :
    evalWithAnswerFn h (CarryPublicScheme.publicProgram .verify (msg,pk,sig)) = some () := by
  rw [CarryPublicScheme.eval_public_sign] at hsg
  obtain ⟨full,hfull,he⟩ := Option.map_eq_some_iff.mp hsg
  have hn := CarryPublicScheme.sign_normalized h (sk,msg) full hfull
  change evalWithAnswerFn h (CarryScheme.verifyIdeal (msg,pk,CarryPublicWire.widen sig)) = some ()
  rw [← he,CarryPublicWire.widen_compact full hn]
  exact honest_correct h sk msg pk full hkg hfull

end ShrincsGolfCandidate.Bgs4.CarryCorrectness
