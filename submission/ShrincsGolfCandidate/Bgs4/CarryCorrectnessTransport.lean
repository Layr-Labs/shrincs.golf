import ShrincsGolfCandidate.Bgs4.CarryHonestAuth
import ShrincsGolfCandidate.Bgs4.CarryVerifyEval
import ShrincsGolfCandidate.Bgs4.CarryPublicScheme

namespace ShrincsGolfCandidate.Bgs4.CarryCorrectness
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook CarryOracle
set_option maxRecDepth 16000
set_option maxHeartbeats 100000
attribute [local irreducible] bgsVerifyFtsM verifyHtLoop decodeHMsg Scheme.signIdeal
  CarryScheme.signIdeal encodeSig decodeSig HMsgCarry.weak
  HMsgCarry.strict CarryWire.skeleton CarryWire.restore CarrySignTop.cachedHash

theorem verify_transport (nodes : HMsgCarry.TopPair) (h : Hash) (msg : Message) (pk : PublicKey)
    (full : Bytes S_BYTES) (p : ParsedSig) (gd : GoodDigest)
    (hdecode : decodeSig full = some p)
    (hd : HMsgCarry.strict nodes (h (wireHMsg p.r msg)) = some gd)
    (hc : CarryWire.carry full = HMsgCarry.answerByte (h (wireHMsg p.r msg))) :
    evalWithAnswerFn h (CarryScheme.verifyIdeal (msg,pk,CarryWire.skeleton full)) =
      evalWithAnswerFn (twistHash nodes h) (Scheme.verifyIdeal (msg,pk,full)) := by
  obtain ⟨ps,hs,hr⟩ := CarryCodec.decode_restore_exists hdecode 0
  have hskeq : CarryWire.restore 0 full = CarryWire.skeleton full := by
    unfold CarryWire.restore CarryWire.skeleton
    rfl
  have hs : decodeSig (CarryWire.skeleton full) = some ps :=
    (congrArg decodeSig hskeq).symm.trans hs
  have hrestore := CarryCodec.canonical_restore _ full trivial hc
  have hw := (HMsgCarry.strict_some_iff _ _ _).mp hd |>.1
  have hold : decodeHMsg (twistHash nodes h (wireHMsg p.r msg)) = some gd := by
    rewrite [twistHash_hmsg]
    simpa only [HMsgCarry.strict] using hd
  have hrest : decodeSig (CarryWire.restore (HMsgCarry.answerByte (h (wireHMsg ps.r msg)))
      (CarryWire.skeleton full)) = some p := by
    rewrite [hr,hrestore]
    exact hdecode
  have hweak : HMsgCarry.weak (h (wireHMsg ps.r msg)) = some gd := by
    rewrite [hr]
    exact hw
  exact (CarryVerifyEval.carry_eval h msg pk _ ps p gd (CarryWire.carry_skeleton full) hs hweak hrest).trans
    ((eval_other nodes h _ (CarryVerifyTail.only_body pk p gd)).symm.trans
      (CarryVerifyEval.old_eval (twistHash nodes h) msg pk full p gd hdecode hold).symm)

end ShrincsGolfCandidate.Bgs4.CarryCorrectness
