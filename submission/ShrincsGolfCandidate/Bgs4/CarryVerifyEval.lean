import ShrincsGolfCandidate.Bgs4.CarryVerifyTail

namespace ShrincsGolfCandidate.Bgs4.CarryVerifyEval
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
set_option maxHeartbeats 100000
set_option maxRecDepth 16000
attribute [local irreducible] decodeSig decodeHMsg HMsgCarry.weak CarryWire.restore CarryWire.carry

theorem old_eval (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (p : ParsedSig) (gd : GoodDigest) (hs : decodeSig sig = some p)
    (hd : decodeHMsg (h (wireHMsg p.r msg)) = some gd) :
    evalWithAnswerFn h (Scheme.verifyIdeal (msg,pk,sig)) =
      evalWithAnswerFn h (CarryVerifyTail.body pk p gd) := by
  rewrite [CarryVerifyTail.old_shape,hs]
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
  rewrite [hd]
  rfl

theorem carry_eval (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (ps p : ParsedSig) (gd : GoodDigest) (hz : CarryWire.carry sig = 0)
    (hs : decodeSig sig = some ps)
    (hd : HMsgCarry.weak (h (wireHMsg ps.r msg)) = some gd)
    (hr : decodeSig (CarryWire.restore (HMsgCarry.answerByte (h (wireHMsg ps.r msg))) sig) = some p) :
    evalWithAnswerFn h (CarryScheme.verifyIdeal (msg,pk,sig)) =
      evalWithAnswerFn h (CarryVerifyTail.body pk p gd) := by
  rewrite [CarryVerifyTail.carry_shape,if_neg (by exact not_not_intro hz),hs]
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
  rewrite [hd,hr]
  rfl

end ShrincsGolfCandidate.Bgs4.CarryVerifyEval
