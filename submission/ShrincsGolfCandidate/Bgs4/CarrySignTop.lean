import ShrincsGolfCandidate.Bgs4.CarrySignEval
import ShrincsGolfCandidate.Bgs4.CarryCacheCircuit

namespace ShrincsGolfCandidate.Bgs4.CarrySignTop

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook CarryOracle

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- The fixed per-call H_MSG change of coordinates, determined by tag-0/1 queries. -/
def cachedHash (h : Hash) (seed : BitVec 128) : Hash :=
  twistHash (TopCache.halves (evalWithAnswerFn h (TopCacheScheme.buildTopRowsM seed))) h

def finish : Option SignRes → Option (Bytes S_BYTES)
  | none => none
  | some (r, fts, (s1s, oths, auths, ctrs)) => some (encodeSig (mkParsedSig r fts s1s oths auths ctrs))

def carryFinish (res : Option SignRes) : Option (Bytes S_BYTES) := (finish res).map CarryWire.skeleton

theorem finish_shape (p : OracleComp HashSpec (Option SignRes)) :
    (do
      let res ← p
      match res with
      | none => pure none
      | some (r, fts, (s1s, oths, auths, ctrs)) => pure (some (encodeSig (mkParsedSig r fts s1s oths auths ctrs)))) =
      finish <$> p := by
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro res
  cases res with
  | none => rfl
  | some res => rcases res with ⟨r, fts, s1s, oths, auths, ctrs⟩; rfl

theorem carry_finish_shape (p : OracleComp HashSpec (Option SignRes)) :
    (do
      let res ← p
      match res with
      | none => pure none
      | some (r, fts, (s1s, oths, auths, ctrs)) =>
          pure (some (CarryWire.skeleton (encodeSig (mkParsedSig r fts s1s oths auths ctrs))))) =
      carryFinish <$> p := by
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro res
  cases res with
  | none => rfl
  | some res => rcases res with ⟨r, fts, s1s, oths, auths, ctrs⟩; rfl

theorem old_shape (sk : SecretKey) (msg : Message) :
    Scheme.signIdeal (sk, msg) = (do
      let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      finish <$> Scheme.signTryLoopMemo (skSeedOf sk) (rOfAns ans) msg M_FTS 0 MemoPR.empty 0) := by
  unfold Scheme.signIdeal
  apply bind_congr
  intro ans
  exact finish_shape _

theorem carry_shape (sk : SecretKey) (msg : Message) :
    CarryScheme.signIdeal (sk, msg) = (do
      let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
      carryFinish <$> CarryScheme.signTryLoopMemo cache (skSeedOf sk) (rOfAns ans) msg M_FTS 0 MemoPR.empty 0) := by
  unfold CarryScheme.signIdeal
  apply bind_congr
  intro ans
  apply bind_congr
  intro cache
  exact carry_finish_shape _

theorem eval_query_map {α β : Type} (nodes : HMsgCarry.TopPair) (h : Hash) (q : Query)
    (hq : queryTag q ≠ TAG_H_MSG) (f : BitVec 256 → OracleComp HashSpec α) (g : α → β) :
    evalWithAnswerFn (twistHash nodes h) (hQuery q >>= fun a => g <$> f a) =
      g (evalWithAnswerFn (twistHash nodes h) (f (h q))) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, twistHash_other nodes h q hq,
    evalWithAnswerFn_map]

theorem eval_old_twist (nodes : HMsgCarry.TopPair) (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn (twistHash nodes h) (Scheme.signIdeal (sk, msg)) =
      finish (evalWithAnswerFn (twistHash nodes h)
        (Scheme.signTryLoopMemo (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0 MemoPR.empty 0)) := by
  rw [old_shape]
  exact eval_query_map nodes h (wirePrfMsg (skPrfOf sk) msg)
    (by rw [queryTag_wirePrfMsg]; decide)
    (fun ans => Scheme.signTryLoopMemo (skSeedOf sk) (rOfAns ans) msg M_FTS 0 MemoPR.empty 0) finish

theorem eval_from_cache (h : Hash) (seed : BitVec 128) (pre : OracleComp HashSpec TopCache.Table)
    (hc : TopCacheScheme.Correct h seed (evalWithAnswerFn h pre)) (r0 : RVal) (msg : Message) :
    evalWithAnswerFn h (pre >>= fun cache => carryFinish <$>
      CarryScheme.signTryLoopMemo cache seed r0 msg M_FTS 0 MemoPR.empty 0) =
      carryFinish (evalWithAnswerFn (twistHash (TopCache.halves (evalWithAnswerFn h pre)) h)
        (Scheme.signTryLoopMemo seed r0 msg M_FTS 0 MemoPR.empty 0)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  exact congrArg carryFinish (CarrySignEval.eval_signTryLoopMemo h seed (evalWithAnswerFn h pre) hc r0 msg M_FTS 0 MemoPR.empty 0)

theorem eval_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (CarryScheme.signIdeal (sk, msg)) =
      (evalWithAnswerFn (cachedHash h (skSeedOf sk)) (Scheme.signIdeal (sk, msg))).map CarryWire.skeleton := by
  rw [carry_shape, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  unfold cachedHash
  rw [eval_old_twist]
  exact eval_from_cache h (skSeedOf sk) (TopCacheScheme.buildTopRowsM (skSeedOf sk))
    (TopCacheScheme.buildTopRows_correct h (skSeedOf sk))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg

theorem old_shape_plain (sk : SecretKey) (msg : Message) :
    Scheme.signIdealPlain (sk, msg) = (do
      let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      finish <$> Scheme.signTryLoop (skSeedOf sk) (rOfAns ans) msg M_FTS 0) := by
  unfold Scheme.signIdealPlain
  apply bind_congr
  intro ans
  exact finish_shape _

theorem carry_shape_plain (sk : SecretKey) (msg : Message) :
    CarryScheme.signIdealPlain (sk, msg) = (do
      let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
      carryFinish <$> CarryScheme.signTryLoop cache (skSeedOf sk) (rOfAns ans) msg M_FTS 0) := by
  unfold CarryScheme.signIdealPlain
  apply bind_congr
  intro ans
  apply bind_congr
  intro cache
  exact carry_finish_shape _

theorem eval_old_twist_plain (nodes : HMsgCarry.TopPair) (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn (twistHash nodes h) (Scheme.signIdealPlain (sk, msg)) =
      finish (evalWithAnswerFn (twistHash nodes h)
        (Scheme.signTryLoop (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg M_FTS 0)) := by
  rw [old_shape_plain]
  exact eval_query_map nodes h (wirePrfMsg (skPrfOf sk) msg)
    (by rw [queryTag_wirePrfMsg]; decide)
    (fun ans => Scheme.signTryLoop (skSeedOf sk) (rOfAns ans) msg M_FTS 0) finish

theorem eval_from_cache_plain (h : Hash) (seed : BitVec 128) (pre : OracleComp HashSpec TopCache.Table)
    (hc : TopCacheScheme.Correct h seed (evalWithAnswerFn h pre)) (r0 : RVal) (msg : Message) :
    evalWithAnswerFn h (pre >>= fun cache => carryFinish <$>
      CarryScheme.signTryLoop cache seed r0 msg M_FTS 0) =
      carryFinish (evalWithAnswerFn (twistHash (TopCache.halves (evalWithAnswerFn h pre)) h)
        (Scheme.signTryLoop seed r0 msg M_FTS 0)) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  exact congrArg carryFinish (CarrySignEval.eval_signTryLoop h seed (evalWithAnswerFn h pre) hc r0 msg M_FTS 0)

theorem eval_sign_plain (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (CarryScheme.signIdealPlain (sk, msg)) =
      (evalWithAnswerFn (cachedHash h (skSeedOf sk)) (Scheme.signIdealPlain (sk, msg))).map CarryWire.skeleton := by
  rw [carry_shape_plain, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  unfold cachedHash
  rw [eval_old_twist_plain]
  exact eval_from_cache_plain h (skSeedOf sk) (TopCacheScheme.buildTopRowsM (skSeedOf sk))
    (TopCacheScheme.buildTopRows_correct h (skSeedOf sk))
    (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg

end ShrincsGolfCandidate.Bgs4.CarrySignTop
