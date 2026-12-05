import ShrincsGolfCandidate.Bgs4.CarrySignTop
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-! Machine query order: build the top cache immediately after DP initialization,
then evaluate PRF_msg and enter the trial loop. Pointwise output, compression and
query-count equalities connect this order to the proved carry security program. -/
namespace ShrincsGolfCandidate.Bgs4.CarryMachine.Ideal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire CarrySignTop
open Machine.Base
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def signRes (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option SignRes) := do
  let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
  let ans ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  CarryScheme.signTryLoopMemo cache (skSeedOf sk) (rOfAns ans) msg M_FTS 0 MemoPR.empty 0

/-- The existing packer may write the full final byte; public output truncates it. -/
def signFull (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) :=
  finish <$> signRes sk msg

theorem eval_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (signFull sk msg)).map CarryWire.skeleton =
      evalWithAnswerFn h (CarryScheme.signIdeal (sk,msg)) := by
  rw [CarrySignTop.carry_shape]
  simp only [signFull,signRes,evalWithAnswerFn_map,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
  rfl

theorem compBlocks_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    compBlocks h (signFull sk msg) = compBlocks h (CarryScheme.signIdeal (sk,msg)) := by
  rw [CarrySignTop.carry_shape]
  simp only [signFull,signRes,map_eq_bind_pure_comp,compBlocks_bind,Function.comp_apply,compBlocks_pure,
    evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,compBlocks_hQuery,Nat.add_zero]
  omega

theorem hashCalls_sign (h : Hash) (sk : SecretKey) (msg : Message) :
    hashCalls h (signFull sk msg) = hashCalls h (CarryScheme.signIdeal (sk,msg)) := by
  rw [CarrySignTop.carry_shape]
  simp only [signFull,signRes,hashCalls_map,hashCalls_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
  change _ + (1 + _) = 1 + (_ + _)
  omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.Ideal
