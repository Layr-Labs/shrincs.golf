import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.UnsentCap
import ShrincsGolfCandidate.Match.UnsentSign
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 7 (`RedBillDet7.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

/-- **R2, layer 0** (`UnsentSign.Zero0`): the planted few-time top offers its pairs to the message hash of leaf 0 and returns the table's word, with counter 0
(`SignU.zero0_planted`: `eval_unsent_planted` and `eval_word_planted` at the leaf of layer 0, and the few-time rounds of `ftsOut`). Still open for layer 0
elsewhere: `Leak.alive` and `Leak.dead` (hypothesis `PkF.Law0` of `div_fix`), `unsent_le` of `UnsentFail` and the failure law of `CapU`. -/
theorem zero0 : SignU.Zero0 w pa pm raw base := SignU.zero0_planted hpa pm raw base

/-- E2. **The real signer** sends `sigOf` of the first usable digest, if every search succeeds. -/
theorem eval_sign_planted (hT : TreesOk w.sr) {m : Message} {s : Sig} (h : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key m) = some s) :
    ∃ i g, i < M_FTS ∧ decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt (rOfAns (pm m)) i) m)) = some g ∧ AliveAt (wordsOf w.sr raw) g.pos ∧
      s = sigOf w (wordsOf w.sr raw) (rAt (rOfAns (pm m)) i) g ∧
      ∀ j < i, ∀ g', decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg (rAt (rOfAns (pm m)) j) m)) = some g' → ¬ AliveAt (wordsOf w.sr raw) g'.pos := by
  exact SignU.eval_sign_planted hpa pm raw base hT (zero0 hpa pm raw base) h

end

section

open Classical

end

/-- F1. **Completeness of the signer**, which the contest asks for anyway. -/
theorem signerCap (sk : SecretKey) : Pr[= false | withRandomOracle (signsAll sk)] ≤ ofQ (1 / 2 ^ 128) :=
  CapU.signerCap_of trees_fail sk fun t base => zero0 (CapU.plantOf_prf sk t) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base

end ShrincsGolfCandidate.S2769.Red
