import ShrincsGolfCandidate.M167_2832.OccLocalCertM
import ShrincsGolfCandidate.M167_2832.OccLocalWCutL

/-!
# `M167_2832` Round-11 Weighted Horner Kernel Certificate (`OccLocalCertL.lean`)

Daisy-chained after `OccLocalCertM` so Lake never runs `rowM_chk` and `lgt_horner_ok_W` concurrently.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open ShrincsGolfCandidate.M167_2832.OccLocalWCutL
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

theorem rowL_len : enumCWL.length = wtL.length := by decide +kernel
theorem rowL_sum : wtL.sum = 512 := by decide +kernel
theorem rowL_small : wtL.sum * ((9 + 1) * (14 + 1) * ((19 + 1) * (0 + 1))) < Coeff.base := by decide +kernel

theorem lgtUnredNumW_ok :
    schedLGT.all (fun c =>
      let f := OccLocalTablesL.localFractionLGT (c.1 + c.2) c.1
      decide (0 < f.2 ∧
        lgtUnredNumW c * f.2 = f.1 * (512 ^ (c.1 + c.2 + 1) * 3 ^ c.2) ∧
        lgtUnredNumW c < placeBaseLGT)) = true := by
  decide +kernel

/-- The packed weighted Round-11 Horner check (`wtL`, `WtL = 512`, all 8 masks, all 143 target words). -/
theorem lgt_horner_ok_W :
    let PG := PGL 9 14 19 0 (enumCWL.zip wtL)
    ((enumCWL.zip wtL).map (fun p => (p.2 : Int) * fastTermLGT3W PG wtL.sum p.1)).sum =
      placeLGT schedLGT (fun c => (lgtUnredNumW c : Int)) := by
  decide +kernel


end ShrincsGolfCandidate.M167_2832.OccLocalCert
