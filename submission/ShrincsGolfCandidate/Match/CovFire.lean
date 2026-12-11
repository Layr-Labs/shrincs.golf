import ShrincsGolfCandidate.Match.CovSecond
import ShrincsGolfCandidate.Match.CodeWCovFire

/-! # Firewall and second moment at 2,760 (`CovFire.lean`)

The names of `CodeWCovFire.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Fire
export ShrincsGolfCandidate.KeyW.Fire (gap gB gap_tab mN tN tN_nonneg f4b F4 f4_le pb_eq gapL_nil foldl_sum gapL_nonneg gapL gap_nonneg gap_le_one wE
  wF fireK wF_nonneg wE_le loadF loadF_enn ev_loadF nd_le fireFact_of)
/-- The firewall gap of `NumSec.lean` (`Gt`) is the table `CodeW.Fire.tabN` that `CodeWFireNum.gap_tab` proves against the weighted `Mt`. -/
theorem same_gap : Match2769.Gt = ShrincsGolfCandidate.CodeW.Fire.tabN ∧ Match2769.gB = gB := ⟨rfl, rfl⟩
end ShrincsGolfCandidate.S2769.Fire

namespace ShrincsGolfCandidate.S2769.Cross
export ShrincsGolfCandidate.KeyW.Cross (cT cT_nonneg sum_true cross_nil cross_pt ndL_gap cross_mean xB xK xM m2C xM_nonneg crossSum_le
  strong_second_cross weak_facts_cross)
end ShrincsGolfCandidate.S2769.Cross
