import ShrincsGolfCandidate.Match.CovLoad
import ShrincsGolfCandidate.Match.CodeWCovGame

/-! # The digest game at 2,760 (`CovGame.lean`)

The names of `CodeWCovGame.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey tape cE WFacts FireFact leafOf alive pLeaf
  FailLaw halfCost)
end ShrincsGolfCandidate.S2769.Security

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (chs histAt_eq rr gdEquiv rr_sum law sh_lt own_sh slot_sh card_class rr_le sum_class wgt_le rr_cases ev_loads
  ev_last sh_nonneg ev_all ev_diag nd cov_le Ycov_le)
end ShrincsGolfCandidate.S2769.Cen
