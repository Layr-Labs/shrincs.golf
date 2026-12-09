import ShrincsGolfCandidate.Match.UnsentTab4Data

/-! Independent Lean checks of search-cost table levels. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp

theorem c21 : lev 18446798701602677395 8 1591 (full 200 v20) (full 200 v20) v21 = true := by decide +kernel
theorem c35 : lev 18446798701602677395 8 1540 (full 200 v34) (full 200 v34) v35 = true := by decide +kernel
theorem ck11 : lev 18447261662779191468 6 493 (full 200 vk5) (full 200 vk10) vk11 = true := by decide +kernel
theorem c25 : lev 18446798701602677395 6 493 (full 200 v24) (full 200 v24) v25 = true := by decide +kernel
theorem c24 : lev 18446798701602677395 5 276 (full 200 v23) (full 200 v23) v24 = true := by decide +kernel
theorem c28 : lev 18446798701602677395 4 188 (full 200 v27) (full 200 v27) v28 = true := by decide +kernel
theorem c27 : lev 18446798701602677395 3 144 (full 200 v1) (full 200 v1) v27 = true := by decide +kernel

end Next62.Cost
