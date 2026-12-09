import ShrincsGolfCandidate.Match.UnsentTab4Data

/-! Independent Lean checks of search-cost table levels. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp

theorem c44 : lev 18446798701602677395 8 1540 (full 200 v43) (full 200 v43) v44 = true := by decide +kernel
theorem c39 : lev 18446798701602677395 8 1540 (full 200 v38) (full 200 v38) v39 = true := by decide +kernel
theorem ck12 : lev 18447261662779191468 6 493 (full 200 vk10) (full 200 vk10) vk12 = true := by decide +kernel
theorem c30 : lev 18446798701602677395 6 493 (full 200 v24) (full 200 v29) v30 = true := by decide +kernel
theorem c29 : lev 18446798701602677395 5 276 (full 200 v28) (full 200 v28) v29 = true := by decide +kernel
theorem ck9 : lev 18447261662779191468 4 188 (full 200 vk8) (full 200 vk8) vk9 = true := by decide +kernel
theorem ck8 : lev 18447261662779191468 3 144 (full 200 vk1) (full 200 vk1) vk8 = true := by decide +kernel
theorem c41 : lev 18446798701602677395 4 115 (full 200 v40) (full 200 v40) v41 = true := by decide +kernel

end Next62.Cost
