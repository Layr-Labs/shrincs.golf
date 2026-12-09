import ShrincsGolfCandidate.Match.UnsentTab4Data

/-! Independent Lean checks of search-cost table levels. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp

theorem c43 : lev 18446798701602677395 10 1487 (full 200 v42) (full 200 v42) v43 = true := by decide +kernel
theorem ck7 : lev 18447261662779191468 7 1296 (full 200 vk6) (full 200 vk6) vk7 = true := by decide +kernel
theorem c26 : lev 18446798701602677395 7 1296 (full 200 v25) (full 200 v25) v26 = true := by decide +kernel
theorem ck2 : lev 18447261662779191468 4 162 (full 200 vk1) (full 200 vk1) vk2 = true := by decide +kernel
theorem c40 : lev 18446798701602677395 0 40 t0 t0 v40 = true := by decide +kernel
theorem c36 : lev 18446798701602677395 0 40 t0 t0 v36 = true := by decide +kernel
theorem ck1 : lev 18447261662779191468 0 14 (List.replicate 46 S) (List.replicate 46 S) vk1 = true := by decide +kernel

end Next62.Cost
