import ShrincsGolfCandidate.Match.UnsentTab4Data

/-! Independent Lean checks of search-cost table levels. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp

theorem c38 : lev 18446798701602677395 10 1487 (full 200 v37) (full 200 v37) v38 = true := by decide +kernel
theorem ck13 : lev 18447261662779191468 7 1296 (full 200 vk11) (full 200 vk12) vk13 = true := by decide +kernel
theorem c20 : lev 18446798701602677395 8 809 (full 200 v19) (full 200 v19) v20 = true := by decide +kernel
theorem ck10 : lev 18447261662779191468 5 276 (full 200 vk9) (full 200 vk9) vk10 = true := by decide +kernel
theorem c37 : lev 18446798701602677395 4 231 (full 200 v36) (full 200 v36) v37 = true := by decide +kernel
theorem c23 : lev 18446798701602677395 4 188 (full 200 v22) (full 200 v22) v23 = true := by decide +kernel
theorem c22 : lev 18446798701602677395 3 144 (full 200 v2) (full 200 v2) v22 = true := by decide +kernel

end Next62.Cost
