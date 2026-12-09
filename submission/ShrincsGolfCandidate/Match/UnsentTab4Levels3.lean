import ShrincsGolfCandidate.Match.UnsentTab4Data

/-! Independent Lean checks of search-cost table levels. -/

set_option maxRecDepth 1000000

namespace Next62.Cost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp

theorem c34 : lev 18446798701602677395 10 1487 (full 200 v33) (full 200 v33) v34 = true := by decide +kernel
theorem c32 : lev 18446798701602677395 7 1296 (full 200 v30) (full 200 v31) v32 = true := by decide +kernel
theorem ck6 : lev 18447261662779191468 6 493 (full 200 vk5) (full 200 vk5) vk6 = true := by decide +kernel
theorem c31 : lev 18446798701602677395 6 493 (full 200 v29) (full 200 v29) v31 = true := by decide +kernel
theorem ck5 : lev 18447261662779191468 5 276 (full 200 vk4) (full 200 vk4) vk5 = true := by decide +kernel
theorem c42 : lev 18446798701602677395 4 231 (full 200 v41) (full 200 v41) v42 = true := by decide +kernel
theorem ck4 : lev 18447261662779191468 4 188 (full 200 vk3) (full 200 vk3) vk4 = true := by decide +kernel
theorem ck3 : lev 18447261662779191468 3 144 (full 200 vk2) (full 200 vk2) vk3 = true := by decide +kernel
theorem c33 : lev 18446798701602677395 0 40 t0 t0 v33 = true := by decide +kernel

end Next62.Cost
