import ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows

namespace ShrincsGolfCandidate.F139_2846.Machine.SignCosts

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

/-- Layers 0–2 each prepare a complete tree. The first authentication leaf
    is computed before the digest search and reused in the leaf sweep. -/
def layerBlocks (l : Fin 4) : Nat := htN l * (leafBlocks l + 1) - 1

/-- Layer 3 needs only freshly computed chain prefixes because the upfront
    tree already supplies its authentication path. -/
def topPrefixBlocks : Nat := (htL 3 + 1) / 2 + 1 + htSignChains 3

theorem deterministic_blocks :
    1 + KEYGEN_COMPS + (SignBgsRows.rowCost 11 + 31) +
      (layerBlocks 0 + layerBlocks 1 + layerBlocks 2) + topPrefixBlocks = SIGN_DET_COMPS := by
  decide

theorem wots_search_limit (l : Fin 4) (used : Nat) :
    (Kq + 1 - used) * step l ≤ 2 ^ 23 := by
  have hm := Nat.mul_le_mul_right (step l) (Nat.sub_le (Kq + 1) used)
  exact hm.trans (by fin_cases l <;> decide)

/-- A 300-cycle allowance for each digest trial and the checked 193-cycle
    folded-trial allowance fit together below the contest cycle limit. -/
theorem search_cycles_room :
    193 * (FTS_MAX_CTR + 1) + 4 * (300 * 2 ^ 23) + 20_000_000_000 < CYCLE_LIMIT := by
  decide

end ShrincsGolfCandidate.F139_2846.Machine.SignCosts
