-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.Join17Cells
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace A156.Launch17
open A156.Partition A156.Three A156.Cone A156.Sampling A156.Tail A156.Accepted
open A156.C4 A156.Prices A156.U16Q17 A156.RootProj
open A156.Episodes.DirectRoot A156.Episodes.Fast
open scoped Classical
theorem balancedDirectProb_le_rootPrefix6_of_cells (cells : Join17.Cells) :
   ∀ (n : Fin 6) (k : Fin 15),n.val + k.val ≤ 17→
     balancedDirectProb A156.Close.books n.val k.val ≤
       (rootPrefix6 n.val k.val : Rat) / ((2 ^ 192 : Nat) : Rat):=by
 intro n k hnk
 change balancedDirectProb A156.Close.books n.val k.val ≤ rootPrefix6Rat n.val k.val
 by_cases h00 : n.val=0∧k.val=0
 · rw [h00.1,h00.2]
   exact (cell_0_0_exact _).2
 · by_cases h10 : n.val=1∧k.val=0
   · rw [h10.1,h10.2]
     exact cell_1_0_exact.2
   · exact balancedDirectProb_le_rootPrefix6_of_ieNum n k (cells n k hnk h00 h10)
end A156.Launch17
end
