-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RootProjTable
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 670000
set_option maxRecDepth 6500
namespace A156.Episodes.Fast.Join17
open A156.RootProj A156.Episodes.DirectRoot
def Cells : Prop :=
 ∀ (n : Fin 6) (k : Fin 15),n.val+k.val ≤ 17→
  ¬ (n.val=0∧k.val=0)→ ¬ (n.val=1∧k.val=0)→
  ieSum A156.Close.books n.val k.val=(replayIeNum n.val k.val : Int)
end A156.Episodes.Fast.Join17
