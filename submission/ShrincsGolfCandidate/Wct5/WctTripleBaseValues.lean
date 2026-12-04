import ShrincsGolfCandidate.Wct5.WctTripleArithmetic

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

set_option maxRecDepth 20000 in theorem eval_EA0 : EAVal 0 = 2584890367424 := rfl
set_option maxRecDepth 20000 in theorem eval_EA1 : EAVal 1 = 821186789803 := rfl
set_option maxRecDepth 50000 in theorem eval_EA2 : EAVal 2 = 154117336406 := rfl
set_option maxRecDepth 100000 in set_option maxHeartbeats 1000000 in theorem eval_E3AFast : E3AFast = 7750240849 := rfl
set_option maxRecDepth 20000 in theorem eval_EB0 : EBVal 0 = 429104659408776 := rfl
set_option maxRecDepth 20000 in theorem eval_EB1 : EBVal 1 = 133541171051561 := rfl
set_option maxRecDepth 50000 in theorem eval_EB2 : EBVal 2 = 28375639389253 := rfl

end ShrincsGolfCandidate.Wct5.WctTriples
