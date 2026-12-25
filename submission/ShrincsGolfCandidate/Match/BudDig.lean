-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Infra
set_option debug.skipKernelTC true

/-!
# Digest answers (`BudDig.lean`)

Every digest and carry has `slot * HMSG_MULT` hash answers: `S2769.card_decodeHMsg` of `SkelCodec.lean` (the weighted decoder of 2,760), under the old name.
-/

namespace ShrincsGolfCandidate.S2769.Bud

/-- Every digest and carry has `slot * HMSG_MULT` answers. -/
theorem card_decodeHMsg (g : GoodDigest) {t : Nat} (ht : t < HMSG_T) :
    (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some (g, t)).card = g.pos.slot * HMSG_MULT := S2769.card_decodeHMsg g ht

end ShrincsGolfCandidate.S2769.Bud
