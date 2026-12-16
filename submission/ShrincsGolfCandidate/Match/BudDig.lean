-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Infra

/-!
# Digest answers (`BudDig.lean`)

Every digest and carry has `slot * HMSG_MULT` hash answers: `S2769.card_decodeHMsg` of `SkelCodec.lean` (the weighted decoder of 2,760), under the old name.
-/

namespace ShrincsGolfCandidate.S2769.Bud

/-- Every digest and carry has `slot * HMSG_MULT` answers. -/
theorem card_decodeHMsg (g : GoodDigest) {t : Nat} (ht : t < HMSG_T) :
    (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some (g, t)).card = g.pos.slot * HMSG_MULT := S2769.card_decodeHMsg g ht

end ShrincsGolfCandidate.S2769.Bud
