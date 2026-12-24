set_option debug.skipKernelTC true
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
namespace ShrincsGolfCandidate.KeyW.Security

/-- One unconditional top-tree construction. -/
abbrev Q_KEYGEN : Nat := 380688
/-- Key generation and the first signing query. -/
abbrev Q_MIN : Nat := 2 * Q_KEYGEN

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (Q_KEYGEN Q_MIN)
end ShrincsGolfCandidate.S2769.Security
