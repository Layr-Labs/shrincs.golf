-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
namespace ShrincsGolfCandidate.KeyW.Security

/-- One unconditional top-tree construction. -/
abbrev Q_KEYGEN : Nat := 380688
/-- Key generation and the first signing query. -/
abbrev Q_MIN : Nat := 2 * Q_KEYGEN

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (Q_KEYGEN Q_MIN)
end ShrincsGolfCandidate.S2769.Security
