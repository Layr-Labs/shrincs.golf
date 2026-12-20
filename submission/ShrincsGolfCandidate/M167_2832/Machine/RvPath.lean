-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.M167_2832.Machine.Rv

/-!
# Checked symbolic paths through fixed-size loops

Unlike a single basic block, this executor follows branches when their next
PC is a literal symbolic expression. Unknown branches fail rather than being
assumed. The soundness result still requires every generated memory obligation.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

end ShrincsGolfCandidate.M167_2832.Machine.Rv

