import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

theorem kro_len : kroBytes.length = 768 := by decide +kernel
theorem kro_row : ∀ i < 16, bytesToWordLE ((kroBytes.drop (8 * i)).take 8) = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, bytesToWordLE ((kroBytes.drop (8 * (16 + i))).take 8) = msWords.getD (240 + i) 0 := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine
