import ShrincsGolfCandidate.Match.Machine.SignAll

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 100000 in
theorem sign_cyc_lim : 6_000_000 + SIGN_CYC SG_K SG_P SG_B + 24 + 1 < CYCLE_LIMIT := by decide +kernel

/-- The Hybrid-VM signer (`emuSignImage`) builds the sparse cache once and reuses it on each attempt (PR 898). -/
theorem sign_all : ProgOkP layout69 emuImages69 .sign := sign_all_of sign_cyc_lim

end ShrincsGolfCandidate.S2769.Machine
