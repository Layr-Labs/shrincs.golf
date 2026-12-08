import ShrincsGolfCandidate.S2795.Machine.FtsSign
import ShrincsGolfCandidate.S2795.Machine.HtSign
import ShrincsGolfCandidate.S2795.Machine.Pack
import ShrincsGolfCandidate.S2795.Machine.SignTopEnd

/-! # Lane S0: the sign program -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Worst case: 2^26 trials of at most 260 cycles with their hash call, 26 attempts (`bgs_sign`, `ht_sign` and 2,000 cycles), and once the top tree,
two tables, the salt, two divisions, `pack_sig` and the data decoder. -/
abbrev SG_TRY : Nat := 130 * 1000000 + 90000000 + 130 * 7600000 + 500000000 + 2000
abbrev SG_ONCE : Nat := 130 * 1000000 + 60000000 + 42000 + 80000 + 9000
theorem sg_sum : 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE < CYCLE_LIMIT := by decide

theorem sign_sim (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg))) (signIdeal sk msg) := by
  refine (SgTop.main_run sk msg).halt (by decide) ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · have h1 : SgTop.MAIN_CYC (SgTop.LOOP_CYC M_FTS 0) + 1 ≤ 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE := by decide
    exact lt_of_le_of_lt ((Nat.succ_le_succ hc).trans h1) sg_sum

end ShrincsGolfCandidate.S2795.Machine.Specs
