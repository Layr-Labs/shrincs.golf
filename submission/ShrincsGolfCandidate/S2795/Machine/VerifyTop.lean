import ShrincsGolfCandidate.S2795.Machine.VerifyTopStart

/-! # Lane V0: the verify program -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Cycles besides the compressions: `unpack_sig`, `bgs_verify`, two tables, `ht_verify`, 1,500 for the digest routines and the main program, and 4,200 for the table decoder. -/
abbrev VF_OWN : Nat := 65000 + 30000 + 42000 + 110000 + 1500 + 4200
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 557800 := by decide

theorem verify_sim (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  VerifyTopP.simRun_haltOrFault (VerifyTopP.all_run (pk := pk) msg sig) (by decide) fun t ok c ⟨hd, h4⟩ _ => by
    rcases hd with ⟨h1, h2, h3⟩ | ⟨hok, hf⟩
    · left
      refine ⟨h1, h2, ?_, rfl, ?_⟩
      · cases ok <;> simp [h3]
      · simp only [VF_OWN]; omega
    · right
      subst hok
      exact ⟨hf, rfl, rfl, by simp only [VF_OWN]; omega⟩

end ShrincsGolfCandidate.S2795.Machine.Specs
