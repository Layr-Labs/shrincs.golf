import ShrincsGolfCandidate.Match.Machine.VerifyTopStart
import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.S2795.Transfer
import ShrincsGolfCandidate.Match.Machine.ImgSign

section E1VerifyTop

/-! # Lane V0: the verify program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Cycles besides the compressions: boot (`13,232`) + `unpack_sig` (`47,243`) + digest & `path_slots` + DP tables + `bgs_verify` (`30,600`) + `ht_verify` (`105,200`) + compare (`11`) + halt (`1`). -/
abbrev VF_OWN : Nat := 255212
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * (VERIFY_COMPS + 2) + VF_OWN ≤ 551200 := by decide

theorem verify_sim (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  VerifyTopP.finish (VerifyTopP.all_run (pk := pk) UN HT pathSlots_spec msg sig) (by decide) fun t ok c ⟨hd, h4⟩ _ => by
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
    · refine .inl ⟨h1, h2, ?_, rfl, ?_⟩
      · cases ok <;> simp [h3]
      · simp only [VF_OWN]; omega
    · exact .inr ⟨h1, rfl, rfl, by simp only [VF_OWN]; omega⟩

/-- Machine simulation with all three subroutine proofs supplied. -/
theorem verify_sim_complete (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim unpack_spec htVerify_iface msg pk sig

end ShrincsGolfCandidate.S2769.Machine

end E1VerifyTop

section E1VerifyDone

/-!
# The verify program in any submission of this layout, if `ht_verify` is correct (`HtSpec`)

For all images with `image .verify = verifyImage`. `VerifyOk.lean` puts in the proof of `HtSpec`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- The verify program: exit code, compressions and cycles. -/
theorem verify_run (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim unpack_spec HT msg pk sig

variable {image : Program → Image}

theorem verify_start (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

/-- The run, for every hash. -/
theorem verify_eval (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.cycles ≤ 551400 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_start hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_run HT msg pk sig).eval h
  have hk := Bud.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (compBlocks_map h _ _).symm, (hc.trans ((verify_run HT msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)

/-- Output, compressions, calls and termination. -/
theorem verify_ok_of (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval HT hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

/-- 551,400 = 200 * 2,757. -/
theorem verify_cycles_of (HT : HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 :=
  fun h (msg, pk, sig) => (verify_eval HT hv h msg pk sig).2.2.2

end ShrincsGolfCandidate.S2769.Machine

end E1VerifyDone

section E1VerifyOk

/-!
# The verify program in any submission of this layout

`verify_ok` and `verify_cycles` for all images with `image .verify = verifyImage`. The statement of `verify_ok` unfolds to `ProgOk .verify`
(`SkelSolution.lean`) and to `ProgOkS S layout69 image .verify` (`TopP.lean`), because the ideal verifier does not depend on the tree search.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Program → Image}

/-- Output, compressions, calls and termination. -/
theorem verify_ok (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT :=
  verify_ok_of htVerify_iface hv h input

/-- Every direct run of the submitted verifier, including rejection paths. -/
theorem verify_compressions (h : Hash) (input : Input submission69.sizes .verify) :
    (evalWithAnswerFn h (submission69.run .verify input)).compressions ≤ 2260 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact (verify_ok (image := images69) rfl h (msg, pk, sig)).2.1.trans_le
    ((ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map h (fun ok : Bool => if ok then some () else none)
      (verifyIdeal pk msg sig)).trans_le (Bud.compBlocks_verifyIdeal_le h pk msg sig))

/-- All direct runs also meet the cycle target of the 2,756-byte row. -/
theorem verify_cycles_shared (hv : image .verify = verifyImage) :
    (sub69 layout69 image).VerificationCycles 551200 := by
  suffices bound : ∀ (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig),
      (evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))).cycles ≤ 551200 from
    fun h (msg, pk, sig) => bound h msg pk sig
  intro h msg pk sig
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_start hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at hy
  refine hy.le.trans ?_
  have hc := (verify_run htVerify_iface msg pk sig).eval h
  exact hc.2.2.trans ((Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Bud.compBlocks_verifyIdeal_le h pk msg sig)) _).trans vf_sum)

/-- 551,400 = 200 * 2,757. -/
theorem verify_cycles (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 := verify_cycles_of htVerify_iface hv

end ShrincsGolfCandidate.S2769.Machine

end E1VerifyOk
