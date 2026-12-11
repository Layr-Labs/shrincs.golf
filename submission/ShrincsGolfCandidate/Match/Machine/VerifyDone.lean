import ShrincsGolfCandidate.Match.Machine.VerifyTop
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SkelTop

/-!
S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790).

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
      r.cycles ≤ 551600 := by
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

/-- 551,800 = 200 * 2,759. -/
theorem verify_cycles_of (HT : HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551600 :=
  fun h (msg, pk, sig) => (verify_eval HT hv h msg pk sig).2.2.2

end ShrincsGolfCandidate.S2769.Machine
