import ShrincsGolfCandidate.Match.Machine.VerifyTopCore
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.HtVer
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.S2795.Transfer
import ShrincsGolfCandidate.Match.Machine.ImgSign

section E1VerifyTopStart

/-! # The verify program, from its start to `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {pk : PublicKey}

theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 61) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 185036 182036 Done :=
  bgs_run_of_bgs bgsVerify_spec HT s hpc gd p top hf hp hsig hgd hb hsl hat z1 z2

theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 50) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 186747 183747 Done :=
  slots_run_of_bgs bgsVerify_spec HT PS s hpc gd p top hf hr hp hsig hgd hb z1 z2 t0 t1

theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 29) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 186777 183777 Done :=
  join_run_of_bgs bgsVerify_spec HT PS s hpc gd p carry hc hf hraw hp hsig hgd z1 z2 h8

theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 25) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 187454 184454 Done :=
  dig_run_of_bgs bgsVerify_spec HT PS s hpc p a hf hh hraw hp hsig z1 z2

theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 187477 184476 Done :=
  hash_run_of_bgs bgsVerify_spec HT PS s hpc p msg hf hmsg hraw hp hsig z1 z2

theorem all_run_of (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) (s : MachineState)
    (h1 : s.pc = 0x1000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : PkInMem s pk) (h4 : MsgInMem s msg)
    (h5 : readBuffer s 80 S_BYTES = sig) (h6 : VfTabsAt s) (h7 : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    Sim s (verifyIdeal pk msg sig) 245479 242478 Done :=
  run_from_state_of_bgs bgsVerify_spec UN HT PS msg sig s h1 h2 h3 h4 h5 h6 h7

theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 245479 242478 Done :=
  all_run_of_bgs bgsVerify_spec UN HT PS msg sig

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

end E1VerifyTopStart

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

theorem verify_sim (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim_of_bgs bgsVerify_spec UN HT msg pk sig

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
