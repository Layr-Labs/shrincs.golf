import ShrincsGolfCandidate.Bgs4.Machine.SignProofG
import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Machine.GcTableProof

/-!
# Gate-carry signer on the base tree (`S = 2,880 B`): the closed sign refinement up to pack (`SignProofGC.lean`)

`SignProofG.sign_execSim_fuel` closed with the concrete phase specs of this package:
* `GcTableProof.tableBuild_spec` : `GcTable.TableBuildHyp skSeed TTAB_STEPS TTAB_CYCLES` (the `ttab` stub at sign
  word `30` builds the top table, `topTableM`);
* `htSpecHypG` (from `SignHt.ht_specG`) : `SignTrial.HtSpecHyp sk msg HT_STEPS_G HT_CYCLES_G` (the hypertree phase
  with the layer-`3` table reads, `signHtLoopEG`).

The only remaining hypothesis is the pack + halt phase `FinalGenG out E FK FC` (`SignFinal.finalGenG`). The budget closes by
`decide` for every pack phase of at most `10^7` steps / cycles (`sign_steps_lt`, `sign_cycles_lt`); the pack
phase (`SignFinal.FINAL_STEPS` / `FINAL_CYCLES`) is far below that.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProofGC

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial
open ShrincsGolfCandidate.Bgs4.Machine.SignProof

theorem keep_outside_htMem (a : Word) (h : KeepRegion a) : ∀ rng ∈ SignHt.htMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [SignHt.htMem, SignHt.narrRng, SEL_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold KeepRegion at h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- The hypertree hypothesis of the gc trial loop, discharged by `SignHt.ht_specG`. -/
theorem htSpecHypG (sk : SecretKey) (msg : Message) : HtSpecHyp sk msg SignHt.HT_STEPS_G SignHt.HT_CYCLES_G := by
  intro s pos cur tbl hpc hstat htbl htp hpos hch
  refine (SignHt.ht_specG sk msg tbl pos cur hpos s hpc hstat htbl htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => hmem a (keep_outside_htMem a ha), hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [SignHt.ctrs_cell l]; exact hctr l hl⟩⟩

/-- **Gate-carry sign refinement up to pack.** For every pack phase `FinalGenG out E FK FC` and every machine fuel
    `F ≥ SIGN_STEPS TTAB_STEPS HT_STEPS_G FK + 1`, the sign image lockstep-simulates `signIdealResG sk msg`
    (`PRF_msg`; `topTableM`; the gc trial loop with acceptance `decodeHMsgT tbl`). -/
theorem sign_execSim_gc (sk : SecretKey) (msg : Message) (out : ParsedSig → Bytes PUB_BYTES) (E : ParsedSig → Prop)
    (FK FC : Nat) (hFin : FinalGenG out E FK FC) (F : Nat)
    (hF : SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G FK + 1 ≤ F) :
    ExecSim (SignRelG out E (SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G FC))
      (Riscv.execute signImage F (initialState submission .sign (sk, msg))) (signIdealResG sk msg) :=
  sign_execSim_fuel sk msg out E _ _ _ _ FK FC (GcTableProof.tableBuild_spec (skSeedOf sk)) (htSpecHypG sk msg) hFin F hF

/-! ### SIGN-CAP: the gate-carry budget fits `CYCLE_LIMIT = 2^36` -/

theorem sign_steps_ref : SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G 10000000 + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_ref : SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G 10000000 < CYCLE_LIMIT := by decide

theorem sign_steps_lt {FK : Nat} (hFK : FK ≤ 10000000) :
    SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G FK + 1 ≤ CYCLE_LIMIT :=
  le_trans (Nat.add_le_add_right (sign_steps_mono le_rfl le_rfl hFK) 1) sign_steps_ref

theorem sign_cycles_lt {FC : Nat} (hFC : FC ≤ 10000000) :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G FC < CYCLE_LIMIT :=
  lt_of_le_of_lt (sign_cycles_mono le_rfl le_rfl hFC) sign_cycles_ref

end ShrincsGolfCandidate.Bgs4.Machine.SignProofGC
