import ShrincsGolfCandidate.Match.Machine.SignBodyRun

namespace ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.HtS
open ShrincsGolfCandidate.S2769.Machine.SgVm

private theorem readBuffer_of_safe_eq {g h : MachineState}
    (hm : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a)
    (addr n : Nat) (hhi : addr + n + 8 ≤ VM_LO) :
    readBuffer h addr n = readBuffer g addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  unfold MachineState.getByte
  have hsf : SafeWord (alignToDword (BitVec.ofNat 64 (addr + i))) := Or.inl (by
    unfold alignToDword
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]
    have hle : (addr + i) &&& (~~~7#64 : Word).toNat ≤ addr + i := Nat.and_le_left
    omega)
  rw [hm _ hsf]

/-- The step bound of the whole hybrid run (boot `6,000,000` steps included). -/
abbrev SIGN_STEPS (K P B : Nat) : Nat :=
  600000 + SgTop.MAIN_STEPS SPARSE_CYC_HYB (SgTop.LOOP_STEPS (SgTop.ATT_S K P B) M_FTS 0)
/-- The cycle bound of the whole hybrid run, without the boot. -/
abbrev SIGN_CYC (K P B : Nat) : Nat :=
  600000 + SgTop.MAIN_CYC (130 * SPARSE_BL_HYB + SPARSE_CYC_HYB) (SgTop.LOOP_CYC (SgTop.ATT_C K B) P M_FTS 0)

/-- Submission images with Hybrid VM v2.5d `emuSignImage` (`11,821 B`). -/
def emuImages69 : Program → Image
  | .keygen => images69 .keygen
  | .sign   => SgVm.emuSignImage
  | .verify => images69 .verify

/-- Submission bundle using Hybrid VM v2.5d `emuSignImage`. -/
def emuSubmission69 : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := emuImages69 }

theorem emu_admission69 : emuSubmission69.Admission := by decide +kernel

/-- **The Hybrid-VM sign program (`emuSignImage`)**, for every hash. -/
theorem emu_sign_sim (HT : SparseTreeSpecHyb) {K P B : Nat} (HS : SparseHtSignSpecHyb K P B)
    (hsteps : 6_000_000 + SIGN_STEPS K P B + 25 ≤ CYCLE_LIMIT) (hcyc : 6_000_000 + SIGN_CYC K P B + 24 + 1 < CYCLE_LIMIT) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg)) (signIdealS searchP (againU fullUP) sk msg) := by
  have hnat : natSgInit sk msg = initialState submission69 .sign (sk, msg) := by
    simp only [natSgInit, initialState, submission69, images69, inputBuffers, layout69, List.foldl]
  obtain ⟨hpc, h2, h8, hsd, hpr, hms, hleb, hz⟩ := SgTop.sign_init sk msg
  rw [← hnat] at hpc h2 h8 hsd hpr hms hleb hz
  obtain ⟨u, kb, cb, hkb, hcb, hboot, up, u2, u15, hro, htb, hmt, umem⟩ := SgTop.boot_run_cold _ hpc h2 h8 hleb
    (fun a h1 h2 => hz a (by omega) (by omega))
  have hbody := SgTop.body_run_hyb HT (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 {})
    (fun t3 r0 x h => SgTop.loop_run HS M_FTS 0 0 {} x (Nat.zero_add _) (by decide) h)
    up u2 u15
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩
    ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
    (fun i hi => (umem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi))
    hro htb hmt
    (fun a h1 h2 => (umem a (by unfold RO_R0 at h2; omega)).trans (hz a h1 (by unfold RO_R0 at h2; omega)))
  have hfull : HybRun (natSgInit sk msg) (signIdealS searchP (againU fullUP) sk msg)
      (600000 + SgTop.MAIN_STEPS SPARSE_CYC_HYB (SgTop.LOOP_STEPS (SgTop.ATT_S K P B) M_FTS 0))
      (fun t o c => SgTop.DoneHyb t o ∧ c.cycles ≤
        600000 + SgTop.MAIN_CYC (130 * SPARSE_BL_HYB + SPARSE_CYC_HYB) (SgTop.LOOP_CYC (SgTop.ATT_C K B) P M_FTS 0)) :=
    FtsSignP.hsrun hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _ c0 _ hc0c _ _
      exact ⟨hd, by clear * - hkb hc0c hcost; simp only [ExecCost.add]; omega⟩))
      (Nat.add_le_add_right (by omega) _)
  refine hfull.halt_from_init hsteps ?_
  rintro t o c ⟨⟨hf, hcold, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, hcold, h5, fun h_ec k_boot ke hk_boot hke hmem_ec _ _ => ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · intro sig hsig
    rw [readBuffer_of_safe_eq hmem_ec 80 S_BYTES (by unfold S_BYTES VM_LO; decide)]
    exact ho sig hsig
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hk_boot hc') hke) 1) hcyc

/-- `Open.sign` (`SkelSolution.lean`) for Hybrid VM `emuSignImage`. -/
theorem emu_sign_ok (HT : SparseTreeSpecHyb) {K P B : Nat} (HS : SparseHtSignSpecHyb K P B)
    (hsteps : 6_000_000 + SIGN_STEPS K P B + 25 ≤ CYCLE_LIMIT) (hcyc : 6_000_000 + SIGN_CYC K P B + 24 + 1 < CYCLE_LIMIT) :
    ProgOkP layout69 emuImages69 .sign := by
  rintro h ⟨sk, msg⟩
  have hinit : initialState emuSubmission69 .sign (sk, msg) = SgVm.emuSgInit sk msg := by
    simp only [initialState, SgVm.emuSgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have S := emu_sign_sim HT HS hsteps hcyc sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output emuSubmission69 .sign (sk, msg) h
  have hb := eval_run_compressions emuSubmission69 .sign (sk, msg) h
  have hy := eval_run_cycles emuSubmission69 .sign (sk, msg) h
  have hc := hashCalls_run emuSubmission69 .sign (sk, msg) h
  rw [hinit] at ho hb hy hc
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
