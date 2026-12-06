import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.SigPack
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-! # Canonical signing output and return to the machine halt (gate carry: `encodeSig (gcStripSig p)`, `2,880 B`) -/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignFinal

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigPack
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. `NARR` ↔ the assembled wire view -/

/-- The signer stores the assembled wire view in the signature workspace. -/
theorem narrSigAt_mkParsedSig {t : MachineState} {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hR : NarrAt t 13 (r.setWidth 129))
    (hfts : ∀ k < 58, NarrAt t (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt t (9 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt t (59 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAt t (143 + j) (auths.getD j 0)) :
    NarrSigAt t (mkParsedSig r fts s1s oths auths ctrs) := by
  intro i hi
  unfold N_NARR at hi
  by_cases h8 : i < 9
  · -- leaf guard of layer `s = i`: logical forest node `6 (8 - i) + 5`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (6 * (8 - i) + 5) 0 := by
      unfold narrNodeOf
      rw [dif_pos (by omega)]
      show (if i < 9 then fts.getD (bgsLayerSigBase i + 5) 0 else s1s.getD (i - 9) 0) = _
      rw [if_pos h8]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    have e : narrOfBgs (6 * (8 - i) + 5) = i := by
      unfold narrOfBgs narrLeafGuard
      rw [if_pos (by omega), if_neg (by omega)]
      omega
    have h := hfts (6 * (8 - i) + 5) (by omega)
    rw [e] at h
    rw [hv]; exact h
  by_cases h12 : i < 13
  · -- HT step-1 node of layer `i - 9`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = s1s.getD (i - 9) 0 := by
      unfold narrNodeOf
      rw [dif_pos h12]
      show (if i < 9 then fts.getD (bgsLayerSigBase i + 5) 0 else s1s.getD (i - 9) 0) = _
      rw [if_neg h8]
    have h := hs1 (i - 9) (by omega)
    rw [show 9 + (i - 9) = i by omega] at h
    rw [hv]; exact h
  by_cases hR12 : i = 13
  · subst hR12
    unfold narrNodeOf
    rw [dif_neg (by decide), if_pos rfl]
    exact hR
  by_cases h61 : i < 59
  · -- BGS edge `j = (i - 14) % 5` of layer `s = (i - 14) / 5`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i =
        fts.getD (6 * (8 - (i - 14) / 5) + (i - 14) % 5) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      show (if i - 14 < 45 then fts.getD (bgsLayerSigBase ((i - 14) / 5) + (i - 14) % 5) 0
        else oths.getD (i - 14 - 45) 0) = _
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    have e : narrOfBgs (6 * (8 - (i - 14) / 5) + (i - 14) % 5) = i := by
      unfold narrOfBgs narrEdge
      rw [if_pos (by omega), if_pos (by omega)]
      omega
    have h := hfts (6 * (8 - (i - 14) / 5) + (i - 14) % 5) (by omega)
    rw [e] at h
    rw [hv]; exact h
  by_cases h141 : i < 139
  · -- HT other chain `i - 59`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = oths.getD (i - 59) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_pos h141]
      show (if i - 14 < 45 then fts.getD (bgsLayerSigBase ((i - 14) / 5) + (i - 14) % 5) 0
        else oths.getD (i - 14 - 45) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD oths n 0) (by omega)
    have h := hoth (i - 59) (by omega)
    rw [show 59 + (i - 59) = i by omega] at h
    rw [hv]; exact h
  by_cases h144 : i < 143
  · -- forest auth node `i - 139` = logical forest node `54 + (i - 139)`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (54 + (i - 139)) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h141, dif_pos (by omega)]
      show (if i - 139 < 4 then fts.getD (54 + (i - 139)) 0 else auths.getD (i - 139 - 4) 0) = _
      rw [if_pos (by omega)]
    have e : narrOfBgs (54 + (i - 139)) = i := by
      unfold narrOfBgs narrForestAuth
      rw [if_neg (by omega)]
      omega
    have h := hfts (54 + (i - 139)) (by omega)
    rw [e] at h
    rw [hv]; exact h
  · -- HT auth node `i - 143`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = auths.getD (i - 143) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h141, dif_pos (by omega)]
      show (if i - 139 < 4 then fts.getD (54 + (i - 139)) 0 else auths.getD (i - 139 - 4) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD auths n 0) (by omega)
    have h := hauth (i - 143) (by omega)
    rw [show 143 + (i - 143) = i by omega] at h
    rw [hv]; exact h

/-! ### 2. Encodability of the honest signer's output

Gate carry: the signer's full view `mkParsedSig …` is `EncodableFull` (every Merkle slot a full node); the per-oracle
fact for the gc trial loop (`signTryLoopMemo skSeed tbl …`) is proved in `SignProof`, and the
pack phase takes it as the precondition `EncodableFull` (see `SignFinal.finalGenG`). -/

/-! ### Packing call and halt -/

shrincs_block finalHaltSetup := symRun {} (sb 297 2) 0x1000#64 4

theorem codeAt_f289 : CodeAt signImage 0x14a0#64 (sb 296 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem codeAt_haltSetup : CodeAt signImage 0x14a4#64 (sb 297 2) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem codeAt_finalHalt : CodeAt signImage 0x14ac#64 (sb 299 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem spOK_SEL_BASE : SpOK SEL_BASE := ⟨by decide, by decide, by decide⟩

def FINAL_STEPS : Nat := 1 + PS_STEPS + 2
def FINAL_CYCLES : Nat := 1 + PS_CYCLES + 2

theorem finalHalt_steps (s : MachineState) (hpc : s.pc = 0x14a4#64) :
    ∃ t, Steps signImage s 2 2 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have step := symRun_reloc finalHaltSetup rfl codeAt_haltSetup s hpc trivial
  let t := finalHaltSetup.res.st.toState s
    (finalHaltSetup.res.pc.eval s + (0x14a4#64 - 0x1000#64))
  have pc : t.pc = 0x14ac#64 := by
    simp only [t, SymState.toState_pc, finalHaltSetup.res, E.eval]
    decide
  refine ⟨t, step, ?_, ?_, ?_, SymState.memEq_of_nil rfl s _⟩
  · rw [CodeAt.fetch_at codeAt_finalHalt 0 _ rfl t (by rwa [BitVec.add_zero]), decode_ecall]
  · simp [t, finalHaltSetup.res, RegFile.get, E.eval]
  · simp [t, finalHaltSetup.res, RegFile.get, E.eval]

/-- Pack the canonical wire signature (gate carry: the wire view `gcStripSig p` of the full view `p` in `NARR`) and
    reach the HALT ecall. -/
theorem final_spec (s : MachineState) (hpc : s.pc = 0x14a0#64) (p : ParsedSig) (hp : EncodableFull p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig p)) := by
  -- 1. `call pack_sig`
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x14a4#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x14a4#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SEL_BASE
  have hnarr1 : NarrSigAt s1 p := fun i hi => by
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  -- 2. `pack_sig`
  obtain ⟨t1, hst1, hpc1, hbuf1, -, -⟩ := packSig_spec s1 rfl p hp hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x14a4#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- Prepare the successful halt.
  obtain ⟨t, hst2, hf, h5, h10, hm⟩ := finalHalt_steps t1 hpc1'
  have hbuf : readBuffer t 80 S_BYTES = readBuffer t1 80 S_BYTES := by
    unfold readBuffer MachineState.getByte
    simp only [hm]
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10,
    hbuf.trans hbuf1⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
