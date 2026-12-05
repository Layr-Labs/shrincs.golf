import ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
import ShrincsGolfCandidate.Bgs4.Machine.SigPack

/-!
# `S = 2,889 B` signer: signature assembly (`SignFinal.lean`)

`signCode[324..328)` (`0x1510..0x1520`): `call pack_sig; li t0, 1; li a0, 0; ecall` (halt with success).

1. `narrSigAt_mkParsedSig`: the `NARR` facts the signer leaves (forest nodes at `narrOfBgs k`, HT step-1 nodes at
   `8 + l`, `R` at `12`, HT other chains at `61 + j`, HT auth nodes at `144 + j`) give `NarrSigAt` of the assembled
   full view `mkParsedSig r fts s1s oths auths ctrs`.
2. `final_spec`: words `324..326` run `pack_sig` (`SigPack.packSig_spec`: carried division, swap, encode) and set
   `t0 = 1`, `a0 = 0`; the machine stops at the `ecall` of word `327` with
   `readBuffer t 80 2889 = encodeSig (carryCompress p)` for every `EncodableFull p`, in exactly
   `1 + PS_STEPS + 2` steps / `1 + PS_CYCLES + 2` cycles.
-/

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

/-- The signer's `NARR` layout is the wire layout of `mkParsedSig`: leaf guards `0..7` (= `fts[7(7-s)+6]`),
    HT step-1 `8..11`, `R` at `12`, BGS edges `13..60` (= `fts[7(7-s)+j]`), HT other chains `61..140`, forest auth
    `141..143` (= `fts[56..58]`), HT auth `144..180`. -/
theorem narrSigAt_mkParsedSig {t : MachineState} {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hR : NarrAt t 12 (r.setWidth 129))
    (hfts : ∀ k < 59, NarrAt t (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt t (61 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAt t (144 + j) (auths.getD j 0)) :
    NarrSigAt t (mkParsedSig r fts s1s oths auths ctrs) := by
  intro i hi
  unfold N_NARR at hi
  by_cases h8 : i < 8
  · -- leaf guard of layer `s = i`: logical forest node `7 (7 - i) + 6`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (7 * (7 - i) + 6) 0 := by
      unfold narrNodeOf
      rw [dif_pos (by omega)]
      show (if i < 8 then fts.getD (bgsLayerSigBase i + 6) 0 else s1s.getD (i - 8) 0) = _
      rw [if_pos h8]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    have e : narrOfBgs (7 * (7 - i) + 6) = i := by
      unfold narrOfBgs narrLeafGuard
      rw [if_pos (by omega), if_neg (by omega)]
      omega
    have h := hfts (7 * (7 - i) + 6) (by omega)
    rw [e] at h
    rw [hv]; exact h
  by_cases h12 : i < 12
  · -- HT step-1 node of layer `i - 8`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = s1s.getD (i - 8) 0 := by
      unfold narrNodeOf
      rw [dif_pos h12]
      show (if i < 8 then fts.getD (bgsLayerSigBase i + 6) 0 else s1s.getD (i - 8) 0) = _
      rw [if_neg h8]
    have h := hs1 (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at h
    rw [hv]; exact h
  by_cases hR12 : i = 12
  · subst hR12
    unfold narrNodeOf
    rw [dif_neg (by decide), if_pos rfl]
    exact hR
  by_cases h61 : i < 61
  · -- BGS edge `j = (i - 13) % 6` of layer `s = (i - 13) / 6`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i =
        fts.getD (7 * (7 - (i - 13) / 6) + (i - 13) % 6) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      show (if i - 13 < 48 then fts.getD (bgsLayerSigBase ((i - 13) / 6) + (i - 13) % 6) 0
        else oths.getD (i - 13 - 48) 0) = _
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    have e : narrOfBgs (7 * (7 - (i - 13) / 6) + (i - 13) % 6) = i := by
      unfold narrOfBgs narrEdge
      rw [if_pos (by omega), if_pos (by omega)]
      omega
    have h := hfts (7 * (7 - (i - 13) / 6) + (i - 13) % 6) (by omega)
    rw [e] at h
    rw [hv]; exact h
  by_cases h141 : i < 141
  · -- HT other chain `i - 61`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = oths.getD (i - 61) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_pos h141]
      show (if i - 13 < 48 then fts.getD (bgsLayerSigBase ((i - 13) / 6) + (i - 13) % 6) 0
        else oths.getD (i - 13 - 48) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD oths n 0) (by omega)
    have h := hoth (i - 61) (by omega)
    rw [show 61 + (i - 61) = i by omega] at h
    rw [hv]; exact h
  by_cases h144 : i < 144
  · -- forest auth node `i - 141` = logical forest node `56 + (i - 141)`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (56 + (i - 141)) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h141, dif_pos (by omega)]
      show (if i - 141 < 3 then fts.getD (56 + (i - 141)) 0 else auths.getD (i - 141 - 3) 0) = _
      rw [if_pos (by omega)]
    have e : narrOfBgs (56 + (i - 141)) = i := by
      unfold narrOfBgs narrForestAuth
      rw [if_neg (by omega)]
      omega
    have h := hfts (56 + (i - 141)) (by omega)
    rw [e] at h
    rw [hv]; exact h
  · -- HT auth node `i - 144`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = auths.getD (i - 144) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h141, dif_pos (by omega)]
      show (if i - 141 < 3 then fts.getD (56 + (i - 141)) 0 else auths.getD (i - 141 - 3) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD auths n 0) (by omega)
    have h := hauth (i - 144) (by omega)
    rw [show 144 + (i - 144) = i by omega] at h
    rw [hv]; exact h

/-! ### 2. Words `324..327`: `call pack_sig; li t0, 1; li a0, 0; ecall` -/

shrincs_block fSymRet := symRun {} (sb 325 2) 0x1000#64 6

theorem fIndepRet : allPcIndep (sb 325 2) = true := rfl
theorem fMemNilRet : fSymRet.res.st.mem = [] := rfl

theorem codeAt_f324 : CodeAt signImage 0x1510#64 (sb 324 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f325 : CodeAt signImage 0x1514#64 (sb 325 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f327 : CodeAt signImage 0x151c#64 (sb 327 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem spOK_WOTS_DP_BASE : SpOK ShrincsGolfCandidate.Bgs4.Machine.Images.WOTS_DP_BASE :=
  ⟨by decide, by decide, by decide⟩

def FINAL_STEPS : Nat := 1 + PS_STEPS + 2
def FINAL_CYCLES : Nat := 1 + PS_CYCLES + 2

/-- **Signature assembly.** From word `324` (`call pack_sig`) with the `181` nodes of a full (`EncodableFull`) `p`
    in `NARR`, its counters at `CTRS`, `HT_PARAMS` initialised and `sp = WOTS_DP_BASE`, the signer reaches the halting
    `ecall` (word `327`) with `t0 = 1`, `a0 = 0` and the `2,889` signature bytes `encodeSig (carryCompress p)` at
    `SIG = 80`, in exactly `FINAL_STEPS` steps / `FINAL_CYCLES` cycles. -/
theorem final_spec (s : MachineState) (hpc : s.pc = 0x1510#64) (p : ParsedSig) (hp : EncodableFull p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = ShrincsGolfCandidate.Bgs4.Machine.Images.WOTS_DP_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 80 S_BYTES = encodeSig (carryCompress p) := by
  -- 1. `call pack_sig`
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x1514#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f324 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1514#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_WOTS_DP_BASE
  have hnarr1 : NarrSigAt s1 p := fun i hi => by
    obtain ⟨e0, e8, e16⟩ := hnarr i hi
    exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  -- 2. `pack_sig`
  obtain ⟨t1, hst1, hpc1, hbuf1, -, -⟩ := packSig_spec s1 rfl p hp hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x1514#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 3. `li t0, 1; li a0, 0`
  have hst2 := symRun_reloc fSymRet fIndepRet codeAt_f325 t1 hpc1' trivial
  set t := fSymRet.res.st.toState t1 (fSymRet.res.pc.eval t1 + (0x1514#64 - 0x1000#64)) with ht_def
  have hm2 : ∀ a, t.getMem a = t1.getMem a := SymState.memEq_of_nil fMemNilRet t1 _
  refine ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_f327 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymRet.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymRet.res, RegFile.get, E.eval]
  · simp [t, fSymRet.res, RegFile.get, E.eval]
  · rw [← hbuf1]
    exact readBuffer_eq_of_getByte t t1 80 S_BYTES (fun j _ => by unfold MachineState.getByte; rw [hm2])

/-- `final_spec` for the honest signer's assembled full view: the `NARR` layout facts and the counters give
    `readBuffer t 80 2889 = encodeSig (carryCompress (mkParsedSig r fts s1s oths auths ctrs))` at the halting
    `ecall` (`EncodableFull` of the assembled view is supplied by the caller). -/
theorem final_spec_mk {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hp : EncodableFull (mkParsedSig r fts s1s oths auths ctrs))
    (s : MachineState) (hpc : s.pc = 0x1510#64)
    (hR : NarrAt s 12 (r.setWidth 129))
    (hfts : ∀ k < 59, NarrAt s (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt s (8 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt s (61 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAt s (144 + j) (auths.getD j 0))
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = ShrincsGolfCandidate.Bgs4.Machine.Images.WOTS_DP_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 S_BYTES = encodeSig (carryCompress (mkParsedSig r fts s1s oths auths ctrs)) :=
  final_spec s hpc _ hp (narrSigAt_mkParsedSig hR hfts hs1 hoth hauth) hctrs ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
