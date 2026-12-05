import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.SigPack
import ShrincsGolfCandidate.Bgs4.Machine.SignCompact
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# `S = 2,898 B` signer: signature assembly (`SignFinal.lean`)

`signCode[289..291)` (`0x1484..0x148c`): `call pack_sig; j compact`, and the compaction stub `signCode[1437..1448)`
(`0x2674..0x26a0`): move wire byte `2898` into the zero hole (signature bits `1178..1185`), then
`li t0, 1; li a0, 0; ecall` (halt with success). The transmitted signature is the first `2,898` bytes of the buffer.

1. `narrSigAt_mkParsedSig`: the `NARR` facts the signer leaves (forest nodes at `narrOfBgs k`, HT step-1 nodes at
   `8 + l`, `R` at `12`, HT other chains at `61 + j`, HT auth nodes at `144 + j`) give `NarrSigAt` of the assembled
   wire view `mkParsedSig r fts s1s oths auths ctrs`.
2. `encodable_of_signTryLoopMemo`: every successful (memoized) trial loop result is `Encodable` (no memo
   soundness needed: `evalWithAnswerFn_signTryLoopMemo_some'`).
3. `final_spec`: word `289` runs `pack_sig` (`SigPack.packSig_spec`), word `290` jumps to the compaction stub, which
   sets `t0 = 1`, `a0 = 0`; the machine stops at the `ecall` of word `1447` with
   `readBuffer t 80 2898 = PublicWire.compact (encodeSig p)`, in exactly `1 + 93,845 + 11` steps /
   `1 + 115,361 + 11` cycles.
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

/-! ### 2. Encodability of the honest signer's output -/

/-- A successful memoized trial loop returns an accepted trial (for EVERY memo, sound or not): `R_j`, its forest
    nodes, and a successful `signHtLoop` run on the forest's root children. -/
theorem evalWithAnswerFn_signTryLoopMemo_some' (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    ∀ fuel i m k res, evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i m k) = some res →
      ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsg (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
        evalWithAnswerFn h (signHtLoop skSeed D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro i m k res heq; simp [signTryLoopMemo] at heq
  | succ fuel ih =>
    intro i m k res heq
    unfold signTryLoopMemo at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) with
    | none => rw [hd] at heq; exact ih (i + 1) m k res heq
    | some gd =>
      rw [hd] at heq
      dsimp only at heq
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs] at heq; exact ih (i + 1) m k res heq
      · rw [if_neg hs, evalWithAnswerFn_bind] at heq
        generalize hF : evalWithAnswerFn h (bgsSignFtsM skSeed gd) = F at heq
        rcases F with ⟨children, fts⟩
        dsimp only at heq
        rw [evalWithAnswerFn_bind] at heq
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed D_LAYERS gd.pos.toNat children [] [] [] []) with
        | inl l =>
          rw [hht] at heq
          dsimp only at heq
          split_ifs at heq with hkc
          · simp [evalWithAnswerFn_pure] at heq
          · exact ih (i + 1) _ (k + 1) res heq
        | inr r' =>
          rw [hht] at heq
          simp only [evalWithAnswerFn_pure, Option.some.injEq] at heq
          subst heq
          refine ⟨i, gd, rfl, hd, by rw [hF], ?_⟩
          rw [← signHtLoopE_map, evalWithAnswerFn_map, hF]
          dsimp only
          rw [hht]
          rfl

/-- **Encodability.** For every oracle `h`, every memo `m` and every fuel / start index, a successful memoized trial
    loop result assembles (`mkParsedSig`) into an encodable wire view (counters reduced below `htWireRadix`, every
    FRAC node in its class range), so `pack_sig` applies to it. -/
theorem encodable_of_signTryLoopMemo (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (fuel i : Nat) (m : MemoPR) (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i m k) = some (r, fts, (s1s, oths, auths, ctrs))) :
    Encodable (mkParsedSig r fts s1s oths auths ctrs) := by
  obtain ⟨j, gd, _, _, hfts, hht⟩ := evalWithAnswerFn_signTryLoopMemo_some' h skSeed r0 msg fuel i m k _ heq
  dsimp only at hfts hht
  have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd
  obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, _⟩ :=
    signHtLoop_spec h skSeed _ rfl D_LAYERS gd.pos.toNat (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1
      [] [] [] [] _ le_rfl (lt_of_lt_of_eq gd.inRange (by decide)) (by simp [D_LAYERS])
      (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase]) (by simp [D_LAYERS]) hht
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact Nat.mod_lt _ (htWireRadix_pos _)
  · show InStep1 (if k.val < 8 then fts.getD (bgsLayerSigBase k.val + 6) 0 else s1s.getD (k.val - 8) 0)
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    split_ifs with hk8
    · rw [hfts]
      exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
  · show InChain (if k.val < 48 then fts.getD (bgsLayerSigBase (k.val / 6) + k.val % 6) 0
      else oths.getD (k.val - 48) 0)
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    split_ifs with hk48
    · rw [hfts]
      exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
  · show InMerkle (if k.val < 3 then fts.getD (56 + k.val) 0 else auths.getD (k.val - 3) 0)
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    split_ifs with hk3
    · rw [hfts]
      exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
    · exact hRa (fun i hi => absurd hi (by simp)) _ (by omega)

/-! ### 3. Words `289..290` and the compaction stub (words `1437..1447`) -/

shrincs_block fSymJmp := symRun {} (sb 290 1) 0x1000#64 4
shrincs_block fSymCmp := symRun {} (sb 1436 10) 0x1000#64 14
shrincs_block fSymHalt := symRun {} (sb 291 1) 0x1000#64 4

theorem fIndepJmp : allPcIndep (sb 290 1) = true := rfl
theorem fIndepCmp : allPcIndep (sb 1436 10) = true := rfl
theorem fIndepHalt : allPcIndep (sb 291 1) = true := rfl
theorem fMemNilJmp : fSymJmp.res.st.mem = [] := rfl
theorem fMemNilHalt : fSymHalt.res.st.mem = [] := rfl

theorem codeAt_f289 : CodeAt signImage 0x1484#64 (sb 289 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f290 : CodeAt signImage 0x1488#64 (sb 290 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fCmp : CodeAt signImage 0x2670#64 (sb 1436 10) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f291 : CodeAt signImage 0x148c#64 (sb 291 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fHalt : CodeAt signImage 0x1490#64 (sb 292 1) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem spOK_SEL_BASE : SpOK SIGN_SEL_BASE := ⟨by decide, by decide, by decide⟩

def FINAL_STEPS : Nat := 1 + PS_STEPS + 12
def FINAL_CYCLES : Nat := 1 + PS_CYCLES + 12

/-- **The jump at word `290`, the compaction stub and the shared halt** (`12` steps, any memory): the machine reaches the halting
    `ecall` (word `292`, reached via `j 0x148c` and `li a0, 0` at word `291`) with `t0 = 1`, `a0 = 0`; only the dword at `224` changes, by or-ing in bits `16..23` of
    the dword at `2976` (wire byte `2898`) at bits `26..33`. -/
theorem compact_steps (t1 : MachineState) (hpc : t1.pc = 0x1488#64) :
    ∃ t, Steps signImage t1 12 12 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getMem 224#64 = t1.getMem 224#64 ||| (((t1.getMem 2976#64 >>> 8) &&& 32767#64) <<< 19) ∧
      ∀ a : Word, a ≠ 224#64 → t.getMem a = t1.getMem a := by
  have hstJ := symRun_reloc fSymJmp fIndepJmp codeAt_f290 t1 hpc trivial
  set tj := fSymJmp.res.st.toState t1 (fSymJmp.res.pc.eval t1 + (0x1488#64 - 0x1000#64)) with htj
  have hmJ : ∀ a, tj.getMem a = t1.getMem a := SymState.memEq_of_nil fMemNilJmp t1 _
  have hpcJ : tj.pc = 0x2670#64 := by simp only [tj, SymState.toState_pc, fSymJmp.res, E.eval]; decide
  have hstC := symRun_reloc fSymCmp fIndepCmp codeAt_fCmp tj hpcJ trivial
  set tc := fSymCmp.res.st.toState tj (fSymCmp.res.pc.eval tj + (0x2670#64 - 0x1000#64)) with htc
  have hpcC : tc.pc = 0x148c#64 := by simp only [tc, SymState.toState_pc, fSymCmp.res, E.eval]; decide
  have hstH := symRun_reloc fSymHalt fIndepHalt codeAt_f291 tc hpcC trivial
  set t := fSymHalt.res.st.toState tc (fSymHalt.res.pc.eval tc + (0x148c#64 - 0x1000#64)) with ht_def
  have hmH : ∀ a, t.getMem a = tc.getMem a := SymState.memEq_of_nil fMemNilHalt tc _
  have h5C : tc.getReg .x5 = 1#64 := by simp [tc, fSymCmp.res, RegFile.get, E.eval]
  have sh49 : (49#64 : Word).toNat % 64 = 49 := rfl
  have sh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have sh30 : (30#64 : Word).toNat % 64 = 30 := rfl
  refine ⟨t, Steps.of_eq ((hstJ.trans hstC).trans hstH) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_fHalt 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymHalt.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymHalt.res, RegFile.get, E.eval, h5C]
  · simp [t, fSymHalt.res, RegFile.get, E.eval]
  · rw [hmH]
    have hb : ∀ x : Word, ((x >>> 8) <<< 49) >>> 30 = ((x >>> 8) &&& 32767#64) <<< 19 := by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;>
        simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    simp only [tc, SymState.toState_getMem, fSymCmp.res, memEval, Addr.eval, E.eval, BinOp.eval, UnOp.eval,
      LoadKind.fromWord, sh49, sh8, sh30, ↓reduceIte, hmJ, hb]
  · intro a ha
    rw [hmH]
    simp only [tc, SymState.toState_getMem, fSymCmp.res, memEval, Addr.eval, E.eval, ha, ↓reduceIte, hmJ]

/-- **Signature assembly.** From word `289` (`call pack_sig`) with the `181` wire nodes of an encodable `p` in
    `NARR`, its counters at `CTRS`, `HT_PARAMS` initialised and `sp = SIGN_SEL_BASE`, the signer reaches the halting
    `ecall` (word `1447`) with `t0 = 1`, `a0 = 0` and the `2,898` transmitted signature bytes
    `PublicWire.compact (encodeSig p)` at `SIG = 80`, in exactly `1 + 93,845 + 11` steps / `1 + 115,361 + 11`
    cycles. -/
theorem final_spec (s : MachineState) (hpc : s.pc = 0x1484#64) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAt s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig p) := by
  -- 1. `call pack_sig`
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x1488#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1488#64).setPC AutoLayout.SG_PC_pack_sig with hs1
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
  have hpc1' : t1.pc = 0x1488#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 3. the jump and the compaction stub
  obtain ⟨t, hst2, hf, h5, h10, h224, hoth⟩ := compact_steps t1 hpc1'
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10,
    SignCompact.readBuffer_compact t1 t (encodeSig p) (PublicScheme.encodeSig_normalized hp) hbuf1 h224 hoth⟩

/-- `final_spec` for the honest signer's assembled wire view: the `NARR` layout facts, the (reduced) counters and a
    successful memoized trial loop give
    `readBuffer t 80 2898 = PublicWire.compact (encodeSig (mkParsedSig r fts s1s oths auths ctrs))` at the halting
    `ecall`. -/
theorem final_spec_mk (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (fuel i : Nat) (m : MemoPR)
    (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg fuel i m k) = some (r, fts, (s1s, oths, auths, ctrs)))
    (s : MachineState) (hpc : s.pc = 0x1484#64)
    (hR : NarrAt s 12 (r.setWidth 129))
    (hfts : ∀ k < 59, NarrAt s (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt s (8 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt s (61 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAt s (144 + j) (auths.getD j 0))
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) =
      BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (mkParsedSig r fts s1s oths auths ctrs)) :=
  final_spec s hpc _ (encodable_of_signTryLoopMemo h skSeed r0 msg fuel i m k heq)
    (narrSigAt_mkParsedSig hR hfts hs1 hoth hauth) hctrs ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
