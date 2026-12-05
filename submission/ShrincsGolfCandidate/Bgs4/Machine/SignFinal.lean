import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.SigPack
import ShrincsGolfCandidate.Bgs4.Machine.SignCompact

/-!
# `S = 2,899 B` signer: signature assembly (`SignFinal.lean`)

`signCode[289..293)` (`0x1484..0x1494`): `call pack_sig; li t0, 1; li a0, 0; ecall` (halt with success).

1. `narrSigAt_mkParsedSig`: the `NARR` facts the signer leaves (forest nodes at `narrOfBgs k`, HT step-1 nodes at
   `8 + l`, `R` at `12`, HT other chains at `61 + j`, HT auth nodes at `144 + j`) give `NarrSigAt` of the assembled
   wire view `mkParsedSig r fts s1s oths auths ctrs`.
2. `encodable_of_signTryLoopMemo`: every successful (memoized) trial loop result is `Encodable` (no memo
   soundness needed: `evalWithAnswerFn_signTryLoopMemo_some'`).
3. `final_spec`: words `289..291` run `pack_sig` (`SigPack.packSig_spec`) and set `t0 = 1`, `a0 = 0`; the machine
   stops at the `ecall` of word `292` with `readBuffer t 80 S_BYTES = encodeSig (gcStripSig p)` (gate carry: slot `39`
   goes out as `auth[3][8] >> 16`), in exactly
   `1 + 93,845 + 2` steps / `1 + 115,361 + 2` cycles.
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
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SignCompact
open ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SigPack
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. `NARR` ↔ the assembled wire view -/

/-- The signer's `NARR` layout is the wire layout of `mkParsedSig`: leaf guards `0..7` (= `fts[7(7-s)+6]`),
    HT step-1 `8..11`, `R` at `12`, BGS edges `13..60` (= `fts[7(7-s)+j]`), HT other chains `61..140`, forest auth
    `141..143` (= `fts[56..58]`), HT auth `144..180`. -/
private theorem narrAtSign_of_lt144 {t : MachineState} {i : Nat} {w : Node} (hi : i < 144) (h : NarrAt t i w) :
    NarrAtSign t i w := by
  unfold NarrAtSign
  have hnc : narrCarryLayer i = none := by
    unfold narrCarryLayer
    by_cases h141 : i < 141
    · rw [if_pos h141]
    · rw [if_neg h141]; have : i - 141 = 0 ∨ i - 141 = 1 ∨ i - 141 = 2 := by omega
      rcases this with h0 | h0 | h0 <;> simp [h0, merkleCarryLayer]
  rw [hnc]; exact h

theorem narrSigAt_mkParsedSig {t : MachineState} {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hR : NarrAt t 12 (r.setWidth 129))
    (hfts : ∀ k < 59, NarrAt t (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt t (61 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAtSign t (144 + j) (auths.getD j 0)) :
    NarrSigAtSign t (mkParsedSig r fts s1s oths auths ctrs) := by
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
    rw [hv]; exact narrAtSign_of_lt144 (by omega) h
  by_cases h12 : i < 12
  · -- HT step-1 node of layer `i - 8`
    have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = s1s.getD (i - 8) 0 := by
      unfold narrNodeOf
      rw [dif_pos h12]
      show (if i < 8 then fts.getD (bgsLayerSigBase i + 6) 0 else s1s.getD (i - 8) 0) = _
      rw [if_neg h8]
    have h := hs1 (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at h
    rw [hv]; exact narrAtSign_of_lt144 (by omega) h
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
    rw [hv]; exact narrAtSign_of_lt144 (by omega) h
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
    rw [hv]; exact narrAtSign_of_lt144 (by omega) h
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
    rw [hv]; exact narrAtSign_of_lt144 (by omega) h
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
theorem evalWithAnswerFn_signTryLoopMemo_some' (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message) :
    ∀ fuel i m k res, evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) = some res →
      ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgT tbl (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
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
    cases hd : decodeHMsgT tbl (h (wireHMsg (rAt r0 i) msg)) with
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
        cases hht : evalWithAnswerFn h (signHtLoopEG skSeed tbl D_LAYERS gd.pos.toNat children [] [] [] []) with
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
          rw [← evalWithAnswerFn_signHtLoopEG_gd h skSeed tbl htbl gd, hht]
          rfl

/-- **Encodability.** For every oracle `h`, every memo `m` and every fuel / start index, a successful memoized trial
    loop result assembles (`mkParsedSig`) into an encodable wire view (counters below `htMaxCtr`, every FRAC node in
    its class range), so `pack_sig` applies to it. -/
theorem encodable_of_signTryLoopMemo (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256)
    (htbl : TopCanon h skSeed tbl) (r0 : RVal) (msg : Message)
    (fuel i : Nat) (m : MemoPR) (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) =
      some (r, fts, (s1s, oths, auths, ctrs))) :
    EncodableFull (mkParsedSig r fts s1s oths auths ctrs) := by
  obtain ⟨j, gd, _, _, hfts, hht⟩ := evalWithAnswerFn_signTryLoopMemo_some' h skSeed tbl htbl r0 msg fuel i m k _ heq
  dsimp only at hfts hht
  have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd
  obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, _⟩ :=
    signHtLoop_spec h skSeed _ rfl D_LAYERS gd.pos.toNat (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1
      [] [] [] [] _ le_rfl (lt_of_lt_of_eq gd.inRange (by decide)) (by simp [D_LAYERS])
      (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase]) (by simp [D_LAYERS]) hht
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact Nat.mod_lt _ (htWireRadix_pos l.val)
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
  · show InMerkleSlotFull k.val (if k.val < 3 then fts.getD (56 + k.val) 0 else auths.getD (k.val - 3) 0)
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    split_ifs with hk3
    · have hcl : merkleCarryLayer k.val = none := by
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases this with h0 | h0 | h0 <;> simp [h0, merkleCarryLayer]
      unfold InMerkleSlotFull; rw [hcl, hfts]
      exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
    · have := hRa (fun i hi => absurd hi (by simp)) (k.val - 3) (by omega)
      rwa [show 3 + (k.val - 3) = k.val by omega] at this

/-! ### 3. Words `289..290` + `SG_PC_compact`: `call pack_sig; j compact; ...; ecall` -/

def fCompCode : List (BitVec 32) := (signStubs.drop 22).take 5
shrincs_block fSymJ    := symRun {} (sb 290 1) 0x1000#64 4
shrincs_block fSymComp := symRun {} fCompCode 0x1000#64 8

theorem fIndepJ : allPcIndep (sb 290 1) = true := rfl
theorem fIndepComp : allPcIndep fCompCode = true := rfl
theorem fMemNilJ : fSymJ.res.st.mem = [] := rfl

theorem codeAt_f289 : CodeAt signImage 0x1484#64 (sb 289 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f290 : CodeAt signImage 0x1488#64 (sb 290 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fComp : CodeAt signImage SG_PC_compact fCompCode :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 22 5 (by decide)
theorem codeAt_fEcall : CodeAt signImage 0x29fc#64 ((signStubs.drop 27).take 1) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 27 1 (by decide)

theorem spOK_SIGN_SEL_BASE : SpOK SIGN_SEL_BASE := ⟨by decide, by decide, by decide⟩

def COMPACT_STEPS : Nat := 6
def COMPACT_CYCLES : Nat := 6

theorem compact_steps (t1 : MachineState) (hpc : t1.pc = 0x1488#64) :
    ∃ t, Steps signImage t1 COMPACT_STEPS COMPACT_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      t.getByte 227#64 = t1.getByte 2969#64 ∧
      (∀ j < PUB_BYTES, j ≠ 147 →
        t.getByte (BitVec.ofNat 64 (80 + j)) = t1.getByte (BitVec.ofNat 64 (80 + j))) := by
  have hj := symRun_reloc fSymJ fIndepJ codeAt_f290 t1 hpc trivial
  set t2 := fSymJ.res.st.toState t1 (fSymJ.res.pc.eval t1 + (0x1488#64 - 0x1000#64)) with ht2_def
  have hpc2 : t2.pc = SG_PC_compact := by
    simp only [ht2_def, SymState.toState_pc, fSymJ.res, E.eval, SG_PC_compact]; decide
  have hm2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil fMemNilJ t1 _
  have hst := symRun_reloc fSymComp fIndepComp codeAt_fComp t2 hpc2 trivial
  set t := fSymComp.res.st.toState t2 (fSymComp.res.pc.eval t2 + (SG_PC_compact - 0x1000#64)) with ht_def
  have htrunc : ((extractByte (t1.getMem 2968#64) 1).zeroExtend 64).truncate 8 =
      extractByte (t1.getMem 2968#64) 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hmem : ∀ a : Word, t.getMem a =
      if a = 224#64 then replaceByte (t1.getMem 224#64) 3 (extractByte (t1.getMem 2968#64) 1)
      else t1.getMem a := by
    intro a
    simp only [ht_def, SymState.toState_getMem, fSymComp.res, memEval, Addr.eval, E.eval, UnOp.eval, BinOp.eval,
      hm2]
    split_ifs with h
    · exact congrArg (replaceByte (t1.getMem 224#64) 3) htrunc
    · rfl
  have hgb := getByte_replaceByte_single t1 t 224#64 3 (by decide)
    (extractByte (t1.getMem 2968#64) 1) (by decide) (by decide) hmem
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_fEcall 0 _ rfl _
        (by simp only [ht_def, SymState.toState_pc, fSymComp.res, E.eval, SG_PC_compact]; decide),
      decode_ecall]
  · simp [ht_def, fSymComp.res, RegFile.get, E.eval]
  · simp [ht_def, fSymComp.res, RegFile.get, E.eval]
  · rw [hgb 227#64, if_pos (by decide)]; rfl
  · intro j hjP hne147
    rw [hgb, if_neg]
    intro heq
    have hval := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by unfold PUB_BYTES at hjP; omega)] at hval
    have h227 : ((224#64 : Word) + BitVec.ofNat 64 3).toNat = 227 := by decide
    omega

def FINAL_STEPS : Nat := 1 + PS_STEPS + COMPACT_STEPS
def FINAL_CYCLES : Nat := 1 + PS_CYCLES + COMPACT_CYCLES

/-- **Signature assembly + byte-147 compaction.** From word `289` (`call pack_sig`) with the `181` wire nodes
    of an encodable `p` in `NARR`, its counters at `CTRS`, `HT_PARAMS` initialised and `sp = SIGN_SEL_BASE`, the
    signer reaches the halting `ecall` at `0x29fc` with `t0 = 1`, `a0 = 0` and the `2,889` transmitted
    signature bytes `PublicWire.compact (encodeSig p)` at `SIG = 80`. -/
theorem final_spec (s : MachineState) (hpc : s.pc = 0x1484#64) (p : ParsedSig) (hp : EncodableFull p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig p)) := by
  -- 1. `call pack_sig`
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x1488#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f289 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1488#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SIGN_SEL_BASE
  have hnarr1 : NarrSigAtSign s1 p := fun i hi => by
    have hi' := hnarr i hi
    unfold NarrAtSign at hi' ⊢
    cases hc : narrCarryLayer i with
    | none =>
      rw [hc] at hi'
      obtain ⟨e0, e8, e16⟩ := hi'
      exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
    | some l =>
      rw [hc] at hi'
      obtain ⟨a0, him, hst, e0, e8, e16⟩ := hi'
      exact ⟨a0, him, hst, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  -- 2. `pack_sig`
  obtain ⟨t1, hst1, hpc1, hbuf1, -, -⟩ := packSig_spec_gc s1 rfl p hp hnarr1 hctrs1 ht1 hsp1 (hz.of_getMem hm1)
  have hpc1' : t1.pc = 0x1488#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 3. `j SG_PC_compact; lbu; sb; li t0, 1; li a0, 0`
  obtain ⟨t, hst2, hf, h5, h10, h227, hoth⟩ := compact_steps t1 hpc1'
  refine ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10,
    readBuffer_compact t1 t (encodeSig (gcStripSig p)) hbuf1 h227 hoth⟩

/-- `final_spec` for the honest signer's assembled wire view: the `NARR` layout facts, the counters and a successful
    memoized trial loop give `readBuffer t 80 S_BYTES = encodeSig (gcStripSig (mkParsedSig ..))` at the
    halting `ecall`. -/
theorem final_spec_mk (h : Hash) (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (htbl : TopCanon h skSeed tbl)
    (r0 : RVal) (msg : Message) (fuel i : Nat) (m : MemoPR)
    (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed tbl r0 msg fuel i m k) = some (r, fts, (s1s, oths, auths, ctrs)))
    (s : MachineState) (hpc : s.pc = 0x1484#64)
    (hR : NarrAt s 12 (r.setWidth 129))
    (hfts : ∀ k < 59, NarrAt s (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt s (8 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt s (61 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAtSign s (144 + j) (auths.getD j 0))
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0 % htWireRadix l.val))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) (hz : PackScratchZero s) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (gcStripSig (mkParsedSig r fts s1s oths auths ctrs))) :=
  final_spec s hpc _ (encodable_of_signTryLoopMemo h skSeed tbl htbl r0 msg fuel i m k heq)
    (narrSigAt_mkParsedSig hR hfts hs1 hoth hauth) hctrs ht hsp hz

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
