import ShrincsGolfCandidate.Bgs4.Machine.SigPack
import ShrincsGolfCandidate.Bgs4.Machine.SignCompact
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# `S = 2,873 B` (`W10-2873`) signer: signature assembly (`SignFinal.lean`)

`signCode[364..368)` (`0x15b0..0x15bc`): `call pack_sig; li t0, 1; li a0, 0; ecall`.
For `W10-2873`, `pack_sig` writes all `2,873` signature bytes directly to `SIG = 80` (`PublicWire.compact` is the
identity with no post-pack compaction stub).

1. `narrSigAt_mkParsedSig`: the `NARR` facts the signer leaves (forest nodes at `narrOfBgs k`, HT step-1 nodes at
   `9 + l`, `R` at `13`, HT other chains at `59 + j`, HT auth nodes at `143 + j` with `NarrAtSign`) give
   `NarrSigAtSign` of the assembled wire view `mkParsedSig r fts s1s oths auths ctrs`.
2. `encodable_of_signTryLoopMemo`: every successful (memoized) trial loop result is `Encodable`.
3. `final_spec`: word `364` runs `pack_sig` (`SigPack.packSig_spec`), words `365..366` set `t0 = 1`, `a0 = 0`, and
   the machine halts at the `ecall` of word `367` (`0x15bc`) with `readBuffer t 80 2873 = PublicWire.compact (encodeSig p)`,
   in exactly `1 + 94,974 + 2` steps / `1 + 115,824 + 2` cycles.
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

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. `NARR` ↔ the assembled wire view -/

private theorem narrAtSign_of_lt143 {t : MachineState} {i : Nat} {w : Node} (hi : i < 143) (h : NarrAt t i w) :
    NarrAtSign t i w := by
  unfold NarrAtSign
  have hnc : narrCarryLayer i = none := by
    unfold narrCarryLayer
    by_cases h139 : i < 139
    · rw [if_pos h139]
    · rw [if_neg h139]
      have : i - 139 = 0 ∨ i - 139 = 1 ∨ i - 139 = 2 ∨ i - 139 = 3 := by omega
      rcases this with h0 | h0 | h0 | h0 <;> simp [h0, merkleCarryLayer]
  rw [hnc, if_neg (by omega)]; exact h

/-- The signer's `NARR` layout is the wire layout of `mkParsedSig`: leaf guards `0..8` (= `fts[6(8-s)+5]`),
    HT step-1 `9..12`, `R` at `13`, BGS edges `14..58` (= `fts[6(8-s)+j]`), HT other chains `59..138`, forest auth
    `139..142` (= `fts[54..57]`), HT auth `143..179` (`NarrAtSign`). -/
theorem narrSigAt_mkParsedSig {t : MachineState} {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (hR : NarrAt t 13 (r.setWidth 129))
    (hfts : ∀ k < 58, NarrAt t (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt t (9 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt t (59 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAtSign t (143 + j) (auths.getD j 0)) :
    NarrSigAtSign t (mkParsedSig r fts s1s oths auths ctrs) := by
  intro i hi
  unfold N_NARR at hi
  by_cases h9 : i < 9
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (6 * (8 - i) + 5) 0 := by
      unfold narrNodeOf
      rw [dif_pos (by omega)]
      show (if i < 9 then fts.getD (bgsLayerSigBase i + 5) 0 else s1s.getD (i - 9) 0) = _
      rw [if_pos h9]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    have e : narrOfBgs (6 * (8 - i) + 5) = i := by
      unfold narrOfBgs narrLeafGuard
      rw [if_pos (by omega), if_neg (by omega)]
      omega
    have h := hfts (6 * (8 - i) + 5) (by omega)
    rw [e] at h
    rw [hv]; exact narrAtSign_of_lt143 (by omega) h
  by_cases h13 : i < 13
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = s1s.getD (i - 9) 0 := by
      unfold narrNodeOf
      rw [dif_pos h13]
      show (if i < 9 then fts.getD (bgsLayerSigBase i + 5) 0 else s1s.getD (i - 9) 0) = _
      rw [if_neg h9]
    have h := hs1 (i - 9) (by omega)
    rw [show 9 + (i - 9) = i by omega] at h
    rw [hv]; exact narrAtSign_of_lt143 (by omega) h
  by_cases hR13 : i = 13
  · subst hR13
    unfold narrNodeOf
    rw [dif_neg (by decide), if_pos rfl]
    exact narrAtSign_of_lt143 (by decide) hR
  by_cases h59 : i < 59
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i =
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
    rw [hv]; exact narrAtSign_of_lt143 (by omega) h
  by_cases h139 : i < 139
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = oths.getD (i - 59) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_pos h139]
      show (if i - 14 < 45 then fts.getD (bgsLayerSigBase ((i - 14) / 5) + (i - 14) % 5) 0
        else oths.getD (i - 14 - 45) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD oths n 0) (by omega)
    have h := hoth (i - 59) (by omega)
    rw [show 59 + (i - 59) = i by omega] at h
    rw [hv]; exact narrAtSign_of_lt143 (by omega) h
  by_cases h143 : i < 143
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = fts.getD (54 + (i - 139)) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h139, dif_pos (by omega)]
      show (if i - 139 < 4 then fts.getD (54 + (i - 139)) 0 else auths.getD (i - 139 - 4) 0) = _
      rw [if_pos (by omega)]
    have e : narrOfBgs (54 + (i - 139)) = i := by
      unfold narrOfBgs narrForestAuth
      rw [if_neg (by omega)]
      omega
    have h := hfts (54 + (i - 139)) (by omega)
    rw [e] at h
    rw [hv]; exact narrAtSign_of_lt143 h143 h
  · have hv : narrNodeOf (mkParsedSig r fts s1s oths auths ctrs) i = auths.getD (i - 143) 0 := by
      unfold narrNodeOf
      rw [dif_neg (by omega), if_neg (by omega), dif_neg h139, dif_pos (by omega)]
      show (if i - 139 < 4 then fts.getD (54 + (i - 139)) 0 else auths.getD (i - 139 - 4) 0) = _
      rw [if_neg (by omega)]
      exact congrArg (fun n => List.getD auths n 0) (by omega)
    have h := hauth (i - 143) (by omega)
    rw [show 143 + (i - 143) = i by omega] at h
    rw [hv]; exact h

/-! ### 2. Encodability of the honest signer's output -/

/-- A successful memoized trial loop returns an accepted trial (for EVERY memo, sound or not): `R_j`, its forest
    nodes, and a successful `signHtLoop` run on the forest's root children. -/
theorem evalWithAnswerFn_signTryLoopMemo_some' (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) :
    ∀ fuel i m k res, evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) = some res →
      ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
        evalWithAnswerFn h (signHtLoop skSeed l3Cache D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro i m k res heq; simp [signTryLoopMemo] at heq
  | succ fuel ih =>
    intro i m k res heq
    unfold signTryLoopMemo at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 i) msg)) with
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
        cases hht : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat children [] [] [] []) with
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
    loop result assembles (`mkParsedSig`) into an encodable wire view (counters below `htMaxCtr`, every FRAC node in
    its class range), so `pack_sig` applies to it. -/
theorem encodable_of_signTryLoopMemo (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed))
    (fuel i : Nat) (m : MemoPR) (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) = some (r, fts, (s1s, oths, auths, ctrs))) :
    Encodable (mkParsedSig r fts s1s oths auths ctrs) := by
  obtain ⟨j, gd, _, _, hfts, hht⟩ := evalWithAnswerFn_signTryLoopMemo_some' h skSeed r0 msg l3Cache fuel i m k _ heq
  dsimp only at hfts hht
  have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd
  obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, _, _⟩ :=
    signHtLoop_spec h skSeed l3Cache hl3 _ rfl D_LAYERS gd.pos.toNat (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1
      [] [] [] [] _ le_rfl (lt_of_lt_of_eq gd.inRange (by decide)) (by simp [D_LAYERS])
      (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase]) (by simp [D_LAYERS]) hht
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact hRc (fun i hi => absurd hi (by simp)) l.val l.isLt
  · show InStep1 (if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0)
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    split_ifs with hk9
    · rw [hfts]
      exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
  · show InChain (if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0
      else oths.getD (k.val - 45) 0)
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    split_ifs with hk45
    · rw [hfts]
      exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
  · show InMerkleSlot k.val (if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0)
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    split_ifs with hk4
    · have hcl : merkleCarryLayer k.val = none := by
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
        rcases this with h0 | h0 | h0 | h0 <;> simp [h0, merkleCarryLayer]
      unfold InMerkleSlot; rw [hcl, if_neg (by unfold HMSG_CARRY_SLOT; omega), hfts]
      exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
    · have := hRa (fun i hi => absurd hi (by simp)) (k.val - 4) (by omega)
      rwa [show 4 + (k.val - 4) = k.val by omega] at this

/-! ### 3. Words `364..367` (`call pack_sig; li t0, 1; li a0, 0; ecall`) -/

def sfSlice (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block fSymHalt := symRun {} (sfSlice 365 2) 0x1000#64 6

theorem fIndepHalt : allPcIndep (sfSlice 365 2) = true := rfl
theorem fMemNilHalt : fSymHalt.res.st.mem = [] := rfl

theorem codeAt_f364 : CodeAt signImage 0x15b0#64 (sfSlice 364 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_f365 : CodeAt signImage 0x15b4#64 (sfSlice 365 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem codeAt_fHalt : CodeAt signImage 0x15bc#64 (sfSlice 367 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem spOK_SEL_BASE : SpOK SEL_BASE := ⟨by decide, by decide, by decide⟩

def FINAL_STEPS : Nat := 1 + PS_STEPS + 2
def FINAL_CYCLES : Nat := 1 + PS_CYCLES + 2

/-- Words `365..367` (`2` steps, preserving memory): set `t0 = 1`, `a0 = 0`, and halt at word `367`. -/
theorem halt_steps (t1 : MachineState) (hpc : t1.pc = 0x15b4#64) :
    ∃ t, Steps signImage t1 2 2 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      ∀ a : Word, t.getMem a = t1.getMem a := by
  have hst := symRun_reloc fSymHalt fIndepHalt codeAt_f365 t1 hpc trivial
  set t := fSymHalt.res.st.toState t1 (fSymHalt.res.pc.eval t1 + (0x15b4#64 - 0x1000#64)) with ht_def
  refine ⟨t, hst, ?_, ?_, ?_, SymState.memEq_of_nil fMemNilHalt t1 _⟩
  · rw [CodeAt.fetch_at codeAt_fHalt 0 _ rfl _ (by simp only [t, SymState.toState_pc, fSymHalt.res, E.eval]; decide),
      decode_ecall]
  · simp [t, fSymHalt.res, RegFile.get, E.eval]
  · simp [t, fSymHalt.res, RegFile.get, E.eval]

/-- **Signature assembly.** From word `364` (`call pack_sig` at `0x15b0`) with the `180` wire nodes of an encodable
    `p` in `NARR` (`NarrSigAtSign`), its counters at `CTRS`, `HT_PARAMS` initialised and `sp = SEL_BASE`, the signer
    reaches the halting `ecall` (word `367`, `0x15bc`) with `t0 = 1`, `a0 = 0` and the `2,873` transmitted signature
    bytes `PublicWire.compact (encodeSig p)` at `SIG = 80`, in exactly `1 + 94,974 + 2` steps / `1 + 115,824 + 2`
    cycles. -/
theorem final_spec (s : MachineState) (hpc : s.pc = 0x15b0#64) (p : ParsedSig) (hp : Encodable p)
    (hnarr : NarrSigAtSign s p) (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig p) := by
  have hj : Steps signImage s 1 1 ((s.setReg .x1 0x15b4#64).setPC AutoLayout.SG_PC_pack_sig) :=
    Steps.of_jal_ra_code codeAt_f364 0 _ _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x15b4#64).setPC AutoLayout.SG_PC_pack_sig with hs1
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    simp only [s1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp1 : SpOK (s1.getReg .x2) := by
    have e : s1.getReg .x2 = s.getReg .x2 := by
      simp only [s1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide)
    rw [e, hsp]; exact spOK_SEL_BASE
  have hnarr1 : NarrSigAtSign s1 p := fun i hi => by
    have hi' := hnarr i hi
    unfold NarrAtSign at hi' ⊢
    cases hc : narrCarryLayer i with
    | none =>
      rw [hc] at hi'
      by_cases h179 : i = 179
      · rw [if_pos h179] at hi' ⊢
        obtain ⟨a38, him, hst, e0, e8, e16⟩ := hi'
        exact ⟨a38, him, hst, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
      · rw [if_neg h179] at hi' ⊢
        obtain ⟨e0, e8, e16⟩ := hi'
        exact ⟨(hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
    | some l =>
      rw [hc] at hi'
      obtain ⟨a0, him, hst, e0, e8, e16⟩ := hi'
      exact ⟨a0, him, hst, (hm1 _).trans e0, (hm1 _).trans e8, (hm1 _).trans e16⟩
  have hctrs1 : ∀ l : Fin D_LAYERS, s1.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l) := fun l =>
    (hm1 _).trans (hctrs l)
  have ht1 : HtParamsTableAt s1 := htParams_of_getMem ht (fun a _ _ => hm1 a)
  obtain ⟨t1, hst1, hpc1, hbuf1, -, -⟩ := packSig_spec s1 rfl p hp hnarr1 hctrs1 ht1 hsp1
  have hpc1' : t1.pc = 0x15b4#64 := by
    rw [hpc1]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  obtain ⟨t, hst2, hf, h5, h10, hmem⟩ := halt_steps t1 hpc1'
  exact ⟨t, Steps.of_eq (hj.trans (hst1.trans hst2)) rfl rfl, hf, h5, h10,
    SignCompact.readBuffer_compact t1 t (encodeSig p) (PublicScheme.encodeSig_normalized hp) hbuf1 hmem⟩

/-- `final_spec` for the honest signer's assembled wire view: the `NARR` layout facts, the counters and a successful
    memoized trial loop give
    `readBuffer t 80 2873 = PublicWire.compact (encodeSig (mkParsedSig r fts s1s oths auths ctrs))` at the halting
    `ecall`. -/
theorem final_spec_mk (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed))
    (fuel i : Nat) (m : MemoPR)
    (k : Nat) {r : RVal} {fts s1s oths auths : List Node} {ctrs : List Nat}
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) = some (r, fts, (s1s, oths, auths, ctrs)))
    (s : MachineState) (hpc : s.pc = 0x15b0#64)
    (hR : NarrAt s 13 (r.setWidth 129))
    (hfts : ∀ k < 58, NarrAt s (narrOfBgs k) (fts.getD k 0))
    (hs1 : ∀ l < 4, NarrAt s (9 + l) (s1s.getD l 0))
    (hoth : ∀ j < 80, NarrAt s (59 + j) (oths.getD j 0))
    (hauth : ∀ j < 37, NarrAtSign s (143 + j) (auths.getD j 0))
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (ctrs.getD l.val 0))
    (ht : HtParamsTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s FINAL_STEPS FINAL_CYCLES t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 80 PUB_BYTES = PublicWire.compact (encodeSig (mkParsedSig r fts s1s oths auths ctrs)) :=
  final_spec s hpc _ (encodable_of_signTryLoopMemo h skSeed r0 msg l3Cache hl3 fuel i m k heq)
    (narrSigAt_mkParsedSig hR hfts hs1 hoth hauth) hctrs ht hsp

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
