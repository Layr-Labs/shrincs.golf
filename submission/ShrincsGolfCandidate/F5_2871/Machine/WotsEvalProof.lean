import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.F5_2871.Machine.WotsEvalRank
import ShrincsGolfCandidate.F5_2871.Machine.UnrankLBuild
import ShrincsGolfCandidate.F5_2871.Machine.UnrankL

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 5: `wots_eval_digest` (n2850: the rank path on every layer)
    ============================================================================ -/

/-- Decoded WOTS+C digits for layer `l` stored in `ADDR_WOTS_DIG[0..htL l - 1]`. -/
def WotsDigInMem (s : MachineState) (l : Fin 4) (lo hi : Word) : Prop :=
  ∀ c : Fin (htL l),
    s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) = BitVec.ofNat 64 (extractDigitC l lo hi c)

def wotsEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-! ============================================================================
    n2850: entry patch and `WOTS_EVAL_BLOCK` = `WOTS_RANK_CODE` (102 words) ++ `UNRANKL_CODE` (113 words)
    ============================================================================ -/

/-- The patched digest entry (`jal x0` into `WOTS_EVAL_BLOCK`) and the shared block (frozen_a1 §6). -/
def WotsEvalCodeAt (image : Image) (base : Word) : Prop :=
  ∃ (w : BitVec 32) (off : BitVec 21), CodeAt image base [w] ∧
    decodeInstruction w = some (.base (.JAL .x0 off)) ∧
    CodeAt image (base + signExtend21 off) WOTS_EVAL_BLOCK

-- n2850 images (msign c096dbe): SG entry 0x1550 → block 0x2b38 (+5608), VF entry 0x14e4 → block 0x240c (+3880).
theorem wotsEvalCodeAt_SG : WotsEvalCodeAt signImage 0x1550#64 := by
  refine ⟨SG_WOTS_EVAL_ENTRY_WORD, BitVec.ofNat 21 5608, codeAt_SG_wots_eval_entry, rfl, ?_⟩
  have h : (0x1550#64 : Word) + signExtend21 (BitVec.ofNat 21 5608) = 0x2b38#64 := by decide
  rw [h]; exact codeAt_SG_wots_eval_block

theorem wotsEvalCodeAt_VF : WotsEvalCodeAt verifyImage 0x14e4#64 := by
  refine ⟨VF_WOTS_EVAL_ENTRY_WORD, BitVec.ofNat 21 3880, codeAt_VF_wots_eval_entry, rfl, ?_⟩
  have h : (0x14e4#64 : Word) + signExtend21 (BitVec.ofNat 21 3880) = 0x240c#64 := by decide
  rw [h]; exact codeAt_VF_wots_eval_block

theorem wotsEvalBlock_sub {image : Image} {blk : Word} (h : CodeAt image blk WOTS_EVAL_BLOCK) :
    CodeAt image blk WotsRankCode.WOTS_RANK_CODE ∧
    CodeAt image (blk + BitVec.ofNat 64 (4 * 102)) UnrankLCode.UNRANKL_CODE := by
  refine ⟨?_, ?_⟩
  · have hs : CodeAt image blk (WOTS_EVAL_BLOCK.take 102) := by simpa using CodeAt.sub h 0 102 (by decide)
    rwa [show WOTS_EVAL_BLOCK.take 102 = WotsRankCode.WOTS_RANK_CODE by decide +kernel] at hs
  · have hs := CodeAt.sub h 102 113 (by decide)
    rwa [show (WOTS_EVAL_BLOCK.drop 102).take 113 = UnrankLCode.UNRANKL_CODE by decide +kernel] at hs

private theorem Steps.of_jal_x0' {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 ((s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some ((s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- Entry `jal x0`: 1 step to the rank path at block word 0 (n2850: no dispatch). -/
theorem wotsEval_entry {image : Image} {base : Word} (hcode : WotsEvalCodeAt image base)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ blk t, CodeAt image blk WOTS_EVAL_BLOCK ∧ Steps image s 1 1 t ∧ t.pc = blk ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨w, off, hw, hdec, hblk⟩ := hcode
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (by rw [hpc]; simp), hdec]
  refine ⟨base + signExtend21 off, _, hblk, Steps.of_jal_x0' hf, by change s.pc + signExtend21 off = _; rw [hpc], ?_, ?_⟩
  · intro r; rw [MachineState.getReg_setPC]
    by_cases hr : r = .x0
    · subst hr; rfl
    · exact MachineState.getReg_setReg_ne s .x0 r _ (Ne.symm hr)
  · intro a; rw [MachineState.getMem_setPC]; rfl

/-! ### n2850: the full `wots_eval_digest` (rank path on every layer), against an abstract `wots_unrank`
    contract `hunrS` (sec's `wotsUnrank_spec`) -/

private theorem rankT_eq_htT (l : Fin 4) : WotsEvalRank.rankT l = htT l := by
  fin_cases l <;> rfl

private theorem rankVal_eq (lo hi : Word) : WotsEvalRank.rankVal lo hi = rankV lo hi := rfl

theorem rankEvalClob_eq : WotsEvalRank.rankEvalClob = wotsEvalClob := rfl

theorem wotsEvalDigestGen_spec {image : Image} {base : Word}
    (hcode : WotsEvalCodeAt image base) (US UC : Nat)
    (hunrS : ∀ {ub : Word}, CodeAt image ub UnrankLCode.UNRANKL_CODE →
      ∀ (l : Fin 4) (r : Nat), r < layerCount l →
      ∀ (u : MachineState), u.pc = ub → ShrincsGolfCandidate.F5_2871.Machine.UnrankL.DpTablesAt u →
        u.getReg .x10 = BitVec.ofNat 64 l.val →
        u.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
        u.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
        ∃ st cyc t, st ≤ US ∧ cyc ≤ UC ∧ Steps image u st cyc t ∧
          t.pc = u.getReg .x1 &&& ~~~1#64 ∧
          (∀ c : Fin (htL l), t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) =
            BitVec.ofNat 64 (ShrincsGolfCandidate.F5_2871.UnrankL.unrankL l r c)) ∧
          RegsPreserved WotsEvalRank.rankUnrankClob u t ∧
          MemEqOutside [(0x1500, 0x15B0)] u t)
    (s : MachineState) (_hro : RodataAt s) (hpc : s.pc = base) (l : Fin 4)
    (hdp : ShrincsGolfCandidate.F5_2871.Machine.UnrankL.DpTablesAt s)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ 210 + (if acc = true then US else 0) ∧
      cyc ≤ 680 + (if acc = true then UC else 0) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t := by
  dsimp only
  obtain ⟨acc, hacc_def⟩ : ∃ acc, acc = (if checkTarget then wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target
      else wotsValidC l (merkleWords ans).1 (merkleWords ans).2) := ⟨_, rfl⟩
  rw [← hacc_def]
  obtain ⟨blk, s2, hblk, hst2, hs2_pc, hreg2, hmem2⟩ := wotsEval_entry hcode s hpc
  obtain ⟨hcRank, hcUnr⟩ := wotsEvalBlock_sub hblk
  have hm0' : s2.getMem ADDR_HOUT = ans.extractLsb' 0 64 := by rw [hmem2]; exact hm0
  have hm1' : s2.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := by rw [hmem2]; exact hm1
  have hm2' : s2.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := by rw [hmem2]; exact hm2
  have hm3' : s2.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 := by rw [hmem2]; exact hm3
  have ha0' : s2.getReg .x10 = BitVec.ofNat 64 l.val := by rw [hreg2, ha0]
  have ha1' : s2.getReg .x11 = if checkTarget then 1#64 else 0#64 := by rw [hreg2, ha1]
  have ha2' : s2.getReg .x12 = BitVec.ofNat 64 target := by rw [hreg2, ha2]
  have hpcRet : s2.getReg .x1 = s.getReg .x1 := hreg2 _
  obtain ⟨st, cyc, t, hst, hcyc, hsteps, htpc, ht10, ht11, hdig, hregT, hmemT⟩ :=
    WotsEvalRank.wotsEvalRank_spec hcRank ShrincsGolfCandidate.F5_2871.Machine.UnrankL.DpTablesAt
      (fun u v hm hu => hu.of_getMem_eq (fun a h1 _ => hm a (Or.inr (by
        rw [ShrincsGolfCandidate.F5_2871.Machine.UnrankL.ADDR_DP_toNat] at h1; omega))))
      (fun r t => ∀ c : Fin (htL l), t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) =
          BitVec.ofNat 64 (ShrincsGolfCandidate.F5_2871.UnrankL.unrankL l r c))
      (fun r u v hm hu c => by rw [hm]; exact hu c)
      US UC l
      (fun r u hr hpre hupc h10 h11 h12 => hunrS hcUnr l r hr u hupc hpre h10 h11 h12)
      s2 hs2_pc (hdp.of_getMem_eq (fun a _ _ => hmem2 a)) checkTarget target htgt ans
      ha0' ha1' ha2' hm0' hm1' hm2' hm3'
  have hacc : acc = WotsEvalRank.rankAcc l (merkleWords ans).1 (merkleWords ans).2 checkTarget target := by
    rw [hacc_def]
    unfold WotsEvalRank.rankAcc
    rw [rankT_eq_htT l, rankVal_eq]
    cases checkTarget
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true] <;> rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_or] <;> rfl
  have hpay : payloadC l (merkleWords ans).1 (merkleWords ans).2 =
      WotsEvalRank.rankVal (merkleWords ans).1 (merkleWords ans).2 % WotsEvalRank.rankT l := by
    simp [payloadC, rankT_eq_htT l, rankVal_eq]
  rw [← hacc] at hst hcyc ht10 ht11 hdig
  refine ⟨1 + st, 1 + cyc, t, ?_, ?_, hst2.trans hsteps, by rw [htpc, hpcRet], ht10, by rw [ht11, hpay], ?_,
    fun r hr => ?_, fun a ha => by rw [hmemT a ha, hmem2 a]⟩
  · by_cases ha : acc = true
    · rw [if_pos ha]; rw [if_pos ha] at hst; omega
    · rw [if_neg ha]; rw [if_neg ha] at hst; omega
  · by_cases ha : acc = true
    · rw [if_pos ha]; rw [if_pos ha] at hcyc; omega
    · rw [if_neg ha]; rw [if_neg ha] at hcyc; omega
  · intro ha c
    rw [hdig ha c]
    simp [extractDigitC, rankT_eq_htT l, rankVal_eq]
  · rw [← rankEvalClob_eq] at hr
    rw [hregT r hr, hreg2 r]

/-- **frozen_a1 §6** (n2850): `wots_eval_digest` (patched entry + `WOTS_EVAL_BLOCK`) with sec's `wotsUnrank_spec`. -/
theorem wotsEvalDigest_spec {image : Image} {base : Word}
    (hcode : WotsEvalCodeAt image base) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base) (l : Fin 4)
    (hdp : ShrincsGolfCandidate.F5_2871.Machine.UnrankL.DpTablesAt s)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ 210 + (if acc = true then ShrincsGolfCandidate.F5_2871.Machine.UnrankL.WOTS_UNRANK_STEPS else 0) ∧
      cyc ≤ 680 + (if acc = true then ShrincsGolfCandidate.F5_2871.Machine.UnrankL.WOTS_UNRANK_CYCLES else 0) ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t :=
  wotsEvalDigestGen_spec hcode _ _
    (fun hc l r hr u hpc hdp h0 h1 h2 =>
      ShrincsGolfCandidate.F5_2871.Machine.UnrankL.wotsUnrank_spec hc l r hr u hpc hdp h0 h1 h2)
    s hro hpc l hdp checkTarget target htgt ans ha0 ha1 ha2 hm0 hm1 hm2 hm3

end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
