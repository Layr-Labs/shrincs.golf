import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.TreeFrameSG
import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.SgNatWrap

/-! # The tree routines in the sign image -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- A piece of code under another spelling of its address and of its words. -/
theorem codeAt_cast {image : Image} {a b : Word} {c c' : List (BitVec 32)} (h : CodeAt image a c) (ha : a = b) (hc : c = c') : CodeAt image b c' := by
  subst ha; subst hc; exact h

shrincs_block sgDblChkSym := symRun {} (CODE_SG_dbl.take 3) SG_PC_SG_dbl 6
shrincs_block sgDblJalSym := symRun {} ((CODE_SG_dbl.drop 4).take 1) (SG_PC_SG_dbl + 16#64) 4
shrincs_block sgDblPreSym := symRun { noAlias := true } ((CODE_SG_dbl.drop 5).take 18) (SG_PC_SG_dbl + 20#64) 24
shrincs_block sgDblSavSym := symRun {} ((CODE_SG_dbl.drop 24).take 1) (SG_PC_SG_dbl + 96#64) 4
shrincs_block sgDblShfSym := symRun {} ((CODE_SG_dbl.drop 26).take 5) (SG_PC_SG_dbl + 104#64) 8

private theorem sg_dbl_hdr_eq {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| ((0#64 + 9#64) <<< 8) =
      packHdr0 TAG_CIRCUIT (KIND_WOTS_LEAF + KIND_REP) l lf 0 0 0 := by
  have hN : htN l < 1024 := by interval_cases l <;> decide
  have hhdr := HtVer.hdr_rep (l := l) (lf := lf) (by omega) (by omega)
  rw [← hhdr]
  have hlo : (BitVec.ofNat 64 l <<< 12) ||| ((0#64 + 9#64 : Word) <<< 8) = ((BitVec.ofNat 64 l <<< 4) ||| 9#64) <<< 8 := by
    interval_cases l <;> decide
  rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 lf <<< 16), ← BitVec.or_assoc, hlo]

private theorem sg_dbl_spec : LeafDblSpec signImage SG_PC_SG_dbl := by
  intro s l tree lf ans hl hlf hpc hgp h8 h9 h10 h23 hm0 hm1 hm2 hm3
  have sChk := symRun_sound sgDblChkSym (CodeAt.sub codeAt_SG_dbl 0 3 (by decide +kernel)) s hpc trivial
  set t0 := sgDblChkSym.res.toState s with ht0
  have rChk : RegsPreserved [.x5] s t0 := SymState.regsPreserved rfl s _
  have mChk : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p0 : t0.pc = SG_PC_SG_dbl + 12#64 := rfl
  have x5_0 : t0.getReg .x5 = (13#64 >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 := by
    simp only [ht0, Result.toState, SymState.toState_getReg, sgDblChkSym.res, RegFile.get, E.eval, BinOp.eval, h8]
  have hfBne : fetch signImage t0 = some (.base (.BNE .x5 .x0 8#13)) := by
    rw [CodeAt.fetch_at codeAt_SG_dbl 3 0x00029463#32 rfl t0 p0]; rfl
  by_cases hl1 : l = 1
  · subst hl1
    have h0 : t0.getReg .x5 = 0#64 := by rw [x5_0]; decide
    have hx0 : t0.getReg .x0 = 0#64 := rfl
    have hsBne : ordinaryStep t0 (.base (.BNE .x5 .x0 8#13)) = some (t0.setPC (SG_PC_SG_dbl + 16#64)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, h0, hx0, p0]
      rfl
    have sBne : Steps signImage t0 1 1 (t0.setPC (SG_PC_SG_dbl + 16#64)) := Steps.step hfBne hsBne (Steps.refl _)
    set t1 := t0.setPC (SG_PC_SG_dbl + 16#64)
    have sJal := symRun_sound sgDblJalSym (CodeAt.sub codeAt_SG_dbl 4 1 (by decide +kernel)) t1 rfl trivial
    set t2 := sgDblJalSym.res.toState t1
    have r2 : RegsPreserved [.x5] s t2 := fun r hr =>
      (SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)).trans (rChk r hr)
    have m2 : ∀ a, t2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil rfl t1 _ a).trans (mChk a)
    obtain ⟨t3, sHN, pHN, v0, v1, v2, rHN, mHN⟩ :=
      houtNodeM_spec codeAt_SG_hout_nodem t2 rfl ((r2 .x3 (by decide)).trans hgp) ans
        ((m2 _).trans hm0) ((m2 _).trans hm1) ((m2 _).trans hm2)
    have sAll : Steps signImage s 18 21 t3 := ((sChk.trans sBne).trans sJal).trans sHN
    rw [ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM_single (by decide)]
    refine (SimRun.of_steps_val _ sAll).conseq (by decide) ?_
    rintro u nd c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by rw [pHN, r2 .x1 (by decide)], ⟨v0, v1, v2⟩, inLeaf_of_single (by decide) (inMerkle_merkleNodeOf ans),
      fun r hr => (rHN r (by revert hr; cases r <;> decide)).trans (r2 r (by revert hr; cases r <;> decide)),
      fun a _ => (mHN a).trans (m2 a),
      by simp [Cost, dblN]⟩
  · have hdbl : DBL l = true := by interval_cases l <;> simp_all [DBL]
    have hdblN : dblN l = 1 := by simp [dblN, hdbl]
    have h1 : t0.getReg .x5 = 1#64 := by rw [x5_0]; interval_cases l <;> first | exact absurd rfl hl1 | decide
    have hx0 : t0.getReg .x0 = 0#64 := rfl
    have hsBne : ordinaryStep t0 (.base (.BNE .x5 .x0 8#13)) = some (t0.setPC (SG_PC_SG_dbl + 20#64)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, h1, hx0, p0]
      rfl
    have sBne : Steps signImage t0 1 1 (t0.setPC (SG_PC_SG_dbl + 20#64)) := Steps.step hfBne hsBne (Steps.refl _)
    set t1 := t0.setPC (SG_PC_SG_dbl + 20#64)
    have r1 : RegsPreserved [.x5] s t1 := fun r hr => rChk r hr
    have m1 : ∀ a, t1.getMem a = s.getMem a := fun a => mChk a
    have x3_1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
    have x9_1 : t1.getReg .x9 = BitVec.ofNat 64 tree := (r1 .x9 (by decide)).trans h9
    have x10_1 : t1.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r1 .x10 (by decide)).trans h10
    have x23_1 : t1.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r1 .x23 (by decide)).trans h23
    have hhtL : htL l = 21 ∨ htL l = 22 := by interval_cases l <;> simp [htL]
    have hobPre : sgDblPreSym.res.obligs t1 := by
      simp only [Result.obligs, sgDblPreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x3_1, x10_1]
      rcases hhtL with h | h <;> rw [h] <;> decide
    have sPre := symRun_sound sgDblPreSym (CodeAt.sub codeAt_SG_dbl 5 18 (by decide +kernel)) t1 rfl hobPre
    set t2 := sgDblPreSym.res.toState t1 with ht2
    have rPre : RegsPreserved [.x5, .x6, .x11, .x12] t1 t2 := SymState.regsPreserved rfl t1 _
    have mPre : MemEqOutside [(0x15d0 + 16 * htL l, 0x1610 + 16 * htL l)] t1 t2 := by
      refine SymState.memEqOutside t1 _ fun kv hkv a ha => ?_
      simp only [List.forall_mem_singleton] at ha
      simp only [sgDblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hhtL with hb | hb <;> rw [hb] at ha x10_1 <;>
        (rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Addr.eval, E.eval, x10_1] <;> rintro rfl <;> revert ha <;> decide)
    have hf : fetch signImage t2 = some (.base .ECALL) :=
      (CodeAt.fetch_at codeAt_SG_dbl 23 0x00000073#32 rfl t2 rfl).trans decode_ecall
    have x5_2 : t2.getReg .x5 = 0#64 := rfl
    have x10_2 : t2.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (rPre .x10 (by decide)).trans x10_1
    have x11_2 : t2.getReg .x11 = 64#64 := rfl
    have x12_2 : t2.getReg .x12 = ADDR_HOUT := by
      simp only [ht2, Result.toState, SymState.toState_getReg, sgDblPreSym.res, RegFile.get, E.eval, BinOp.eval, x3_1]; decide
    have hv : hashArgumentsValid t2 = true := by
      rcases hhtL with hb | hb
      · rw [hb] at x10_2; exact hashArgumentsValid_of t2 _ ADDR_HOUT 1 x10_2 x11_2 x12_2 (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [hb] at x10_2; exact hashArgumentsValid_of t2 _ ADDR_HOUT 1 x10_2 x11_2 x12_2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput t2 = ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 l tree lf ans := by
      unfold ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 wireRep
      apply hashInput_eq_mkQuery t2 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10_2 x11_2
        (by rcases hhtL with hb | hb <;> rw [hb] <;> decide) (by rcases hhtL with hb | hb <;> rw [hb] <;> decide)
      intro j hj
      have hheq := sg_dbl_hdr_eq hl hlf
      interval_cases j
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 0#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, x10_1, x23_1] at h ⊢
        rw [show BitVec.ofNat 64 (0x15d0 + 16 * htL l) + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 (0x15d0 + 16 * htL l) by rcases hhtL with hb | hb <;> rw [hb] <;> decide]
        rw [BitVec.add_zero] at h; rw [h]; exact hheq
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 8#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x9_1] at h ⊢; exact h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 16#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm0)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 24#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm1)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 32#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm2)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 40#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm3)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 48#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1] at h ⊢; exact h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 56#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1] at h ⊢; exact h
    have hfin : ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans =
        (hQuery (ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 l tree lf ans)).map (leafNodeOf l) := by
      unfold ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM
      rw [hdbl, cond_true]; rfl
    rw [hfin, hdblN]
    have sToHash : Steps signImage s 22 22 t2 := (sChk.trans sBne).trans sPre
    have hRun := ((SimRun.steps_then sToHash (SimRun.of_hash hf x5_2 hv hq)).map (leafNodeOf l)).then_steps_var (M := 26) (Q := fun t nd c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s t ∧
        MemEqOutside [(0x1040, 0x1060), (0x15d0 + 16 * htL l, 0x1610 + 16 * htL l)] s t ∧
        Cost c (50 * 1 + 25) 1) (by
      rintro u nd c ⟨a2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, rfl⟩ -
      have hwo2 := writeHash_getMem_words t2 a2; rw [x12_2] at hwo2
      have mWH : MemEqOutside [(0x1040, 0x1060)] t2 (writeHash t2 a2) := fun a ha => by
        simp only [List.forall_mem_singleton] at ha
        apply writeHash_getMem_ne <;> rw [x12_2] <;> rintro rfl <;> revert ha <;> decide
      have sSav := symRun_sound sgDblSavSym (CodeAt.sub codeAt_SG_dbl 24 1 (by decide +kernel)) (writeHash t2 a2)
        (by rw [writeHash_pc, ht2, Result.toState_pc]; simp only [sgDblPreSym.res, E.eval]; decide) trivial
      set t3 := sgDblSavSym.res.toState (writeHash t2 a2)
      have rSav : RegsPreserved [.x28] (writeHash t2 a2) t3 := SymState.regsPreserved rfl _ _
      have mSav : ∀ a, t3.getMem a = (writeHash t2 a2).getMem a := SymState.memEq_of_nil rfl _ _
      have x28_3 : t3.getReg .x28 = s.getReg .x1 := by
        change (writeHash t2 a2).getReg .x1 = s.getReg .x1
        rw [writeHash_getReg, rPre .x1 (by decide), r1 .x1 (by decide)]
      have hcallH : CallAt signImage (SG_PC_SG_dbl + 100#64) SG_PC_hout_nodem :=
        ⟨0xc18fe0ef#32, _, CodeAt.sub codeAt_SG_dbl 25 1 (by decide +kernel), rfl, by decide⟩
      obtain ⟨t4, sCH, pCH, raH, rCH, mCH⟩ := TreeT.call_step hcallH t3 rfl
      have x3_4 : t4.getReg .x3 = 0x1000#64 := (rCH .x3 (by decide)).trans ((rSav .x3 (by decide)).trans ((writeHash_getReg t2 a2 .x3).trans ((rPre .x3 (by decide)).trans x3_1)))
      obtain ⟨t5, sHN, pHN, v0, v1, v2, rHN, mHN⟩ := houtNodeM_spec codeAt_SG_hout_nodem t4 pCH x3_4 a2
        ((mCH _).trans ((mSav _).trans hwo2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.2.1))
      have sShf := symRun_sound sgDblShfSym (CodeAt.sub codeAt_SG_dbl 26 5 (by decide +kernel)) t5 (by rw [pHN, raH]; decide) trivial
      set t6 := sgDblShfSym.res.toState t5
      have rShf : RegsPreserved [.x6, .x11] t5 t6 := SymState.regsPreserved rfl t5 _
      have mShf : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
      have hfRet : fetch signImage t6 = some (.base (.JALR .x0 .x28 0#12)) := by
        rw [CodeAt.fetch_at codeAt_SG_dbl 31 0x000e0067#32 rfl t6 rfl]; rfl
      have hsRet : ordinaryStep t6 (.base (.JALR .x0 .x28 0#12)) = some (t6.setPC (t6.getReg .x28 &&& ~~~1#64)) := by
        simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
      have sRet : Steps signImage t6 1 1 (t6.setPC (t6.getReg .x28 &&& ~~~1#64)) := Steps.step hfRet hsRet (Steps.refl _)
      set t7 := t6.setPC (t6.getReg .x28 &&& ~~~1#64)
      have x28_6 : t6.getReg .x28 = s.getReg .x1 :=
        (rShf .x28 (by decide)).trans ((rHN .x28 (by decide)).trans ((rCH .x28 (by decide)).trans x28_3))
      have rRet : ∀ r, t7.getReg r = t6.getReg r := fun _ => MachineState.getReg_setPC
      have mRet : ∀ a, t7.getMem a = t6.getMem a := fun _ => MachineState.getMem_setPC
      have hlw := HtVer.leaf_words hdbl a2
      refine ⟨_, _, t7, by simp only [sgDblSavSym.res, sgDblShfSym.res]; omega,
        (((sSav.trans sCH).trans sHN).trans sShf).trans sRet,
        by show t6.getReg .x28 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64; rw [x28_6],
        ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩
      · rw [rRet, rShf .x10 (by decide), v0, hlw.1]
      · rw [rRet]; simp only [t6, Result.toState, SymState.toState_getReg, sgDblShfSym.res, RegFile.get, E.eval, BinOp.eval, v1, hlw.2.1]; rfl
      · rw [rRet, rShf .x12 (by decide), v2, hlw.2.2, merkle_hiBit_zero (inMerkle_merkleNodeOf a2)]
      · intro r hr
        rw [rRet, rShf r (by revert hr; cases r <;> decide), rHN r (by revert hr; cases r <;> decide), rCH r (by revert hr; cases r <;> decide),
          rSav r (by revert hr; cases r <;> decide), writeHash_getReg, rPre r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide)]
      · intro a ha
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
        rw [mRet, mShf, mHN, mCH, mSav, mWH a (by simp only [List.forall_mem_singleton]; exact ha.1), mPre a (by simp only [List.forall_mem_singleton]; exact ha.2), m1]
      · simp only [Cost, ExecCost.add, sgDblSavSym.res, sgDblShfSym.res, ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2, wireRep, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]
        constructor <;> omega)
    exact hRun.conseq (by decide) (fun _ _ _ h _ => h)

/-- [yG] Body bases of `ht_leaf` and `ht_tree` in the sign image: 9 and 10 words before their entries (shared save block). -/
abbrev SG_PV_ht_leaf : BitVec 64 := 0x1e20#64
abbrev SG_PV_ht_tree : BitVec 64 := 0x1f40#64
def entSG : TreeEnt := ⟨SG_PC_run_chain, SG_PC_run_fold, SG_PC_fold_buf, SG_PC_hout_nodem, SG_PC_SG_dbl, SG_PC_mulmod, SG_PC_leaf_pos, SG_PV_ht_leaf, SG_PV_ht_tree, SG_PC_ms_search,
  SG_PC_ht_leaf, SG_PC_ht_tree, true⟩
theorem treeAt_SG : TreeAt signImage entSG := ⟨codeAt_SG_run_chain, ⟨runFoldLow_SG, runFoldHigh_SG, foldBuf_SG⟩, codeAt_SG_hout_nodem, ⟨⟨rfl, rfl⟩, codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩, codeAt_SG_leaf_pos,
  (by
    have h := codeAt_SG_ht_leaf.piece 2 23 (by decide +kernel)
    exact h),
  ⟨0xf5dff0ef#32, _, codeAt_SG_ht_leaf.piece 25 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 26 12 (by decide +kernel)
    exact h),
  ⟨0x05c010ef#32, _, codeAt_SG_ht_leaf.piece 38 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 39 11 (by decide +kernel)
    exact h),
  ⟨0x02c010ef#32, _, codeAt_SG_ht_leaf.piece 50 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 51 9 (by decide +kernel)
    exact h),
  ⟨0x8bdff0ef#32, _, codeAt_SG_ht_leaf.piece 60 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_leaf.piece 61 9 (by decide +kernel)
    exact h),
  ⟨0x041010ef#32, _, codeAt_SG_ht_leaf.piece 70 1 (by decide +kernel), rfl, by decide⟩,
  sg_dbl_spec,
  (by
    have h := codeAt_SG_ht_tree.piece 2 20 (by decide +kernel)
    exact h),
  ⟨0xd5dff0ef#32, _, codeAt_SG_ht_tree.piece 22 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 23 15 (by decide +kernel)
    exact h),
  ⟨0xe45ff0ef#32, _, codeAt_SG_ht_tree.piece 38 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 39 5 (by decide +kernel)
    exact h),
  ⟨0xaacff0ef#32, _, codeAt_SG_ht_tree.piece 44 1 (by decide +kernel), rfl, by decide⟩,
  (by
    have h := codeAt_SG_ht_tree.piece 45 16 (by decide +kernel)
    exact h),
  ⟨0xaa0ff0ef#32, _, codeAt_SG_ht_tree.piece 61 1 (by decide +kernel), rfl, by decide⟩,
  TreeT.leafPro_SG rfl (by decide) rfl,
  TreeT.leafEpi_SG (by decide) rfl,
  rfl⟩

/-- Entry and exit of `ht_tree`: the shared save block in sign. -/
theorem treeP_SG : TreePro signImage entSG := TreeT.treePro_SG rfl (by decide)
theorem treeX_SG : TreeEpi signImage entSG := TreeT.treeEpi_SG (by decide)


open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNatWrap

private theorem sgDbl_cold : ∀ i < 32, ColdPC (SG_PC_SG_dbl + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (pc := SG_PC_SG_dbl) (n := 32) (by decide)

/-- Hybrid-VM (`HybRun`) specification of `CODE_SG_dbl` at `SG_PC_SG_dbl`. -/
theorem sg_dbl_hyb (s : MachineState) (l tree lf : Nat) (ans : BitVec 256)
    (hl : l < 4) (hlf : lf < htN l) (hpc : s.pc = SG_PC_SG_dbl)
    (hgp : s.getReg .x3 = 0x1000#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 l)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l))
    (h23 : s.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    HybRun s (ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans) (1200 * dblN l + 400)
      (fun u nd c =>
        u.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs u .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
        RegsPreserved (.x24 :: callerClob) s u ∧
        MemEqOutside [(0x1040, 0x1060), (0x15d0 + 16 * htL l, 0x1610 + 16 * htL l)] s u ∧
        Cost c (1200 * dblN l + 400) (dblN l)) := by
  have sChk := symRun_cold_sound sgDblChkSym (CodeAt.sub codeAt_SG_dbl 0 3 (by decide +kernel)) s hpc trivial
  set t0 := sgDblChkSym.res.toState s with ht0
  have rChk : RegsPreserved [.x5] s t0 := SymState.regsPreserved rfl s _
  have mChk : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p0 : t0.pc = SG_PC_SG_dbl + 12#64 := rfl
  have x5_0 : t0.getReg .x5 = (13#64 >>> ((BitVec.ofNat 64 l).toNat % 64)) &&& 1#64 := by
    simp only [ht0, Result.toState, SymState.toState_getReg, sgDblChkSym.res, RegFile.get, E.eval, BinOp.eval, h8]
  have hfBne : fetch signImage t0 = some (.base (.BNE .x5 .x0 8#13)) := by
    rw [CodeAt.fetch_at codeAt_SG_dbl 3 0x00029463#32 rfl t0 p0]; rfl
  by_cases hl1 : l = 1
  · subst hl1
    have h0 : t0.getReg .x5 = 0#64 := by rw [x5_0]; decide
    have hx0 : t0.getReg .x0 = 0#64 := rfl
    have hsBne : ordinaryStep t0 (.base (.BNE .x5 .x0 8#13)) = some (t0.setPC (SG_PC_SG_dbl + 16#64)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, h0, hx0, p0]; rfl
    have sBne : ColdSteps t0 1 1 (t0.setPC (SG_PC_SG_dbl + 16#64)) :=
      PSteps.step hfBne hsBne trivial (p0 ▸ sgDbl_cold 3 (by decide)) (PSteps.refl _)
    set t1 := t0.setPC (SG_PC_SG_dbl + 16#64)
    have sJal := symRun_cold_sound sgDblJalSym (CodeAt.sub codeAt_SG_dbl 4 1 (by decide +kernel)) t1 rfl trivial
    set t2 := sgDblJalSym.res.toState t1
    have r2 : RegsPreserved [.x5] s t2 := fun r hr =>
      (SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)).trans (rChk r hr)
    have m2 : ∀ a, t2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil rfl t1 _ a).trans (mChk a)
    have sPre5 : ColdSteps s 5 5 t2 := (sChk.trans sBne).trans sJal
    have hhn := (hyb_hout_nodem t2 rfl ((r2 .x3 (by decide)).trans hgp) ans
      ((m2 _).trans hm0) ((m2 _).trans hm1) ((m2 _).trans hm2)).map (fun _ => merkleNodeOf ans)
    have hfin : ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 1 tree lf ans =
        (fun _ => merkleNodeOf ans) <$> (pure () : OracleComp HashSpec Unit) := by
      simp [ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM, leafNodeOf, DBL]
    rw [hfin]
    refine (HybRun.steps_then sPre5 hhn).conseq (by decide) ?_
    rintro u nd c ⟨c1, c2, _, hc1c, hc1b, _, ⟨_, ⟨hc2c, hc2b, _, v0, v1, v2, ⟨pHN, rHN, mHN⟩⟩, rfl⟩, _, rfl⟩ _
    refine ⟨by rw [pHN, r2 .x1 (by decide)], ⟨v0, v1, v2⟩, by simp [InLeaf]; exact inMerkle_merkleNodeOf ans,
      fun r hr => (rHN r (by revert hr; cases r <;> decide)).trans (r2 r (by revert hr; cases r <;> decide)),
      fun a _ => (mHN a (by simp)).trans (m2 a),
      by simp only [Cost, ExecCost.add, dblN, DBL, hc1b, hc2b]; constructor <;> omega⟩
  · have hdbl : DBL l = true := by interval_cases l <;> simp_all [DBL]
    have hdblN : dblN l = 1 := by simp [dblN, hdbl]
    have h1 : t0.getReg .x5 = 1#64 := by rw [x5_0]; interval_cases l <;> first | exact absurd rfl hl1 | decide
    have hx0 : t0.getReg .x0 = 0#64 := rfl
    have hsBne : ordinaryStep t0 (.base (.BNE .x5 .x0 8#13)) = some (t0.setPC (SG_PC_SG_dbl + 20#64)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, h1, hx0, p0]; rfl
    have sBne : ColdSteps t0 1 1 (t0.setPC (SG_PC_SG_dbl + 20#64)) :=
      PSteps.step hfBne hsBne trivial (p0 ▸ sgDbl_cold 3 (by decide)) (PSteps.refl _)
    set t1 := t0.setPC (SG_PC_SG_dbl + 20#64)
    have r1 : RegsPreserved [.x5] s t1 := rChk
    have m1 : ∀ a, t1.getMem a = s.getMem a := mChk
    have x3_1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
    have x9_1 : t1.getReg .x9 = BitVec.ofNat 64 tree := (r1 .x9 (by decide)).trans h9
    have x10_1 : t1.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r1 .x10 (by decide)).trans h10
    have x23_1 : t1.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r1 .x23 (by decide)).trans h23
    have hhtL : htL l = 21 ∨ htL l = 22 := by interval_cases l <;> simp [htL]
    have hobPre : sgDblPreSym.res.obligsSafe t1 := by
      simp only [Result.obligsSafe, sgDblPreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x3_1, x10_1]
      rcases hhtL with h | h <;> rw [h] <;> decide
    have sPre := symRun_cold_sound sgDblPreSym (CodeAt.sub codeAt_SG_dbl 5 18 (by decide +kernel)) t1 rfl hobPre
    set t2 := sgDblPreSym.res.toState t1 with ht2
    have rPre : RegsPreserved [.x5, .x6, .x11, .x12] t1 t2 := SymState.regsPreserved rfl t1 _
    have mPre : MemEqOutside [(0x15d0 + 16 * htL l, 0x1610 + 16 * htL l)] t1 t2 := by
      refine SymState.memEqOutside t1 _ fun kv hkv a ha => ?_
      simp only [List.forall_mem_singleton] at ha
      simp only [sgDblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hhtL with hb | hb <;> rw [hb] at ha x10_1 <;>
        (rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Addr.eval, E.eval, x10_1] <;> rintro rfl <;> revert ha <;> decide)
    have p2 : t2.pc = SG_PC_SG_dbl + 92#64 := rfl
    have hfEcall : fetch signImage t2 = some (.base .ECALL) :=
      (CodeAt.fetch_at codeAt_SG_dbl 23 0x00000073#32 rfl t2 p2).trans decode_ecall
    have x5_2 : t2.getReg .x5 = 0#64 := rfl
    have x10_2 : t2.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (rPre .x10 (by decide)).trans x10_1
    have x11_2 : t2.getReg .x11 = 64#64 := rfl
    have x12_2 : t2.getReg .x12 = ADDR_HOUT := by
      simp only [ht2, Result.toState, SymState.toState_getReg, sgDblPreSym.res, RegFile.get, E.eval, BinOp.eval, x3_1]; decide
    have hvHash : hashArgumentsValid t2 = true := by
      rcases hhtL with hb | hb
      · rw [hb] at x10_2; exact hashArgumentsValid_of t2 _ ADDR_HOUT 1 x10_2 x11_2 x12_2 (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [hb] at x10_2; exact hashArgumentsValid_of t2 _ ADDR_HOUT 1 x10_2 x11_2 x12_2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqHash : hashInput t2 = ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 l tree lf ans := by
      unfold ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 wireRep
      apply hashInput_eq_mkQuery t2 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10_2 x11_2
        (by rcases hhtL with hb | hb <;> rw [hb] <;> decide) (by rcases hhtL with hb | hb <;> rw [hb] <;> decide)
      intro j hj
      have hheq := sg_dbl_hdr_eq hl hlf
      interval_cases j
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 0#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, x10_1, x23_1] at h ⊢
        rw [show BitVec.ofNat 64 (0x15d0 + 16 * htL l) + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 (0x15d0 + 16 * htL l) by rcases hhtL with hb | hb <;> rw [hb] <;> decide]
        rw [BitVec.add_zero] at h; rw [h]; exact hheq
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 8#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x9_1] at h ⊢; exact h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 16#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm0)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 24#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm1)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 32#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm2)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 40#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1, x3_1] at h ⊢
        exact h.trans ((m1 _).trans hm3)
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 48#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1] at h ⊢; exact h
      · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 56#64⟩) (ws := sgDblPreSym.res.st.mem) rfl t1 (by simp)
        rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_1] at h ⊢; exact h
    have sTo2 : ColdSteps s 22 22 t2 := (sChk.trans sBne).trans sPre
    have hHash : HybRun t2 (hQuery (ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 l tree lf ans)) 26
        (fun u ans2 c => u = writeHash t2 ans2 ∧ c.cycles ≤ 155 ∧ c.blocks = 1 ∧ c.calls = 1) := by
      refine (HybRun.of_hash hfEcall x5_2 hvHash
        ⟨Or.inl (by rw [x10_2, x11_2]; rcases hhtL with h | h <;> rw [h] <;> decide),
         Or.inl (by rw [x12_2]; decide)⟩
        (p2 ▸ sgDbl_cold 23 (by decide)) hqHash).conseq (by decide) ?_
      rintro u ans2 c ⟨rfl, _, hc, hb, hcl⟩ _
      exact ⟨rfl, by simp only [ORACLE_QUERY_RISCV_CYCLES, ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2, wireRep, mkQuery_blocks] at hc hb; omega, hb, hcl⟩
    have hfin : ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans =
        (hQuery (ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 l tree lf ans)) >>= (fun a2 => pure (leafNodeOf l a2)) := by
      unfold ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM
      rw [hdbl, cond_true]
    rw [hfin]
    have hRun1 := HybRun.steps_then sTo2 hHash
    refine (hRun1.bind (m₂ := 400)
      (P₂ := fun _ ans2 c1 u nd c2 =>
        u.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs u .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
        RegsPreserved (.x24 :: callerClob) s u ∧
        MemEqOutside [(0x1040, 0x1060), (0x15d0 + 16 * htL l, 0x1610 + 16 * htL l)] s u ∧
        Cost (c1.add c2) (1200 * dblN l + 400) (dblN l)) ?_).conseq (by rw [hdblN]; decide)
        (by rintro u nd c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    rintro _ ans2 c1 ⟨c0, c', _, hc0c, hc0b, _, ⟨rfl, hc'c, hc'b, _⟩, _, rfl⟩ _
    set t3 := writeHash t2 ans2
    have p3 : t3.pc = SG_PC_SG_dbl + 96#64 := by rw [writeHash_pc, p2]; decide
    have hwo := writeHash_getMem_words t2 ans2; rw [x12_2] at hwo
    have m3 : MemEqOutside [(0x1040, 0x1060)] t2 t3 := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12_2] <;> rintro rfl <;> revert ha <;> decide
    have sSav := symRun_cold_sound sgDblSavSym (CodeAt.sub codeAt_SG_dbl 24 1 (by decide +kernel)) t3 p3 trivial
    set t4 := sgDblSavSym.res.toState t3
    have rSav : RegsPreserved [.x28] t3 t4 := SymState.regsPreserved rfl t3 _
    have mSav : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    have x28_4 : t4.getReg .x28 = s.getReg .x1 := by
      change t3.getReg .x1 = s.getReg .x1
      rw [writeHash_getReg, rPre .x1 (by decide), r1 .x1 (by decide)]
    have p4 : t4.pc = SG_PC_SG_dbl + 100#64 := rfl
    have hcallH : CallAt signImage (SG_PC_SG_dbl + 100#64) SG_PC_hout_nodem :=
      ⟨0xc18fe0ef#32, _, CodeAt.sub codeAt_SG_dbl 25 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨wCH, immCH, hcodeCH, hdecCH, htgtCH⟩ := hcallH
    have hfCH : fetch signImage t4 = some (.base (.JAL .x1 immCH)) :=
      (CodeAt.fetch_at hcodeCH 0 wCH rfl t4 (by rw [p4, BitVec.add_zero])).trans hdecCH
    have sCH : ColdSteps t4 1 1 ((t4.setReg .x1 (t4.pc + 4#64)).setPC (t4.pc + signExtend21 immCH)) :=
      PSteps.step hfCH (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) trivial (p4 ▸ sgDbl_cold 25 (by decide)) (PSteps.refl _)
    set t5 := (t4.setReg .x1 (t4.pc + 4#64)).setPC (t4.pc + signExtend21 immCH)
    have pCH : t5.pc = SG_PC_hout_nodem := (by simp only [t5, MachineState.setPC] : t5.pc = t4.pc + signExtend21 immCH).trans (by rw [p4]; exact htgtCH)
    have raH : t5.getReg .x1 = SG_PC_SG_dbl + 100#64 + 4#64 := by
      simp only [t5, MachineState.getReg_setPC, p4]; exact MachineState.getReg_setReg_eq (by decide)
    have rCH : RegsPreserved [.x1] t4 t5 := fun r hr => by
      simp only [t5, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))
    have mCH : ∀ a, t5.getMem a = t4.getMem a := fun _ => by simp only [t5, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have x3_5 : t5.getReg .x3 = 0x1000#64 :=
      (rCH .x3 (by decide)).trans ((rSav .x3 (by decide)).trans ((writeHash_getReg t2 ans2 .x3).trans ((rPre .x3 (by decide)).trans x3_1)))
    have hhn := (hyb_hout_nodem t5 pCH x3_5 ans2
      ((mCH _).trans ((mSav _).trans hwo.1)) ((mCH _).trans ((mSav _).trans hwo.2.1)) ((mCH _).trans ((mSav _).trans hwo.2.2.1))).map
      (fun _ => leafNodeOf l ans2)
    rw [show (pure (leafNodeOf l ans2) : OracleComp HashSpec Node) = (fun _ => leafNodeOf l ans2) <$> pure () by simp]
    refine ((HybRun.steps_then (sSav.trans sCH) hhn).then_steps_var (M := 6) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    rintro t6 nd c4 ⟨c3, c4', _, hc3c, hc3b, _, ⟨_, ⟨hc4c, hc4b, _, v0, v1, v2, ⟨pHN, rHN, mHN⟩⟩, rfl⟩, _, rfl⟩ _
    have p6 : t6.pc = SG_PC_SG_dbl + 104#64 := by rw [pHN, raH]; decide
    have sShf := symRun_cold_sound sgDblShfSym (CodeAt.sub codeAt_SG_dbl 26 5 (by decide +kernel)) t6 p6 trivial
    set t7 := sgDblShfSym.res.toState t6
    have rShf : RegsPreserved [.x6, .x11] t6 t7 := SymState.regsPreserved rfl t6 _
    have mShf : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
    have p7 : t7.pc = SG_PC_SG_dbl + 124#64 := rfl
    have hfRet : fetch signImage t7 = some (.base (.JALR .x0 .x28 0#12)) := by
      rw [CodeAt.fetch_at codeAt_SG_dbl 31 0x000e0067#32 rfl t7 p7]; rfl
    have hsRet : ordinaryStep t7 (.base (.JALR .x0 .x28 0#12)) = some (t7.setPC (t7.getReg .x28 &&& ~~~1#64)) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
    have sRet : ColdSteps t7 1 1 (t7.setPC (t7.getReg .x28 &&& ~~~1#64)) :=
      PSteps.step hfRet hsRet trivial (p7 ▸ sgDbl_cold 31 (by decide)) (PSteps.refl _)
    set t8 := t7.setPC (t7.getReg .x28 &&& ~~~1#64)
    have x28_7 : t7.getReg .x28 = s.getReg .x1 :=
      (rShf .x28 (by decide)).trans ((rHN .x28 (by decide)).trans ((rCH .x28 (by decide)).trans x28_4))
    have rRet : ∀ r, t8.getReg r = t7.getReg r := fun _ => MachineState.getReg_setPC
    have mRet : ∀ a, t8.getMem a = t7.getMem a := fun _ => MachineState.getMem_setPC
    have hlw := HtVer.leaf_words hdbl ans2
    refine ⟨6, 6, t8, le_rfl, sShf.trans sRet, fun _ hc5 _ hcb5 => ⟨?_, ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l ans2, ?_, ?_, ?_⟩⟩
    · show t7.getReg .x28 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64; rw [x28_7]
    · rw [rRet, rShf .x10 (by decide), v0, hlw.1]
    · rw [rRet]; simp only [t7, Result.toState, SymState.toState_getReg, sgDblShfSym.res, RegFile.get, E.eval, BinOp.eval, v1, hlw.2.1]; rfl
    · rw [rRet, rShf .x12 (by decide), v2, hlw.2.2, merkle_hiBit_zero (inMerkle_merkleNodeOf ans2)]
    · intro r hr
      rw [rRet, rShf r (by revert hr; cases r <;> decide), rHN r (by revert hr; cases r <;> decide), rCH r (by revert hr; cases r <;> decide),
        rSav r (by revert hr; cases r <;> decide), writeHash_getReg, rPre r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide)]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mRet, mShf, mHN a (by simp), mCH, mSav, m3 a (by simp only [List.forall_mem_singleton]; exact ha.1),
        mPre a (by simp only [List.forall_mem_singleton]; exact ha.2), m1]
    · simp only [Cost, ExecCost.add, hdblN, ORACLE_QUERY_RISCV_CYCLES, sgDblSavSym.res] at *
      rw [hc0b, hc'b, hc3b, hc4b] at *
      constructor <;> omega

end ShrincsGolfCandidate.S2769.Machine
