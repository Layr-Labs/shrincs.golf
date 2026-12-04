import ShrincsGolfCandidate.Bgs4.Machine.VerifyScanBase

/-!
# RV64IM Verification Proof, part 3: the hypertree scan loop and phase 2

`ver_ht_loop` (`0x1400..0x14d8`) against `ScanSpec.verifyHtScanLoop`: per layer the header of
counter `4 * base` is hashed at `0x149c`, then `jal ra, 0x1d8c` runs the scan routine (the remaining
three trials of the first-success search), then `ht_ver_tree`. The scan clobbers `s0`/`s11`, which
are dead in the loop (they are outside every register the loop and `ht_ver_tree` rely on).
Cycle budget per layer: `htVerTreeMaxCycles … + 2000` (actual overhead ≤ 1925).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 2000

/-- Cycle budget of one hypertree layer (`ht_ver_tree` bound plus 2000 for address/header/hash/scan). -/
def htLayerCyc (l : Nat) : Nat := htVerTreeMaxCycles (htL l) (htHeight l) (htV l) + 2000

/-- Cycle budget of the last `r` hypertree layers. -/
def htTailCyc : Nat → Nat
  | 0 => 0
  | r + 1 => htLayerCyc (D_LAYERS - (r + 1)) + htTailCyc r

theorem htTailCyc_succ (r : Nat) :
    htTailCyc (r + 1) = htLayerCyc (D_LAYERS - (r + 1)) + htTailCyc r := rfl

theorem htTailCyc_four : htTailCyc D_LAYERS = 324851 := by decide

/-- Registers possibly changed between `HtAddr` and the `beqz a0` after the scan. -/
def htScanClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x27, .x28, .x29, .x30, .x31]

theorem verHtScan_loop (s₀ : MachineState) (nodes : Fin TOTAL_NODES → Node)
    (ctrsHt : Fin D_LAYERS → BitVec 24)
    (hctr : ∀ l : Fin D_LAYERS, (ctrsHt l).toNat % 4 = 0 ∧ (ctrsHt l).toNat + 3 < 2 ^ 24)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (nodes k)) :
    ∀ (rem l remPos : Nat) (curRoot : Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      s.getReg .x21 = BitVec.ofNat 64 (htSigBase l) →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      HtInv s₀ ctrsHt s →
      SimRun verifyImage s (ScanSpec.verifyHtScanLoop nodes ctrsHt rem remPos curRoot) (15000 * rem)
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 15000 * rem ∧
          cost.cycles ≤ htTailCyc rem ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot) := by
  have hsubAddr : CodeAt verifyImage VR_PC_ver_ht_loop vrBlkHtAddr := by
    simpa [vrBlkHtAddr, VR_PC_ver_ht_loop] using
      CodeAt.sub codeAt_verifyTop 256 16 (by rw [verifyTopCode_len]; decide)
  have hsubHdr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 272)) vrBlkHtHdr :=
    CodeAt.sub codeAt_verifyTop 272 23 (by rw [verifyTopCode_len]; decide)
  have hsubDw : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 296)) vrBlkHtCallDw :=
    CodeAt.sub codeAt_verifyTop 296 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 298)) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 298 1 (by rw [verifyTopCode_len]; decide)
  have hsubVt : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 299)) vrBlkHtCallVt :=
    CodeAt.sub codeAt_verifyTop 299 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 304)) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 304 7 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[295]? = some 0x00000073#32 := rfl
  have hjal_sc_code : verifyTopCode[297]? = some 0x0e9000ef#32 := rfl
  have hjal_vt_code : verifyTopCode[303]? = some 0x6d8000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot s _ hlrem hremPos hpc hsp hs3 hs4 hs21 hs23 hs24 hs25 hinv
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hllt
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hhl_ge : 1 ≤ htHeight l := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hctrL : (ctrsHt ⟨l, hllt⟩).toNat < 2 ^ 24 := (ctrsHt ⟨l, hllt⟩).isLt
    obtain ⟨hc4, hc3⟩ := hctr ⟨l, hllt⟩
    -- 1. HtAddr (16 steps)
    have hstAddr : Steps verifyImage s 16 16 _ :=
      symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc (htAddr_obligs s l hllt hs3)
    set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
      with hs1_def
    obtain ⟨hs1_26, hs1_19, hs1_20, hs1_18, hs1_7⟩ :=
      htAddr_facts s l remPos hllt hremPos hs3 hs4 hinv.2.1
        (vrSymHtAddr.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x26] s s1 :=
      SymState.regsPreserved vrPresHtAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 272) := by
      simp only [s1, SymState.toState_pc, vrSymHtAddr.res, E.eval]; decide
    have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs1 .x3 (by decide), hs3]
    have hs1_23 : s1.getReg .x23 = nodeLo0 curRoot := by rw [hregs1 .x23 (by decide), hs23]
    have hs1_24 : s1.getReg .x24 = nodeLo1 curRoot := by rw [hregs1 .x24 (by decide), hs24]
    have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by
      rw [hregs1 .x25 (by decide), hs25]
    have hs1_7' : s1.getReg .x7 = BitVec.ofNat 64 ((ctrsHt ⟨l, hllt⟩).toNat / 4) := by
      rw [hs1_7]; exact hinv.2.2 ⟨l, hllt⟩
    have hinv1 : HtInv s₀ ctrsHt s1 := hinv.of_memEq hmem1
    -- 2. HtHdr (23 steps): header of counter `4 * base`
    have hstHdr : Steps verifyImage s1 23 23 _ :=
      symRun_reloc vrSymHtHdr vrIndepHtHdr hsubHdr s1 hpc1 trivial
    set s2 := vrSymHtHdr.res.st.toState s1
      (vrSymHtHdr.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 272) - 0x1000#64)) with hs2_def
    obtain ⟨hbuf2, hs2_10, hs2_11, hs2_5, hs2_12, hm2⟩ := htHdr_facts s1 l (remPos % 2 ^ htHeight l)
      (ctrsHt ⟨l, hllt⟩).toNat (remPos / 2 ^ htHeight l) curRoot (by omega) hleaf_lt hc4 hctrL
      hs1_3 hs1_20 hs1_7' hs1_25 hs1_18 hs1_23 hs1_24
      (vrSymHtHdr.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 272) - 0x1000#64))
    have hv2 : hashArgumentsValid s2 = true :=
      hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl (by decide)
        (by decide) (by decide) (by decide)
    have hq2 := hashInput_of_hbufHW s2 hs2_10 hs2_11 hbuf2
    have hregs2 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 s2 :=
      SymState.regsPreserved vrPresHtHdr s1 _
    have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 295) := by
      simp only [s2, SymState.toState_pc, vrSymHtHdr.res, E.eval]; decide
    have hinv2 : HtInv s₀ ctrsHt s2 := hinv1.of_memEqOutside hm2 htSafe_hbuf
    have hfEcall : fetch verifyImage s2 = some (.base .ECALL) := by
      rw [top_fetch_eq 295 _ hecall_code s2 hpc2, decode_ecall]
    have hPre : Steps verifyImage s (16 + 23) (16 + 23) s2 := hstAddr.trans hstHdr
    have hPreHash := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs2_5 hv2 hq2)
    have hvtle := htVt_steps_le l hllt
    unfold ScanSpec.verifyHtScanLoop
    simp only [hl_eq]
    rw [show ScanSpec.SCAN_FUEL = 3 + 1 from rfl, searchLoop_succ_eq, bind_assoc]
    let Pht2 : MachineState → Option Node → ExecCost → Prop := fun t res c =>
      InputsIntact s₀ t ∧
      c.steps ≤ 14960 + 15000 * rem' ∧
      c.cycles ≤ htVerTreeMaxCycles (htL l) (htHeight l) (htV l) + 1831 + htTailCyc rem' ∧
      match res with
      | none => t.pc = VR_PC_ver_fail
      | some topRoot =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) ∧
          t.getReg .x23 = nodeLo0 topRoot ∧
          t.getReg .x24 = nodeLo1 topRoot
    refine (SimRun.bind hPreHash (m₂ := 14960 + 15000 * rem') (P₂ := fun _ _ _ => Pht2)
      (fun sHash wAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s2 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 296) := by
        rw [writeHash_pc, hpc2]; decide
      have hwW := writeHash_getMem_words s2 wAns
      rw [hs2_12] at hwW
      have hmH : MemEqOutside [(0x1200, 0x1220)] s2 (writeHash s2 wAns) :=
        writeHash_memEqOutside_hout s2 wAns hs2_12
      have hinvH : HtInv s₀ ctrsHt (writeHash s2 wAns) := hinv2.of_memEqOutside hmH htSafe_hout
      have hbufH := hbuf2.of_memEqOutside hmH (by decide)
      -- 3. `mv a0, gp` (1 step)
      have hstDwA : Steps verifyImage (writeHash s2 wAns) 1 1 _ :=
        symRun_reloc vrSymHtCallDw vrIndepHtCallDw hsubDw _ hpcH trivial
      set s3 := vrSymHtCallDw.res.st.toState (writeHash s2 wAns)
        (vrSymHtCallDw.res.pc.eval (writeHash s2 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 296) - 0x1000#64))
        with hs3_def
      have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 297) := by
        simp only [s3, SymState.toState_pc, vrSymHtCallDw.res, E.eval]; decide
      have hregs3 : RegsPreserved [.x10] (writeHash s2 wAns) s3 :=
        SymState.regsPreserved vrPresHtCallDw _ _
      have hmem3 : ∀ a, s3.getMem a = (writeHash s2 wAns).getMem a :=
        SymState.memEq_of_nil vrMemNilHtCallDw _ _
      -- `jal ra, 0x1d8c` (1 step)
      have hfJalSc : fetch verifyImage s3 = some (.base (.JAL .x1 0x8e8#21)) := by
        rw [top_fetch_eq 297 _ hjal_sc_code s3 hpc3, decode_jal_scan]
      have hstJalSc := Steps.of_jal_ra hfJalSc
      set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x8e8#21) with hs4_def
      have hpc4 : s4.pc = 0x1d8c#64 := by
        change s3.pc + signExtend21 0x8e8#21 = _; rw [hpc3]; decide
      have hs4_ra : s4.getReg .x1 = 0x14a8#64 := by
        rw [hs4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
      have hmem4 : ∀ a, s4.getMem a = (writeHash s2 wAns).getMem a := fun a => by
        rw [hs4_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      have hr14 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28] s1 s4 := by
        have r34 : RegsPreserved [.x1] s3 s4 :=
          (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _)
            (fun _ h => h) (by simp)
        have a : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 (writeHash s2 wAns) :=
          hregs2.trans (writeHash_regsPreserved [] s2 wAns) (fun _ h => h) (by simp)
        have b : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 s3 :=
          a.trans hregs3 (fun _ h => h) (by decide)
        exact b.trans r34 (by decide) (by decide)
      have hs4_3 : s4.getReg .x3 = BitVec.ofNat 64 l := by rw [hr14 .x3 (by decide), hs1_3]
      have hinv4 : HtInv s₀ ctrsHt s4 := hinvH.of_memEq hmem4
      -- 4. the scan routine (≤ 802 steps, ≤ 1741 cycles)
      have hscan := scan_simRun l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) curRoot hllt
        (ctrsHt ⟨l, hllt⟩).toNat wAns s4 hc3 hpc4 hs4_ra hs4_3 hinv4.2.1 (hbufH.of_memEq hmem4)
        (by rw [hmem4]; exact hwW.1) (by rw [hmem4]; exact hwW.2.1)
      have hPreScan : Steps verifyImage (writeHash s2 wAns) (1 + 1) (1 + 1) s4 :=
        hstDwA.trans hstJalSc
      let PhtB : MachineState → Option Node → ExecCost → Prop := fun t res c =>
        InputsIntact s₀ t ∧
        c.steps ≤ 14156 + 15000 * rem' ∧
        c.cycles ≤ htVerTreeMaxCycles (htL l) (htHeight l) (htV l) + 13 + htTailCyc rem' ∧
        match res with
        | none => t.pc = VR_PC_ver_fail
        | some topRoot =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) ∧
            t.getReg .x23 = nodeLo0 topRoot ∧
            t.getReg .x24 = nodeLo1 topRoot
      refine (SimRun.bind (SimRun.steps_then hPreScan hscan) (m₂ := 14156 + 15000 * rem')
        (P₂ := fun _ _ _ => PhtB) (fun s5 found _ hP _ => by
        obtain ⟨cS, ⟨hpc5, hregs5, hmem5, _, _, hres5⟩, _, _⟩ := hP
        have hpc5' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 298) := by rw [hpc5]; decide
        have hinv5 : HtInv s₀ ctrsHt s5 := hinv4.of_memEqOutside hmem5 htSafe_scan
        -- HtChk (1 step): beqz a0, ver_fail
        have hstChk : Steps verifyImage s5 1 1 _ :=
          symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s5 hpc5' trivial
        set s6 := vrSymHtChk.res.st.toState s5
          (vrSymHtChk.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 298) - 0x1000#64)) with hs6_def
        have hregs6 : RegsPreserved [] s5 s6 := SymState.regsPreserved vrPresHtChk s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vrMemNilHtChk s5 _
        have hinv6 : HtInv s₀ ctrsHt s6 := hinv5.of_memEq hmem6
        cases found with
        | none =>
          have hs5_a0 : s5.getReg .x10 = 0#64 := hres5
          have hpc6 : s6.pc = VR_PC_ver_fail := by
            simp only [s6, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs5_a0,
              beq_self_eq_true, ↓reduceIte]
            decide
          refine (SimRun.of_steps_val (none : Option Node) hstChk).conseq
            (m₂ := 14156 + 15000 * rem') (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨hinv6.1, by simp; omega, by simp; omega, hpc6⟩
        | some fv =>
          obtain ⟨ctrF, vHt⟩ := fv
          obtain ⟨hs5_a0, hvalidW, hdig5⟩ := hres5
          have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 299) := by
            simp only [s6, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs5_a0,
              show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
            decide
          have hr16 : RegsPreserved htScanClob s1 s6 :=
            (hr14.trans hregs5 (by decide) (by decide)).trans hregs6 (fun _ h => h) (by simp)
          have hs6_3 : s6.getReg .x3 = BitVec.ofNat 64 l := by rw [hr16 .x3 (by decide), hs1_3]
          have hs6_26 : s6.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
            rw [hr16 .x26 (by decide), hs1_26]
          obtain ⟨hobVt, hs7_9, hs7_24, hs7_25⟩ := htCallVt_facts s6 l hllt hs6_3 hs6_26 hinv6.2.1
            (vrSymHtCallVt.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 299) - 0x1000#64))
          -- HtCallVt (4 steps)
          have hstVt : Steps verifyImage s6 4 4 _ :=
            symRun_reloc vrSymHtCallVt vrIndepHtCallVt hsubVt s6 hpc6 hobVt
          set s7 := vrSymHtCallVt.res.st.toState s6
            (vrSymHtCallVt.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 299) - 0x1000#64))
            with hs7_def
          have hregs7 : RegsPreserved [.x9, .x24, .x25] s6 s7 :=
            SymState.regsPreserved vrPresHtCallVt s6 _
          have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilHtCallVt s6 _
          have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 303) := by
            simp only [s7, SymState.toState_pc, vrSymHtCallVt.res, E.eval]; decide
          -- jal ht_ver_tree (1 step)
          have hfJalVt : fetch verifyImage s7 = some (.base (.JAL .x1 0x6d8#21)) := by
            rw [top_fetch_eq 303 _ hjal_vt_code s7 hpc7, decode_jal_hvt]
          have hstJalVt := Steps.of_jal_ra hfJalVt
          set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x6d8#21) with hs8_def
          have hpc8 : s8.pc = VR_PC_ht_ver_tree := by
            change s7.pc + signExtend21 0x6d8#21 = _; rw [hpc7]; decide
          have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 304) := by
            rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]
            decide
          have hs8_r : ∀ r, r ≠ .x1 → s8.getReg r = s7.getReg r := fun r hr => by
            rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
          have hmem8 : ∀ a, s8.getMem a = s6.getMem a := fun a => by
            rw [hs8_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7]
          have hinv8 : HtInv s₀ ctrsHt s8 := hinv6.of_memEq hmem8
          have hr18 : RegsPreserved (.x9 :: .x24 :: .x25 :: htScanClob) s1 s8 :=
            (hr16.trans hregs7 (by decide) (by decide)).trans (regs_jal s7 _ _) (fun _ h => h)
              (by decide)
          have hs8_2 : s8.getReg .x2 = SP_INIT := by
            rw [hr18 .x2 (by decide), hregs1 .x2 (by decide), hsp]
          have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by rw [hr18 .x3 (by decide), hs1_3]
          have hs8_9 : s8.getReg .x9 = BitVec.ofNat 64 l := by rw [hs8_r .x9 (by decide), hs7_9]
          have hs8_18 : s8.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
            rw [hr18 .x18 (by decide), hs1_18]
          have hs8_19 : s8.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
            rw [hr18 .x19 (by decide), hs1_19]
          have hs8_20 : s8.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
            rw [hr18 .x20 (by decide), hs1_20]
          have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (htSigBase l) := by
            rw [hr18 .x21 (by decide), hregs1 .x21 (by decide), hs21]
          have hs8_24 : s8.getReg .x24 = BitVec.ofNat 64 (htL l) := by
            rw [hs8_r .x24 (by decide), hs7_24]
          have hs8_25 : s8.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
            rw [hs8_r .x25 (by decide), hs7_25]
          have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
          have hsigBound : htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := htSigBase_bound l hllt
          have hdig8 : ∀ ci < htL l,
              (s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
            have hL23 : htL l ≤ 23 := by interval_cases l <;> decide
            have hci23 : ci < 23 := by omega
            have hgb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              unfold MachineState.getByte; rw [hmem8, hmem6]
            rw [hgb]
            refine (hdig5 ⟨ci, hci23⟩ hci).trans ?_
            simp [htVf, hci23]
          have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
            (htSigBase l) (htVf vHt) (sliceNodes nodes (htSigBase l) (htL l))
            (sliceNodes nodes (htSigBase l + htL l) (htHeight l))
            (by omega) hhl_ge (by omega) hleaf_lt (sliceNodes_len _ _ _) (sliceNodes_len _ _ _)
            hsigBound (fun ci hci => htVf_le hvalidW ci hci)
            s8 hpc8 hs8_9 hs8_18 hs8_19 hs8_20 hs8_21 hs8_24 hs8_25
            (by rw [hs8_2]; exact sp_init_al)
            (by rw [hs8_2, sp_init_toNat]; unfold MEMORY_BYTES; decide)
            (by rw [hs8_2]; exact sp_init_hi)
            hdig8
            (fun i hi => by
              have hi' : i < htL l := by have h := hi; rwa [sliceNodes_len] at h
              have hklt : htSigBase l + i < TOTAL_NODES := by omega
              rw [sliceNodes_getElem nodes (htSigBase l) (htL l) (by omega) i hi]
              exact hinv8.1.sigNodeAt hklt (hsig₀ ⟨htSigBase l + i, hklt⟩))
            (fun i hi => by
              have hi' : i < htHeight l := by have h := hi; rwa [sliceNodes_len] at h
              have hklt : htSigBase l + htL l + i < TOTAL_NODES := by omega
              rw [sliceNodes_getElem nodes (htSigBase l + htL l) (htHeight l) (by omega) i hi,
                sliceNodes_len nodes (htSigBase l) (htL l)]
              exact hinv8.1.sigNodeAt hklt (hsig₀ ⟨htSigBase l + htL l + i, hklt⟩))
          dsimp only at hvt
          rw [hsumV] at hvt
          have hPrep : Steps verifyImage s5 (1 + 4 + 1) (1 + 4 + 1) s8 :=
            (hstChk.trans hstVt).trans hstJalVt
          have hVtRun := SimRun.steps_then hPrep hvt
          let PhtTail : MachineState → Option Node → ExecCost → Prop := fun t res c =>
            InputsIntact s₀ t ∧
            c.steps ≤ 7 + 15000 * rem' ∧
            c.cycles ≤ 7 + htTailCyc rem' ∧
            match res with
            | none => t.pc = VR_PC_ver_fail
            | some topRoot =>
                t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) ∧
                t.getReg .x23 = nodeLo0 topRoot ∧
                t.getReg .x24 = nodeLo1 topRoot
          refine (SimRun.bind hVtRun (m₂ := 7 + 15000 * rem') (P₂ := fun _ _ _ => PhtTail)
            (fun s9 nextRoot _ ⟨_, ⟨hpc9, hs9_14, hs9_15, hs9_16, hs9_21, hregs9, hmem9, _, _, _, _⟩,
              _, _⟩ _ => by
              have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 304) := by
                rw [hpc9, hs8_ra]; decide
              rw [hs8_2] at hmem9
              have hinv9 : HtInv s₀ ctrsHt s9 := hinv8.of_memEqOutside hmem9 htSafe_vt
              -- HtPost (7 steps)
              have hstPost : Steps verifyImage s9 7 7 _ :=
                symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s9 hpc9' trivial
              set s10 := vrSymHtPost.res.st.toState s9
                (vrSymHtPost.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 304) - 0x1000#64))
                with hs10_def
              have hregs10 : RegsPreserved [.x3, .x4, .x5, .x23, .x24, .x25] s9 s10 :=
                SymState.regsPreserved vrPresHtPost s9 _
              have hmem10 : ∀ a, s10.getMem a = s9.getMem a :=
                SymState.memEq_of_nil vrMemNilHtPost s9 _
              have hinv10 : HtInv s₀ ctrsHt s10 := hinv9.of_memEq hmem10
              have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by
                rw [hregs9 .x3 (by decide), hs8_3]
              have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                rw [hregs9 .x18 (by decide), hs8_18]
              have hs10_23 : s10.getReg .x23 = nodeLo0 nextRoot := by
                simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_14]
              have hs10_24 : s10.getReg .x24 = nodeLo1 nextRoot := by
                simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_15]
              have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (nodeHiBit nextRoot) := by
                simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_16]
              have hs10_3 : s10.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
                simp only [s10, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval,
                  BinOp.eval, hs9_3]
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
              have hs10_4 : s10.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
                simp only [s10, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs9_18]
              cases rem' with
              | zero =>
                have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
                subst hl3
                have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) := by
                  simp only [s10, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs9_3]
                  decide
                unfold ScanSpec.verifyHtScanLoop
                refine (SimRun.of_steps_val (some nextRoot) hstPost).conseq (m₂ := 7 + 15000 * 0)
                  (by omega) ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                exact ⟨hinv10.1, by simp, by simp [htTailCyc], hpc10, hs10_23, hs10_24⟩
              | succ rem'' =>
                have hlt4 : l + 1 < 4 := by unfold D_LAYERS at hlrem; omega
                have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                    show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                    bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                  simp [hlt4]
                have hpc10 : s10.pc = VR_PC_ver_ht_loop := by
                  simp only [s10, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval,
                    BinOp.eval, hs9_3, hslt, ↓reduceIte]
                  decide
                have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                  lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
                have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) nextRoot s10 (by omega) (by omega)
                  htree_lt hpc10
                  (by rw [hregs10 .x2 (by decide), hregs9 .x2 (by decide), hs8_2])
                  hs10_3 hs10_4
                  (by rw [hregs10 .x21 (by decide), hs9_21, htSigBase_step l hllt])
                  hs10_23 hs10_24 hs10_25 hinv10
                refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 7 + 15000 * (rem'' + 1))
                  le_rfl ?_
                rintro t res c ⟨c', ⟨htinp, hst', hcy', hmatch⟩, _, rfl⟩ _
                exact ⟨htinp, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
                  hmatch⟩)).conseq
            (m₂ := 14156 + 15000 * rem') (by omega) ?_
          rintro t res c ⟨s9, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, _, _, hstV, hcyV, _, _⟩, _,
            rfl⟩, _, ⟨htinp, hstT, hcyT, hmatch⟩, _, rfl⟩ _
          refine ⟨htinp, ?_, ?_, hmatch⟩
          · simp only [ExecCost.add] at *; omega
          · simp only [ExecCost.add] at *; omega)).conseq
        (m₂ := 14960 + 15000 * rem') (by omega) ?_
      rintro t res c ⟨s5, found, c1, c2, ⟨cS, ⟨_, _, _, hstS, hcyS, _⟩, _, rfl⟩, _,
        ⟨htinp, hst2, hcy2, hmatch⟩, _, rfl⟩ _
      refine ⟨htinp, ?_, ?_, hmatch⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add] at *; omega)).conseq
      (m₂ := 15000 * (rem' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htinp, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨htinp, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · rw [htTailCyc_succ, hl_eq]
      unfold htLayerCyc
      simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- `ht_init` (`0x13f8`) + 4-layer hypertree scan loop + final PK check. -/
theorem verify_tail_ht_pk (s₀ : MachineState) (pk : PublicKey)
    (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24)
    (hctr : ∀ l : Fin D_LAYERS, (ctrsHt l).toNat % 4 = 0 ∧ (ctrsHt l).toNat + 3 < 2 ^ 24)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (pos : Nat) (hpos : pos < 2 ^ 37) (forestRoot : Node) (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hs23 : s.getReg .x23 = nodeLo0 forestRoot)
    (hs24 : s.getReg .x24 = nodeLo1 forestRoot)
    (hs25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit forestRoot))
    (hinv : HtInv s₀ ctrsHt s) :
    SimRun verifyImage s
      (do
        let topRes ← ScanSpec.verifyHtScanLoop nodes ctrsHt D_LAYERS pos forestRoot
        match topRes with
        | none => pure none
        | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      60008
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 324859) := by
  have hsubInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 254)) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 254 2 (by rw [verifyTopCode_len]; decide)
  have hstI : Steps verifyImage s 2 2 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s
    (vrSymHtInit.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 254) - 0x1000#64)) with hs1_def
  have hregs1 : RegsPreserved [.x3, .x21] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hpc1 : s1.pc = VR_PC_ver_ht_loop := by
    simp only [s1, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hloop := verHtScan_loop s₀ nodes ctrsHt hctr hsig₀ D_LAYERS 0 pos forestRoot s1 (by decide)
    (by simp) hpos hpc1
    (by rw [hregs1 .x2 (by decide), hsp])
    (by simp [s1, vrSymHtInit.res, RegFile.get, E.eval])
    (by rw [hregs1 .x4 (by decide), hs4])
    (by simp [s1, vrSymHtInit.res, RegFile.get, E.eval, htSigBase])
    (by rw [hregs1 .x23 (by decide), hs23])
    (by rw [hregs1 .x24 (by decide), hs24])
    (by rw [hregs1 .x25 (by decide), hs25])
    (hinv.of_memEq hmem1)
  let Ppk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 6
  refine (SimRun.steps_then hstI (SimRun.bind hloop (m₂ := 6) (P₂ := fun _ _ _ => Ppk)
    (fun s2 htRes _ ⟨hinp2, _, _, hmatch2⟩ _ =>
      verify_phase_pk s₀ pk hpk₀ htRes s2 hinp2 hmatch2))).conseq (m₂ := 60008)
    (by unfold D_LAYERS; omega) ?_
  rintro t idealOut c ⟨c', ⟨s2, htRes, c1, c2, ⟨_, _, hcy1, _⟩, _, ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩, _,
    rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  rw [htTailCyc_four] at hcy1
  simp only [ExecCost.add] at hcy1 hcy2 ⊢; omega

/-- Phases 2–4 after the `H_msg` query: `check_hmsg`, ranks, BGS FTS, hypertree scan loop, PK. -/
theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig) (mAns : BitVec 256)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (sH : MachineState)
    (hpcH : sH.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29))
    (hspH : sH.getReg .x2 = SP_INIT)
    (hdigH : DigValid mAns sH)
    (hinvH : HtInv s₀ p.ctrsHt sH)
    (hctr : ∀ l : Fin D_LAYERS, (p.ctrsHt l).toNat % 4 = 0 ∧ (p.ctrsHt l).toNat + 3 < 2 ^ 24)
    (hccapH : CCapTableAt sH) (hdpH : BgsDpTableAt sH) :
    SimRun verifyImage sH
      (match decodeHMsg mAns with
       | none => pure none
       | some gd => do
           let forestRoot ← bgsVerifyFtsM gd p.nodes
           let topRes ← ScanSpec.verifyHtScanLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
           match topRes with
           | none => pure none
           | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      80600
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 415951) := by
  have hjalCh_code : verifyTopCode[29]? = some 0x07d000ef#32 := rfl
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 30)) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 30 1 (by rw [verifyTopCode_len]; decide)
  have hjalEr_code : verifyTopCode[31]? = some 0x109000ef#32 := rfl
  have hsubInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 32)) vrBlkBgsInit :=
    CodeAt.sub codeAt_verifyTop 32 7 (by rw [verifyTopCode_len]; decide)
  have hdig0 : sH.getMem ADDR_DIG = hMsgW0 mAns := by
    have h := hdigH 0 (by decide); simp at h; exact h
  have hdig1 : sH.getMem (ADDR_DIG + 8#64) = hMsgW1 mAns := by
    have h := hdigH 1 (by decide); simp at h; exact h
  have hdig2 : sH.getMem (ADDR_DIG + 16#64) = hMsgW2 mAns := by
    have h := hdigH 2 (by decide); simp at h; exact h
  have hdig3 : sH.getMem (ADDR_DIG + 24#64) = hMsgW3 mAns := by
    have h := hdigH 3 (by decide); simp at h; exact h
  -- jal check_hmsg (1 step) + check_hmsg (≤ 35 steps)
  have hfJalCh : fetch verifyImage sH = some (.base (.JAL .x1 0x87c#21)) := by
    rw [top_fetch_eq 29 _ hjalCh_code sH hpcH, decode_jal_bgs_chk]
  have hstJalCh := Steps.of_jal_ra hfJalCh
  set sC0 := (sH.setReg .x1 (sH.pc + 4#64)).setPC (sH.pc + signExtend21 0x87c#21) with hsC0_def
  have hpcC0 : sC0.pc = VR_PC_bgs_check_hmsg := by
    change sH.pc + signExtend21 0x87c#21 = _; rw [hpcH]; decide
  have hsC0_ra : sC0.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
    rw [hsC0_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
  have hmemC0 : ∀ a, sC0.getMem a = sH.getMem a := memEq_jal sH _ _
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_verify mAns sC0 hpcC0
      (by rw [hmemC0]; exact hdig0) (by rw [hmemC0]; exact hdig2) (by rw [hmemC0]; exact hdig3)
  have hpcC1' : sC1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by rw [hpcC1, hsC0_ra]; decide
  -- HMsgChk (1 step): beqz a0, ver_fail
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (0x1000#64 + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = sH.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans ((hmemCh a).trans (hmemC0 a))
  have hChkAll : Steps verifyImage sH (1 + kCh + 1) (1 + cCh + 1) s7 :=
    Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
  cases hdm : decodeHMsg mAns with
  | none =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = VR_PC_ver_fail := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
      decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (m₂ := 80600) (by omega) ?_
    rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]; omega⟩
  | some gd =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 31) := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    -- jal extract_ranks (1 step) + extract_ranks (88 steps, 142 cycles)
    have hfJalEr : fetch verifyImage s7 = some (.base (.JAL .x1 0x908#21)) := by
      rw [top_fetch_eq 31 _ hjalEr_code s7 hpc7, decode_jal_bgs_er]
    have hstJalEr := Steps.of_jal_ra hfJalEr
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x908#21) with hs8_def
    have hpc8 : s8.pc = VR_PC_bgs_extract_ranks := by
      change s7.pc + signExtend21 0x908#21 = _; rw [hpc7]; decide
    have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by
      rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
    have hmem8 : ∀ a, s8.getMem a = sH.getMem a := fun a => (memEq_jal s7 _ _ a).trans (hmem7 a)
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec codeAt_bgsExtractRanks_verify mAns s8 hpc8
        (by rw [hmem8]; exact hdig2) (by rw [hmem8]; exact hdig3)
    have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by rw [hpc9, hs8_ra]; decide
    -- BgsInit (7 steps)
    have hstInit : Steps verifyImage s9 7 7 _ :=
      symRun_reloc vrSymBgsInit vrIndepBgsInit hsubInit s9 hpc9' trivial
    set s10 := vrSymBgsInit.res.st.toState s9
      (vrSymBgsInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 32) - 0x1000#64)) with hs10_def
    have hregs10 : RegsPreserved [.x4, .x5, .x6, .x8, .x20, .x27] s9 s10 :=
      SymState.regsPreserved vrPresBgsInit s9 _
    have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilBgsInit s9 _
    have hpc10 : s10.pc = VR_PC_ver_bgs_layer := by
      simp only [s10, SymState.toState_pc, vrSymBgsInit.res, E.eval]; decide
    have hm89 : ∀ a : Word, (a.toNat < 0x1330 ∨ 0x1340 ≤ a.toNat) → s9.getMem a = sH.getMem a :=
      fun a ha => (hmem9 a (fun rng hrng => by
        simp only [bgsExtractRanksMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
        subst hrng; exact ha)).trans (hmem8 a)
    have hdig9_0 : s9.getMem 4672#64 = hMsgW0 mAns := by
      rw [hm89 4672#64 (by decide)]; exact hdig0
    have hdig9_1 : s9.getMem 4680#64 = hMsgW1 mAns := by
      rw [hm89 4680#64 (by decide)]; exact hdig1
    have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
    have hs10_4 : s10.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, BinOp.eval,
        hdig9_0, hsh27]
      rw [hMsgW0_shr27, (decodeHMsg_fields hdm).1]
    have hs10_27 : s10.getReg .x27 = hMsgW1 mAns := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, hdig9_1]
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (BGS_R - 1) := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval, BGS_R]
    have hs10_20 : s10.getReg .x20 = 0#64 := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval]
    -- memory invariants at s10
    have hinv8 : HtInv s₀ p.ctrsHt s8 := hinvH.of_memEq hmem8
    have hinv10 : HtInv s₀ p.ctrsHt s10 :=
      (hinv8.of_memEqOutside hmem9 htSafe_er).of_memEq hmem10
    have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      unfold bgsExtractRanksMem; decide
    have hccap10 : CCapTableAt s10 :=
      ccap_of_memEq (ccap_of_memEqOutside (ccap_of_memEq hccapH hmem8) hmem9 hal_er
        (by unfold bgsExtractRanksMem; decide)) hmem10
    have hdp10 : BgsDpTableAt s10 :=
      dp_of_memEq (dp_of_memEqOutside (dp_of_memEq hdpH hmem8) hmem9 hal_er
        (by unfold bgsExtractRanksMem; decide)) hmem10
    have hranks10 : RanksAt mAns s10 := fun idx => by
      unfold MachineState.getHalfword; rw [hmem10]; exact hranks9 idx
    have hnodes10 : ∀ k : Fin TOTAL_NODES, SigNodeAt s10 k.val (p.nodes k) := fun k =>
      hinv10.1.sigNodeAt k.isLt (hsig₀ k)
    have hr_H10 : RegsPreserved [.x1, .x4, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x27, .x28, .x29, .x30,
        .x31] sH s10 := by
      have a : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH sC1 :=
        (regs_jal sH _ _).trans hregsCh (by decide) (by decide)
      have b : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH s8 :=
        (a.trans hregs7 (fun _ h => h) (by simp)).trans (regs_jal s7 _ _) (fun _ h => h) (by decide)
      have c : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] sH s9 :=
        b.trans hregs9 (by decide) (by decide)
      exact c.trans hregs10 (by decide) (by decide)
    have hfts := verBgsFts_simRun mAns gd hdm p.nodes s10 hpc10 hs10_4 hs10_8 hs10_20 hs10_27
      hnodes10 hccap10 hdp10 hranks10
    have hPreSteps : Steps verifyImage sH (1 + kCh + 1 + 1 + 88 + 7) (1 + cCh + 1 + 1 + 142 + 7) s10 :=
      Steps.of_eq (((hChkAll.trans hstJalEr).trans hst9).trans hstInit) (by omega) (by omega)
    let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 324859
    refine (SimRun.steps_then hPreSteps (SimRun.bind hfts (m₂ := 60008) (P₂ := fun _ _ _ => Ptail)
      (fun s11 forestRoot _ ⟨hpc11, hs11_23, hs11_24, hs11_25, hrt11, hmt11, _, _⟩ _ =>
        verify_tail_ht_pk s₀ pk p.nodes p.ctrsHt hctr hsig₀ hpk₀ gd.pos.toNat gd.pos.isLt forestRoot s11
          hpc11
          (by rw [hrt11 .x2 (by decide), hr_H10 .x2 (by decide), hspH])
          (by rw [hrt11 .x4 (by decide), hs10_4])
          hs11_23 hs11_24 hs11_25
          (hinv10.of_memEqOutside hmt11 htSafe_bgsLayer)))).conseq (m₂ := 80600) (by omega) ?_
    rintro t idealOut c ⟨c', ⟨s11, fr, c1, c2, ⟨_, _, _, _, _, _, _, hcy1⟩, _, ⟨hf, hx5, hout, hcy2⟩, _,
      rfl⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add] at hcy1 hcy2 ⊢; omega

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
