import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.WidthMerklePair
import ShrincsGolfCandidate.Bgs4.Machine.SignProof
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftMirror
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthMerkleLevel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private LowMemEq.of_memEqOutside MemAlignedEqOutside.of_writeSigNode MemAlignedEqOutside.trans SigPrefixInv.append_one SigPrefixInv.of_lowMemEq sgBlkULvlMid sgBlkULvlNext sgBlkULvlPre sgIndepULvlMid sgIndepULvlNext sgIndepULvlPre sgMemNilULvlMid sgMemNilULvlNext sgMemNilULvlPre sgPresULvlMid sgPresULvlNext sgPresULvlPre uLvlClob uPairMem uPair_accessValid from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable [g : WidthLift.Gate WidthHooks.signMirror 0x1264#64]
include g
theorem run (skSeed r : BitVec 128) (pos : Nat) (hpos : pos < 2 ^ 37) :
    ∀ (rem h idx : Nat) (cur auth prevSig : List Node) (s : MachineState),
      1 ≤ rem → h + rem = BGS_U → cur.length = 2 ^ rem → idx < 2 ^ rem →
      auth.length = h → prevSig.length = BGS_OTREE_SIG_BASE + h →
      s.pc = SG_PC_sign_u_level →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 (2 ^ rem) →
      s.getReg .x18 = ADDR_RNEXT →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      RootBufAt ADDR_RNEXT cur s →
      SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h) prevSig s →
      WidthLift.Run WidthImages.signImage s (bgsMerkleReduceM pos rem h idx cur auth) (300 * rem + 45 * 2 ^ rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) ∧
          t.getMem ADDR_RNEXT = nodeLo0 res.1 ∧
          t.getMem (ADDR_RNEXT + 8#64) = nodeLo1 res.1 ∧
          t.getMem (ADDR_RNEXT + 16#64) = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          SigPrefixInv skSeed r FTS_NODES (prevSig ++ res.2.drop h) t ∧
          res.2.length = BGS_U ∧
          (∀ j < h, res.2[j]? = auth.reverse[j]?) ∧
          RegsPreserved uLvlClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s t ∧
          cost.steps ≤ 300 * rem + 45 * 2 ^ rem ∧
          cost.cycles ≤ 300 * rem + (45 + ORACLE_QUERY_RISCV_CYCLES) * 2 ^ rem) := by
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_u_level sgBlkULvlPre := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubMid : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 120)) sgBlkULvlMid :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubNext : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 167)) sgBlkULvlNext :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hjal_wsn : signTopCode[119]? = some 0x055000ef#32 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro h idx cur auth prevSig s _ hhr hcur hidx hauth hprev hpc hx4 hx8 hx9 hx18 hx19 hbuf hsig
    have hpow_le : 2 ^ (rem' + 1) ≤ 64 := by
      have : rem' + 1 ≤ 6 := by unfold BGS_U at hhr; omega
      exact Nat.pow_le_pow_right (by decide) this
    have hpow_half : 2 ^ (rem' + 1) = 2 * 2 ^ rem' := by rw [pow_succ, Nat.mul_comm]
    have hhalf_ge : 1 ≤ 2 ^ rem' := Nat.one_le_pow rem' 2 (by decide)
    have hhalf_le : 2 ^ rem' ≤ 32 := by omega
    have hsib_lt : (idx ^^^ 1) < 2 ^ (rem' + 1) :=
      Nat.xor_lt_two_pow hidx (Nat.one_lt_pow (by omega) (by decide))
    have hsib_xor : (BitVec.ofNat 64 idx ^^^ 1#64) = BitVec.ofNat 64 (idx ^^^ 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
          bv_ofNat_toNat_of_lt (by omega)]
    have hsib_addr : ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) =
        ADDR_RNEXT + BitVec.ofNat 64 (32 * (idx ^^^ 1)) := by
      rw [hsib_xor, bv_ofNat_shl]; congr 2; omega
    have hsib_off : ∀ c : Nat, (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5)) + BitVec.ofNat 64 c =
        ADDR_RNEXT + BitVec.ofNat 64 (32 * (idx ^^^ 1) + c) := fun c => by
      rw [hsib_addr, BitVec.add_assoc, bv_ofNat_add]
    -- 1. sgBlkULvlPre (7 steps)
    have hoblPre : sgSymULvlPre.res.obligs s := by
      have hv0 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5)) 8 = true := by
        rw [hsib_addr]; exact uPair_accessValid _ (by omega) (by omega)
      have hv8 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) + 8#64) 8 = true := by
        rw [hsib_off 8]; exact uPair_accessValid _ (by omega) (by omega)
      have hv16 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) + 16#64) 8 = true := by
        rw [hsib_off 16]; exact uPair_accessValid _ (by omega) (by omega)
      simp only [Result.obligs, sgSymULvlPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx18, hx19, hsh5, BitVec.add_zero, hv0, hv8, hv16]
      decide
    have hstPre : Steps WidthImages.signImage s 7 7 _ :=
      symRun_reloc sgSymULvlPre sgIndepULvlPre hsubPre s hpc hoblPre
    set s1 := sgSymULvlPre.res.st.toState s (sgSymULvlPre.res.pc.eval s + (SG_PC_sign_u_level - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 119) := by
      simp only [s1, SymState.toState_pc, sgSymULvlPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_u_level 0x1c#64
    have hregs1 : RegsPreserved [.x5, .x10, .x14, .x15, .x16] s s1 := SymState.regsPreserved sgPresULvlPre s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilULvlPre s _
    -- 2. jal ra, write_sig_node (1 step) + writeSigNode_spec
    have hfJalW : fetch WidthImages.signImage s1 = some (.base (.JAL .x1 0x854#21)) := by
      exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x11dc#64 [0x055000ef#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
    have hstJalW := Steps.of_jal_ra hfJalW
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x854#21)
    have hpc2 : s2.pc = SG_PC_write_sig_node := by
      change s1.pc + signExtend21 0x854#21 = _; rw [hpc1]; decide
    have hsib_nd : cur.getD (idx ^^^ 1) 0 = cur[idx ^^^ 1]'(by omega) := by
      simp [List.getElem?_eq_getElem (by omega : idx ^^^ 1 < cur.length)]
    set sib := cur.getD (idx ^^^ 1) 0
    have hsib_mem := hbuf.2 (idx ^^^ 1) (by omega)
    rw [← hsib_nd] at hsib_mem
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval, hx8,
        show (56#64 : Word) = BitVec.ofNat 64 BGS_OTREE_SIG_BASE by rfl, bv_ofNat_add, Nat.add_comm]
    have hs2_a4 : s2.getReg .x14 = nodeLo0 sib := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_addr]
      exact hsib_mem.1
    have hs2_a5 : s2.getReg .x15 = nodeLo1 sib := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_off 8]
      exact hsib_mem.2.1
    have hs2_a6 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_off 16]
      exact hsib_mem.2.2
    have hidx_lt_tot : BGS_OTREE_SIG_BASE + h < TOTAL_NODES := by
      unfold BGS_OTREE_SIG_BASE BGS_U TOTAL_NODES at *; omega
    obtain ⟨s3, hstW, hpc3, hregsW, hm3_0, hm3_8, hbit3, hout3⟩ :=
      writeSigNode_spec (image:=WidthImages.signImage) (CodeAt.of_take (by decide) (by decide) (by decide) (by decide)) (BGS_OTREE_SIG_BASE + h) hidx_lt_tot sib s2 hpc2
        hs2_a0 hs2_a4 hs2_a5 hs2_a6
    have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 120) := by
      rw [hpc3]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hmem_s_s2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    have hsig3 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s3 :=
      SigPrefixInv.append_one (SigPrefixInv.of_lowMemEq hsig (fun a _ => hmem_s_s2 a)) hidx_lt_tot hm3_0 hm3_8 hbit3 hout3
    have hma_s_s3 : MemAlignedEqOutside [(0x0050, 0x0c00)] s s3 := fun a hal hlt hr =>
      (MemAlignedEqOutside.of_writeSigNode hidx_lt_tot hout3 a hal hlt hr).trans (hmem_s_s2 a)
    -- 3. sgBlkULvlMid (2 steps): s1 >>>= 1, gp = 0
    have hstMid : Steps WidthImages.signImage s3 2 2 _ :=
      symRun_reloc sgSymULvlMid sgIndepULvlMid hsubMid s3 hpc3' trivial
    set s4 := sgSymULvlMid.res.st.toState s3
      (sgSymULvlMid.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 120) - 0x1000#64))
    have hpc4 : s4.pc = SG_PC_sign_u_pair := by
      simp only [s4, SymState.toState_pc, sgSymULvlMid.res, E.eval]; decide
    have hregsMid : RegsPreserved [.x3, .x9] s3 s4 := SymState.regsPreserved sgPresULvlMid s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilULvlMid s3 _
    have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28] s s3 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r12 : RegsPreserved [.x1, .x5, .x10, .x14, .x15, .x16] s s2 :=
        hregs1.trans r2 (by decide) (by decide)
      exact r12.trans hregsW (by decide) (by decide)
    have hregs_s_s4_keep : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x14, .x15, .x16, .x28] s s4 :=
      hregs_s_s3.trans hregsMid (by decide) (by decide)
    have hregs_s_s4 : RegsPreserved uLvlClob s s4 :=
      hregs_s_s4_keep.mono (by decide)
    have hma_s_s4 : MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s s4 := fun a hal hlt hr =>
      (hmem4 a).trans (hma_s_s3 a hal hlt (fun r' hr' => by simp at hr'; subst hr'; exact hr _ (by simp)))
    have hsig4 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s4 :=
      SigPrefixInv.of_lowMemEq hsig3 (fun a _ => hmem4 a)
    set kw := if nodeHi sib then 16 else 6
    have hkw_le : kw ≤ 16 := by dsimp only [kw]; split_ifs <;> omega
    have hStepPre : Steps WidthImages.signImage s (10 + kw) (10 + kw) s4 :=
      Steps.of_eq (((hstPre.trans hstJalW).trans hstW).trans hstMid) (by omega) (by omega)
    have hs4_x9 : s4.getReg .x9 = BitVec.ofNat 64 (2 ^ rem') := by
      simp only [s4, SymState.toState_getReg, sgSymULvlMid.res, RegFile.get, E.eval, BinOp.eval, hsh1]
      rw [hregs_s_s3 .x9 (by decide), hx9, bv_ofNat_shr (by omega), hpow_half]
      simp
    have hbuf4 : ∀ j (hj : j < cur.length),
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j))) = nodeLo0 cur[j] ∧
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j) + 8)) = nodeLo1 cur[j] ∧
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j) + 16)) = BitVec.ofNat 64 (nodeHiBit cur[j]) := by
      intro j hj
      have hkeep : ∀ off : Nat, off < 0x800 → off % 8 = 0 →
          s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) = s.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) := fun off hoff hal => by
        rw [hmem4]
        apply hma_s_s3
        · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        · intro r' hr'; simp at hr'; subst hr'; right
          rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
      have hb := hbuf.2 j hj
      simp only [Nat.mul_zero, Nat.zero_add]
      exact ⟨(hkeep _ (by omega) (by omega)).trans hb.1,
             (hkeep _ (by omega) (by omega)).trans hb.2.1,
             (hkeep _ (by omega) (by omega)).trans hb.2.2⟩
    -- 4. WidthMerklePair.run
    have hPairRun := WidthLift.Run.steps_then hStepPre
      (WidthMerklePair.run pos h (2 ^ rem') hpos (by unfold BGS_U at hhr; omega) ⟨hhalf_ge, hhalf_le⟩
        (2 ^ rem') 0 cur [] s4 hhalf_ge (Nat.zero_add _) rfl (by omega) hpc4
        (by rw [hregs_s_s4_keep .x4 (by decide), hx4])
        (by rw [hregs_s_s4_keep .x8 (by decide), hx8])
        hs4_x9
        (by rw [hregs_s_s4_keep .x18 (by decide), hx18])
        (by simp [s4, sgSymULvlMid.res, RegFile.get, E.eval])
        (fun _ hk => by omega) hbuf4)
    unfold bgsMerkleReduceM
    refine (WidthLift.Run.bind hPairRun
      (m₂ := 4 + (300 * rem' + 45 * 2 ^ rem'))
      (P₂ := fun _ _ _ (t : MachineState) (res : Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) ∧
        t.getMem ADDR_RNEXT = nodeLo0 res.1 ∧
        t.getMem (ADDR_RNEXT + 8#64) = nodeLo1 res.1 ∧
        t.getMem (ADDR_RNEXT + 16#64) = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        SigPrefixInv skSeed r FTS_NODES (prevSig ++ res.2.drop h) t ∧
        res.2.length = BGS_U ∧
        (∀ j < h, res.2[j]? = auth.reverse[j]?) ∧
        RegsPreserved uLvlClob s4 t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s4 t ∧
        c.steps ≤ 4 + (300 * rem' + 45 * 2 ^ rem') ∧
        c.cycles ≤ 4 + (300 * rem' + (45 + ORACLE_QUERY_RISCV_CYCLES) * 2 ^ rem'))
      (fun s5 nxt cPair ⟨cP, ⟨hpc5, hlenNxt, hbuf5, hregs5, hmem5, hstP, hcyP⟩, _, _⟩ _ => by
        -- 5. sgBlkULvlNext (4 steps): s3 >>>= 1, s0++, blt s0, 6, sign_u_level
        have hstNext : Steps WidthImages.signImage s5 4 4 _ :=
          symRun_reloc sgSymULvlNext sgIndepULvlNext hsubNext s5 hpc5 trivial
        set s6 := sgSymULvlNext.res.st.toState s5
          (sgSymULvlNext.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 167) - 0x1000#64))
        have hregsNext : RegsPreserved [.x5, .x8, .x19] s5 s6 := SymState.regsPreserved sgPresULvlNext s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilULvlNext s5 _
        have hs5_x8 : s5.getReg .x8 = BitVec.ofNat 64 h := by
          rw [hregs5 .x8 (by decide), hregs_s_s4_keep .x8 (by decide), hx8]
        have hs5_x19 : s5.getReg .x19 = BitVec.ofNat 64 idx := by
          rw [hregs5 .x19 (by decide), hregs_s_s4_keep .x19 (by decide), hx19]
        have hregs_s4_s6 : RegsPreserved uLvlClob s4 s6 :=
          hregs5.trans hregsNext (by decide) (by decide)
        have hlow_s4_s6 : LowMemEq s4 s6 := fun a ha =>
          (hmem6 a).trans (LowMemEq.of_memEqOutside hmem5 (fun r' hr' => by
            simp [uPairMem] at hr'; rcases hr' with rfl | rfl | rfl <;> decide) a ha)
        have hma_s4_s6 : MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s4 s6 := fun a hal hlt hr =>
          (hmem6 a).trans (hmem5 a (fun r' hr' => hr r' (by simp [hr'])))
        have hsig6 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s6 :=
          SigPrefixInv.of_lowMemEq hsig4 hlow_s4_s6
        have hbuf6 : RootBufAt ADDR_RNEXT nxt s6 :=
          ⟨hbuf5.1, fun i hi => by
            have hb := hbuf5.2 i hi
            exact ⟨(hmem6 _).trans hb.1, (hmem6 _).trans hb.2.1, (hmem6 _).trans hb.2.2⟩⟩
        have hslt : BitVec.slt (BitVec.ofNat 64 h + 1#64) 6#64 = decide (h + 1 < 6) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
              show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
          exact bv_ofNat_slt (by unfold BGS_U at hhr; omega) (by decide)
        cases rem' with
        | zero =>
          have hge : ¬ (h + 1 < 6) := by unfold BGS_U at hhr; omega
          have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) := by
            simp only [s6, SymState.toState_pc, sgSymULvlNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs5_x8, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 167)) 0x10#64
          dsimp only [bgsMerkleReduceM]
          refine (WidthLift.Run.of_steps_val (nxt.headD 0, (sib :: auth).reverse) hstNext).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          have hnxt0 : nxt.headD 0 = nxt[0]'(by omega) := by cases nxt with | nil => simp at hlenNxt | cons _ _ => rfl
          have hbuf0 := hbuf6.2 0 (by omega)
          simp only [Nat.mul_zero, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hbuf0
          have hdrop : (sib :: auth).reverse.drop h = [sib] := by
            simp [List.reverse_cons, hauth]
          have htot : BGS_OTREE_SIG_BASE + h + 1 = FTS_NODES := by
            unfold BGS_OTREE_SIG_BASE BGS_U FTS_NODES at *; omega
          refine ⟨hpc6,
            by rw [hnxt0]; exact hbuf0.1,
            by rw [hnxt0]; exact hbuf0.2.1,
            by rw [hnxt0]; exact hbuf0.2.2,
            by rw [hdrop, ← htot]; exact hsig6,
            by simp [hauth]; unfold BGS_U at hhr ⊢; omega,
            fun j hj => by
              rw [List.reverse_cons, List.getElem?_append_left (by simp [hauth]; exact hj)],
            hregs_s4_s6, hma_s4_s6, by simp, by simp⟩
        | succ rem'' =>
          have hlt : h + 1 < 6 := by unfold BGS_U at hhr; omega
          have hpc6 : s6.pc = SG_PC_sign_u_level := by
            simp only [s6, SymState.toState_pc, sgSymULvlNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs5_x8, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hs6_x8 : s6.getReg .x8 = BitVec.ofNat 64 (h + 1) := by
            simp only [s6, SymState.toState_getReg, sgSymULvlNext.res, RegFile.get, E.eval, BinOp.eval,
              hs5_x8, bv_ofNat_add]
          have hs6_x19 : s6.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
            simp only [s6, SymState.toState_getReg, sgSymULvlNext.res, RegFile.get, E.eval, BinOp.eval,
              hs5_x19, hsh1, bv_ofNat_shr (by omega : idx < 2 ^ 64)]
            simp
          have hrec := ih (h + 1) (idx / 2) nxt (sib :: auth) (prevSig ++ [sib]) s6
            (by omega) (by omega) hlenNxt (by rw [hpow_half] at hidx; omega)
            (by simp [hauth]) (by simp [hprev]; omega) hpc6
            (by rw [hregs_s4_s6 .x4 (by decide), hregs_s_s4_keep .x4 (by decide), hx4])
            hs6_x8
            (by rw [hregsNext .x9 (by decide), hregs5 .x9 (by decide), hs4_x9])
            (by rw [hregs_s4_s6 .x18 (by decide), hregs_s_s4_keep .x18 (by decide), hx18])
            hs6_x19 hbuf6 (by simpa [Nat.add_assoc] using hsig6)
          refine (WidthLift.Run.steps_then hstNext hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta, hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          have hdrop_eq : (prevSig ++ [sib]) ++ res.2.drop (h + 1) = prevSig ++ res.2.drop h := by
            have hgeth : res.2[h]'(by rw [htlen]; unfold BGS_U at hhr ⊢; omega) = sib := by
              have h1 := hta h (by omega)
              rw [List.getElem?_eq_getElem (by rw [htlen]; unfold BGS_U at hhr ⊢; omega),
                  List.reverse_cons, List.getElem?_append_right (by simp [hauth])] at h1
              simp [hauth] at h1
              exact h1
            rw [List.append_assoc]; congr 1
            have hcons : res.2[h]'(by rw [htlen]; unfold BGS_U at hhr ⊢; omega) :: res.2.drop (h + 1) = res.2.drop h :=
              List.cons_getElem_drop_succ
            rw [hgeth] at hcons
            simpa using hcons
          refine ⟨htpc, htr0, htr1, htr2, by rwa [← hdrop_eq], htlen, fun j hj => ?_,
            hregs_s4_s6.trans hregs' (fun _ h => h) (fun _ h => h),
            MemAlignedEqOutside.trans hma_s4_s6 hma',
            by simp [WidthLift.plain,ExecCost.add]; omega,
            by simp [WidthLift.plain,ExecCost.add]; omega⟩
          have h1 := hta j (by omega)
          rwa [List.reverse_cons, List.getElem?_append_left (by simp [hauth]; exact hj)] at h1)).conseq
            (by rw [hpow_half]; omega) ?_
    rintro t res cost ⟨s5, nxt, cPair, c2, ⟨cP, ⟨_, _, _, _, _, hstP, hcyP⟩, _, rfl⟩, _,
      ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta, hregs2, hma2, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta,
      hregs_s_s4.trans hregs2 (fun _ h => h) (fun _ h => h),
      MemAlignedEqOutside.trans hma_s_s4 hma2,
      by simp only [WidthLift.plain,ExecCost.add] at *; rw [hpow_half]; omega,
      by simp only [WidthLift.plain,ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *; rw [hpow_half]; omega⟩


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthMerkleLevel
