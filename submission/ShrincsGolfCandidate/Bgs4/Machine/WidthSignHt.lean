import ShrincsGolfCandidate.Bgs4.Machine.WidthSignTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private packHWotsBase_eq_or bv_ofNat_and_mask sgBlkHtPre sgBlkHWotsOk0 sgBlkHWotsOk1 sgBlkHtNext sgIndepHtPre sgIndepHWotsOk0 sgIndepHWotsOk1 sgIndepHtNext sgPresHtPre sgPresHWotsOk0 sgPresHWotsOk1 sgPresHtNext sgMemNilHWotsOk1 sgMemNilHtNext MemAlignedEqOutside.of_memEqOutside hwotsLoopMem signHWots_loop htBuildTreeMem htSigBase_le_total htMaxCtr_le_24 htHeight_le_10 ctrTable_of_aligned htParams_of_aligned ctrTable_of_high htParams_of_high from ShrincsGolfCandidate.Bgs4.Machine.SignProof
open private SigPrefixInv.of_lowMemEq SigPrefixInv.append_block from ShrincsGolfCandidate.Bgs4.Machine.SignProof
open private flags_high from ShrincsGolfCandidate.Bgs4.Machine.WidthSignWots
open private htRemPosBound_le_pow37 htRemPosBound_step from ShrincsGolfCandidate.Bgs4.Budgets
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
variable [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+148#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+496#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+740#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64)]
theorem run (skSeed r : BitVec 128) (ctrFts : Nat) :
    ∀ (rem remPos : Nat) (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24)) (fs : List Bool) (s : MachineState),
      1 ≤ rem → rem ≤ D_LAYERS → remPos < Budgets.htRemPosBound (D_LAYERS-rem) →
      s.pc = SG_PC_sign_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 (D_LAYERS - rem) →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      HtParamsTableAt s →
      SigPrefixInv skSeed r (htSigBase (D_LAYERS - rem)) sigNodes s →
      CtrTableInv ctrFts (D_LAYERS - rem) ctrs s →
      fs.length=htSigBase (D_LAYERS-rem) → WidthRoute.SignFlags fs s →
      SimRun WidthImages.signImage s (WidthBudget.signLayers WidthPublic.signPlan skSeed rem remPos curRoot ((sigNodes,ctrs.reverse),fs))
        (stepBound rem) (fun t res cost=>cost.steps≤stepBound rem ∧ cost.cycles≤cycleBound rem ∧ Finish skSeed r ctrFts t res) := by
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_ht_loop sgBlkHtPre := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubOk0 : CodeAt WidthImages.signImage SG_PC_sign_hwots_ok sgBlkHWotsOk0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubOk1 : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 227)) sgBlkHWotsOk1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubNext : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 234)) sgBlkHtNext := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro remPos curRoot sigNodes ctrs fs s _ hrem_le hposition hpc hsp hgp htp hs7 hs8 hs9 hht hsig hctr fsize flags
    set l := D_LAYERS - (rem' + 1)
    have hl : l < D_LAYERS := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
    have hpos := lt_of_lt_of_le hposition (htRemPosBound_le_pow37 l)
    have ht_next : remPos / 2^htHeight l < Budgets.htRemPosBound (l+1) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [Nat.mul_comm,←htRemPosBound_step l hl]
      exact hposition
    have trsize : remPos / 2^htHeight l < 2^htTreeBits l := by
      rw [←show Budgets.htRemPosBound (l+1)=2^htTreeBits l from
        (by decide : ∀ i : Fin D_LAYERS,Budgets.htRemPosBound (i.val+1)=2^htTreeBits i.val) ⟨l,hl⟩]
      exact ht_next
    have hctrs_len : ctrs.length = l := hctr.hlen
    have hhl_le : htHeight l ≤ 10 := htHeight_le_10 l
    have hpow_le : 2 ^ htHeight l ≤ 1024 := Nat.pow_le_pow_right (by decide) hhl_le
    set leaf := remPos % 2 ^ htHeight l
    set tree := remPos / 2 ^ htHeight l
    have hleaf_lt_pow : leaf < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
    have hleaf_lt : leaf < 1024 := lt_of_lt_of_le hleaf_lt_pow hpow_le
    have htree_lt : tree < 2 ^ 37 := lt_of_le_of_lt (Nat.div_le_self _ _) hpos
    -- 1. sgBlkHtPre (30 steps)
    have hbase_ht_off : ∀ off : Nat,
        (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (0x2c00 + off) =
          ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off := fun off => by
      rw [bv_ofNat_shl, show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl,
          bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
    have hht0 : (BitVec.ofNat 64 l <<< 7) + 0x2c00#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
      have h := hbase_ht_off 0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
    have hht8 : (BitVec.ofNat 64 l <<< 7) + 0x2c08#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 8#64 :=
      hbase_ht_off 8
    have hht16 : (BitVec.ofNat 64 l <<< 7) + 0x2c10#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 16#64 :=
      hbase_ht_off 16
    have hht64 : (BitVec.ofNat 64 l <<< 7) + 0x2c40#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 :=
      hbase_ht_off 64
    have hht72 : (BitVec.ofNat 64 l <<< 7) + 0x2c48#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 72#64 :=
      hbase_ht_off 72
    have hht_av : ∀ off : Nat, off ≤ 72 → off % 8 = 0 →
        accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (0x2c00 + off)) 8 = true := fun off hoff hal => by
      rw [hbase_ht_off off, show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; unfold D_LAYERS at hl; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; omega)
    have hv0 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c00#64) 8 = true := hht_av 0 (by omega) rfl
    have hv8 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c08#64) 8 = true := hht_av 8 (by omega) rfl
    have hv16 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c10#64) 8 = true := hht_av 16 (by omega) rfl
    have hv64 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c40#64) 8 = true := hht_av 64 (by omega) rfl
    have hv72 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c48#64) 8 = true := hht_av 72 (by omega) rfl
    have hoblPre : sgSymHtPre.res.obligs s := by
      simp only [Result.obligs, sgSymHtPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hgp, hsh7, hv0, hv8, hv16, hv64]
      decide
    have hstPre : Steps WidthImages.signImage s 30 30 _ :=
      symRun_reloc sgSymHtPre sgIndepHtPre hsubPre s hpc hoblPre
    set s1 := sgSymHtPre.res.st.toState s
      (sgSymHtPre.res.pc.eval s + (SG_PC_sign_ht_loop - 0x1000#64))
    have hpc1 : s1.pc = SG_PC_sign_hwots_loop := by
      simp only [s1, SymState.toState_pc, sgSymHtPre.res, E.eval]; decide
    have hregsPre : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27] s s1 :=
      SymState.regsPreserved sgPresHtPre s _
    have hmemPre : MemEqOutside [(0x1008, 0x1040)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1008, 0x1040) (by simp)
      simp only [sgSymHtPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval]; intro heq; rw [heq] at h1; revert h1; decide)
    have hht_l := hht l hl
    have hhl_mod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hs1_s3 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht0]
      exact hht_l.1
    have hs1_s10 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht8]
      exact hht_l.2.1
    have hs1_s11 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
      have hw_pos : 1 ≤ htW l := by unfold D_LAYERS at hl; interval_cases l <;> decide
      have hw_lt : htW l < 2 ^ 64 := by unfold D_LAYERS at hl; interval_cases l <;> decide
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht16,
        hht_l.2.2.1]
      have h := bv_ofNat_add_neg1 (n := htW l - 1) (by omega)
      rwa [Nat.sub_add_cancel hw_pos] at h
    have hs1_s5 : s1.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht64]
      exact hht_l.2.2.2.2.2.2.2.2.1
    have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, htp, hsh7,
        hht0, hht_l.1, hhl_mod]
      exact bv_ofNat_and_mask remPos (htHeight l) (by omega) hhl_le
    have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, htp, hsh7,
        hht0, hht_l.1, hhl_mod]
      exact bv_ofNat_shr (by omega)
    have hs1_s1 : s1.getReg .x9 = packHWotsBase l leaf curRoot := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval,
        hgp, htp, hs9, hsh7, hsh8, hsh12, hsh48, hht0, hht_l.1, hhl_mod]
      rw [bv_ofNat_and_mask remPos (htHeight l) (by omega) hhl_le]
      exact packHWotsBase_eq_or l leaf curRoot (by unfold D_LAYERS at hl; exact hl) hleaf_lt
    have hs1_s0 : s1.getReg .x8 = 0#64 := by simp [s1, sgSymHtPre.res, RegFile.get, E.eval]
    have htail1 : HbufHWotsTail tree curRoot s1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s1, SymState.toState_getMem, sgSymHtPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hgp, htp, hsh7, hht0, hht_l.1, hhl_mod]
        exact bv_ofNat_shr (by omega)
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs7]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs8]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    have hht1 : HtParamsTableAt s1 :=
      htParams_of_aligned hht (MemAlignedEqOutside.of_memEqOutside hmemPre) (fun r' hr' => by simp at hr'; subst hr'; right; omega)
    -- 2. signHWots_loop
    have hmax_pos : 1 ≤ htMaxCtr l := by unfold htMaxCtr htCtrBits; split_ifs <;> decide
    have hmax_le : htMaxCtr l ≤ 2 ^ 24 := htMaxCtr_le_24 l
    have fsmax : fs.length≤184 := by rw [fsize]; exact (by decide : ∀ i : Fin D_LAYERS,htSigBase i.val≤184) ⟨l,hl⟩
    have fs1 : WidthRoute.SignFlags fs s1 := flags_high fsmax (fun a ha => hmemPre a (by intro p mp;simp at mp;subst p;right;omega)) flags
    have hWots := WidthSignWots.run fs l tree leaf curRoot hl hleaf_lt fsize (htMaxCtr l) 0 s1
      hmax_pos (Nat.zero_add _) hpc1
      (by rw [hregsPre .x3 (by decide), hgp])
      hs1_s0 hs1_s1 hs1_s5 hht1 htail1 fs1
    have hRunWots := SimRun.steps_then hstPre hWots
    unfold WidthBudget.signLayers
    dsimp only
    refine (SimRun.bind hRunWots
      (m₂ := treeLimit + 25 + stepBound rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option WidthPublic.Acc) (c : ExecCost) =>
        c.steps ≤ treeLimit + 25 + stepBound rem' ∧
        c.cycles ≤ treeLimit + 25 + cycleBound rem' ∧
        Finish skSeed r ctrFts t res)
      (fun s2 found c1 ⟨_, ⟨_, _, hmatch⟩, _, _⟩ _ => by
        cases found with
        | none =>
          dsimp only at hmatch ⊢
          refine (SimRun.of_steps_val (none : Option WidthPublic.Acc) (Steps.refl s2)).conseq (by omega) ?_
          rintro t res c ⟨rfl,rfl,rfl⟩ _
          exact ⟨Nat.zero_le _,Nat.zero_le _,hmatch⟩
        | some pair =>
          rcases pair with ⟨ctrL, vHt⟩
          rcases hmatch with ⟨hctr_lt, hpc2, hs2_8, hregsW, hmemW, fw2, hvf_le, hdig2⟩
          have hregs_s_s2 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
              .x18, .x19, .x20, .x21, .x26, .x27, .x28, .x29, .x30, .x31] s s2 :=
            hregsPre.trans hregsW (by decide) (by decide)
          have hmem_s_s2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318),(0x20018,0x200d8)] s s2 := fun a ha => by
            have h0 := ha (0x1000, 0x1040) (by simp)
            have h1 := ha (0x1200, 0x1220) (by simp)
            have h2 := ha (0x1300, 0x1318) (by simp)
            have h3 := ha (0x20018,0x200d8) (by simp)
            rw [hmemW a (fun r' hr' => by simp [WidthSignWots.hwotsLoopMem] at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> omega),
                hmemPre a (fun r' hr' => by simp at hr'; subst hr'; omega)]
          have hs2_gp : s2.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_s_s2 .x3 (by decide), hgp]
          -- 3. sgBlkHWotsOk0 (6 steps): store ctrL at ADDR_CTRS + 8 * (l + 1)
          have hctr_addr : ((BitVec.ofNat 64 l + 1#64) <<< 3) + 0x1350#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := by
            rw [show (0x1350#64 : Word) = ADDR_CTRS from rfl, BitVec.add_comm,
                show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_shl,
                show (l + 1) * 2 ^ 3 = 8 * (l + 1) by omega]
          have hoblOk0 : sgSymHWotsOk0.res.obligs s2 := by
            have hv : accessValid (((BitVec.ofNat 64 l + 1#64) <<< 3) + 0x1350#64) 8 = true := by
              rw [hctr_addr, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add]
              exact accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; unfold D_LAYERS at hl; simp [MEMORY_BYTES]; omega)
                (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; omega)
            simp only [Result.obligs, sgSymHWotsOk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs2_gp, hsh3, hv]
          have hstOk0 : Steps WidthImages.signImage s2 6 6 _ :=
            symRun_reloc sgSymHWotsOk0 sgIndepHWotsOk0 hsubOk0 s2 hpc2 hoblOk0
          set s3 := sgSymHWotsOk0.res.st.toState s2
            (sgSymHWotsOk0.res.pc.eval s2 + (SG_PC_sign_hwots_ok - 0x1000#64))
          have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) := by
            simp only [s3, SymState.toState_pc, sgSymHWotsOk0.res, E.eval]
            exact bv_reloc_pc0 SG_PC_sign_hwots_ok 0x18#64
          have hregsOk0 : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved sgPresHWotsOk0 s2 _
          have hmemOk0_ne : ∀ a : Word, a ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) → s3.getMem a = s2.getMem a :=
            fun a hne => by
              simp only [s3, SymState.toState_getMem, sgSymHWotsOk0.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs2_gp, hsh3, hctr_addr, hne, ↓reduceIte]
          have hmemOk0_eq : s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1))) = BitVec.ofNat 64 ctrL := by
            simp only [s3, SymState.toState_getMem, sgSymHWotsOk0.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_gp, hsh3, hctr_addr, ↓reduceIte, hs2_8]
          -- Updated CtrTableInv at s3
          have hctr3 : CtrTableInv ctrFts (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s3 := by
            have hctr2 : CtrTableInv ctrFts l ctrs s2 :=
              ctrTable_of_aligned (by omega) hctr (MemAlignedEqOutside.of_memEqOutside hmem_s_s2)
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> (first | left;omega | right;omega))
            have haddr_ne : ∀ off : Nat, off < 40 → off ≠ 8 * (l + 1) →
                ADDR_CTRS + BitVec.ofNat 64 off ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := fun off hoff hne heq => by
              have h1 := congrArg BitVec.toNat heq
              rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at h1
              omega
            refine ⟨by rw [hmemOk0_ne _ (by simpa using haddr_ne 0 (by omega) (by omega))]; exact hctr2.hfts,
              by simp [hctrs_len], ?_⟩
            intro j hj
            by_cases hjl : j < l
            · have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[j]'(by simp [hctrs_len]; omega) =
                  ctrs.reverse[j]'(by simp [hctrs_len]; exact hjl) := by
                simp only [List.reverse_cons]; exact List.getElem_append_left (by simp [hctrs_len]; exact hjl)
              rw [hget, hmemOk0_ne _ (haddr_ne (8 * (j + 1)) (by unfold D_LAYERS at hl; omega) (by omega))]
              exact hctr2.hht j hjl
            · have hjeq : j = l := by omega
              subst hjeq
              have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[l]'(by simp [hctrs_len]) = BitVec.ofNat 24 ctrL := by
                simp only [List.reverse_cons]; rw [List.getElem_append_right (by simp [hctrs_len])]; simp [hctrs_len]
              rw [hget, hmemOk0_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt hmax_le)]
              exact ⟨hctr_lt, rfl⟩
          -- 4. sgBlkHWotsOk1 (6 steps) + jal ht_build_tree (1 step)
          have hs3_gp : s3.getReg .x3 = BitVec.ofNat 64 l := by rw [hregsOk0 .x3 (by decide), hs2_gp]
          have hoblOk1 : sgSymHWotsOk1.res.obligs s3 := by
            simp only [Result.obligs, sgSymHWotsOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs3_gp, hsh7, hv72]
          have hstOk1 : Steps WidthImages.signImage s3 6 6 _ :=
            symRun_reloc sgSymHWotsOk1 sgIndepHWotsOk1 hsubOk1 s3 hpc3 hoblOk1
          set s4 := sgSymHWotsOk1.res.st.toState s3
            (sgSymHWotsOk1.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 227) - 0x1000#64))
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 233) := by
            simp only [s4, SymState.toState_pc, sgSymHWotsOk1.res, E.eval]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 227)) 0x18#64
          have hregsOk1 : RegsPreserved [.x5, .x6, .x9, .x21] s3 s4 := SymState.regsPreserved sgPresHWotsOk1 s3 _
          have hmemOk1 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsOk1 s3 _
          have hht3 : HtParamsTableAt s3 :=
            htParams_of_aligned
              (ranges := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x1350, 0x1378),(0x20018,0x200d8)])
              hht
              (MemAlignedEqOutside.of_memEqOutside (fun a ha => by
                rw [hmemOk0_ne a (by
                  have h1 := ha (0x1350, 0x1378) (by simp)
                  intro h; rw [h, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at h1
                  unfold D_LAYERS at hl; omega)]
                exact hmem_s_s2 a (fun r' hr' => by
                  simp at hr'; rcases hr' with rfl | rfl | rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp)
                  · exact ha (0x1200, 0x1220) (by simp)
                  · exact ha (0x1300, 0x1318) (by simp)
                  · exact ha (0x20018,0x200d8) (by simp))))
              (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl <;> (first | left;omega | right;omega))
          have hfJalHbt : fetch WidthImages.signImage s4 = some (.base (.JAL .x1 0xb00#21)) := by
            unfold fetch;rw [hpc4];rfl
          have hstJalHbt := Steps.of_jal_ra hfJalHbt
          set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0xb00#21)
          have hpc5 : s5.pc = SG_PC_ht_build_tree := by
            change s4.pc + signExtend21 0xb00#21 = _; rw [hpc4]; decide
          have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 234) := by
            dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc4]; decide
          have hmem45 : ∀ a, s5.getMem a = s3.getMem a := fun a => by
            dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemOk1 a]
          have hregs_s2_s4 : RegsPreserved [.x5, .x6, .x9, .x21] s2 s4 :=
            hregsOk0.trans hregsOk1 (by decide) (by decide)
          have hregs_s2_s5 : RegsPreserved [.x1, .x5, .x6, .x9, .x21] s2 s5 :=
            hregs_s2_s4.trans
              ((setReg_regsPreserved (clob := [.x1]) (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
              (by decide) (by decide)
          have hlow_s_s5 : LowMemEq s s5 := fun a ha => by
            rw [hmem45 a, hmemOk0_ne a (by
              intro h; rw [h, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at ha; omega)]
            exact hmem_s_s2 a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> left <;> omega)
          have hsig5 : SigPrefixInv skSeed r (htSigBase l) sigNodes s5 := SigPrefixInv.of_lowMemEq hsig hlow_s_s5
          have hStepOk : Steps WidthImages.signImage s2 13 13 s5 :=
            Steps.of_eq ((hstOk0.trans hstOk1).trans hstJalHbt) rfl rfl
          -- 5. Call ht_build_tree
          have hBT := WidthSignTree.tree skSeed l tree leaf (htSigBase l) (htVf vHt) s5
            hl trsize hleaf_lt_pow (htSigBase_le_total l hl) hpc5
            (by rw [hregs_s2_s5 .x2 (by decide), hregs_s_s2 .x2 (by decide), hsp])
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s4, sgSymHWotsOk1.res, RegFile.get, E.eval, hs3_gp])
            (by rw [hregs_s2_s5 .x18 (by decide), hregsW .x18 (by decide), hs1_s2])
            (by rw [hregs_s2_s5 .x19 (by decide), hregsW .x19 (by decide), hs1_s3])
            (by rw [hregs_s2_s5 .x20 (by decide), hregsW .x20 (by decide), hs1_s4])
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp only [s4, SymState.toState_getReg, sgSymHWotsOk1.res, RegFile.get, E.eval, BinOp.eval,
                  hs3_gp, hsh7, hht72]
                exact (hht3 l hl).2.2.2.2.2.2.2.2.2)
            (by rw [hregs_s2_s5 .x26 (by decide), hregsW .x26 (by decide), hs1_s10])
            (by rw [hregs_s2_s5 .x27 (by decide), hregsW .x27 (by decide), hs1_s11])
            hsig5.hsk0 hsig5.hsk1
            (fun ci hci => by
              have hci23 : ci < 23 := lt_of_lt_of_le hci (by unfold D_LAYERS at hl; interval_cases l <;> decide)
              refine ⟨hvf_le ci hci, ?_⟩
              unfold MachineState.getByte
              rw [hmem45, hmemOk0_ne _ (by
                intro h; have := congrArg BitVec.toNat h
                rw [alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at this; omega)]
              change (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = _
              simpa [htVf, hci23] using hdig2 ⟨ci, hci23⟩ hci)
            (fun idx hlo hhi => hsig5.hhiZero idx hlo (lt_of_lt_of_le hhi (htSigBase_le_total l hl)))
          have hRunBT := SimRun.steps_then hStepOk hBT
          refine (SimRun.bind hRunBT
            (m₂ := 7 + stepBound rem')
            (P₂ := fun _ _ _ (t : MachineState) (res : Option WidthPublic.Acc) (c : ExecCost) =>
              c.steps ≤ 7 + stepBound rem' ∧
              c.cycles ≤ 7 + cycleBound rem' ∧
              Finish skSeed r ctrFts t res)
            (fun s6 btRes c2 ⟨_, ⟨hs6_pc, hauth_len, hch_len, hs6_14, hs6_15, hs6_16, hregsBT, hmaBT, hsigPres, hchAt, hauthAt, _, _⟩, _, _⟩ _ => by
              have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 234) := by rw [hs6_pc, hs5_ra]; decide
              -- 6. sgBlkHtNext (7 steps)
              have hstNext : Steps WidthImages.signImage s6 7 7 _ :=
                symRun_reloc sgSymHtNext sgIndepHtNext hsubNext s6 hpc6 trivial
              set s7 := sgSymHtNext.res.st.toState s6
                (sgSymHtNext.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 234) - 0x1000#64))
              have hregsNext : RegsPreserved [.x3, .x4, .x5, .x23, .x24, .x25] s6 s7 :=
                SymState.regsPreserved sgPresHtNext s6 _
              have hmemNext : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemNilHtNext s6 _
              -- Updated SigPrefixInv (appending chainsL ++ authL)
              have hsig6 : SigPrefixInv skSeed r (htSigBase (l + 1)) (sigNodes ++ btRes.2.2 ++ btRes.2.1) s6 := by
                rw [List.append_assoc, ← Scheme.htSigBase_step l hl, Nat.add_assoc]
                refine SigPrefixInv.append_block hsig5 (k := htL l + htHeight l) (extra := btRes.2.2 ++ btRes.2.1)
                  (by rw [← Nat.add_assoc]; exact htSigBase_le_total l hl)
                  (by simp [hch_len, hauth_len])
                  (by rw [← Nat.add_assoc]; exact hsigPres) ?_
                intro j hj
                simp only [List.length_append, hch_len, hauth_len] at hj
                by_cases hjl : j < htL l
                · rw [List.getElem_append_left (by rw [hch_len]; exact hjl)]
                  exact hchAt j (by rw [hch_len]; exact hjl)
                · rw [List.getElem_append_right (by rw [hch_len]; omega)]
                  simpa [hch_len, show htSigBase l + htL l + (j - htL l) = htSigBase l + j by omega] using
                    hauthAt (j - htL l) (by rw [hauth_len]; omega)
              have hsig7 : SigPrefixInv skSeed r (htSigBase (l + 1)) (sigNodes ++ btRes.2.2 ++ btRes.2.1) s7 :=
                SigPrefixInv.of_lowMemEq hsig6 (fun a _ => hmemNext a)
              have hctr7 : CtrTableInv ctrFts (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s7 :=
                ctrTable_of_high (by omega) hctr3
                  (fun a hal hge hle hr => (hmemNext a).trans ((hmaBT a hal hge hle hr).trans (hmem45 a)))
                  (fun r' hr' => by
                    simp only [htBuildTreeMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              have hht7 : HtParamsTableAt s7 :=
                htParams_of_high hht3
                  (fun a hal hge hle hr => (hmemNext a).trans ((hmaBT a hal hge hle hr).trans (hmem45 a)))
                  (fun r' hr' => by
                    simp only [htBuildTreeMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              have nextsize : (fs++WidthFlags.ht l vHt).length=htSigBase (l+1) := by
                rw [List.length_append,fsize,WidthFlags.ht_len,←Scheme.htSigBase_step l hl,Nat.add_assoc]
              have bound := htSigBase_le_total l hl
              have fw7 : WidthRoute.SignFlags (fs++WidthFlags.ht l vHt) s7 := by
                intro j hj
                have hjn : j<184 := by rw [nextsize,←Scheme.htSigBase_step l hl] at hj;exact lt_of_lt_of_le hj bound
                have ha : (alignToDword (WidthSignEmit.addr j)).toNat=(0x2001d+j)/8*8 := by
                  rw [alignToDword_toNat,WidthSignEmit.addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
                  omega
                have hma := hmaBT (alignToDword (WidthSignEmit.addr j)) (by rw [ha];omega)
                  (by rw [ha];omega) (by rw [ha];unfold MEMORY_BYTES;omega)
                  (by intro p hp;simp only [htBuildTreeMem,MEMORY_BYTES,List.mem_cons,List.not_mem_nil,or_false] at hp
                      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [ha] <;> omega)
                have hne : alignToDword (WidthSignEmit.addr j) ≠ ADDR_CTRS+BitVec.ofNat 64 (8*(l+1)) := by
                  intro he
                  have hv := congrArg BitVec.toNat he
                  rw [ha,show ADDR_CTRS=BitVec.ofNat 64 0x1350 from rfl,bv_ofNat_add,bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl;omega)] at hv
                  unfold D_LAYERS at hl;omega
                unfold MachineState.getByte
                rw [hmemNext,hma,hmem45,hmemOk0_ne _ hne]
                exact fw2 j hj
              have hs6_gp : s6.getReg .x3 = BitVec.ofNat 64 l := by
                rw [hregsBT .x3 (by decide), hregs_s2_s5 .x3 (by decide), hs2_gp]
              have hs6_sp : s6.getReg .x2 = SP_INIT := by
                rw [hregsBT .x2 (by decide), hregs_s2_s5 .x2 (by decide), hregs_s_s2 .x2 (by decide), hsp]
              have hs6_s2 : s6.getReg .x18 = BitVec.ofNat 64 tree := by
                rw [hregsBT .x18 (by decide), hregs_s2_s5 .x18 (by decide), hregsW .x18 (by decide), hs1_s2]
              have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = decide (l + 1 < D_LAYERS) := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                    show (4#64 : Word) = BitVec.ofNat 64 D_LAYERS from rfl]
                exact bv_ofNat_slt (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS; decide)
              cases rem' with
              | zero =>
                have hl3 : l = 3 := by dsimp [l]; unfold D_LAYERS; omega
                have hge : ¬ (l + 1 < D_LAYERS) := by unfold D_LAYERS; omega
                have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 241) := by
                  simp only [s7, SymState.toState_pc, sgSymHtNext.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs6_gp, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 234)) 0x1c#64
                unfold WidthBudget.signLayers
                change SimRun _ _ (pure (some ((sigNodes ++ btRes.2.2 ++ btRes.2.1,ctrs.reverse ++ [BitVec.ofNat 24 ctrL]),fs++WidthFlags.ht l vHt))) _ _
                rw [←List.reverse_cons]
                refine (SimRun.of_steps_val _ hstNext).conseq (by omega) ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                refine ⟨by dsimp; omega, by dsimp; omega, hpc7,
                  by rw [hregsNext .x2 (by decide), hs6_sp],
                  by simpa [hl3, htSigBase, TOTAL_NODES] using hsig7,
                  fw7,by simpa [hl3,htSigBase,TOTAL_NODES] using nextsize,
                  ⟨by simp [hctrs_len, hl3, D_LAYERS], hctr7.hfts, fun j hj => by
                    exact hctr7.hht j (by rw [hl3]; unfold D_LAYERS at hj; omega)⟩⟩
              | succ rem'' =>
                have hlt : l + 1 < D_LAYERS := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
                have hl_next : D_LAYERS - (rem'' + 1) = l + 1 := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
                have hpc7 : s7.pc = SG_PC_sign_ht_loop := by
                  simp only [s7, SymState.toState_pc, sgSymHtNext.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs6_gp, hslt, hlt, decide_true, ↓reduceIte]
                  decide
                have hrec := ih tree btRes.1 (sigNodes ++ btRes.2.2 ++ btRes.2.1) (BitVec.ofNat 24 ctrL :: ctrs) (fs++WidthFlags.ht l vHt) s7
                  (by omega) (by omega) (by rwa [hl_next]) hpc7
                  (by rw [hregsNext .x2 (by decide), hs6_sp])
                  (by rw [hl_next]
                      simp only [s7, SymState.toState_getReg, sgSymHtNext.res, RegFile.get, E.eval, BinOp.eval,
                        hs6_gp, bv_ofNat_add])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_s2])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_14])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_15])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_16])
                  hht7 (by rwa [hl_next]) (by rwa [hl_next]) (by rwa [hl_next]) fw7
                simp only [List.reverse_cons] at hrec
                refine (SimRun.steps_then hstNext hrec).conseq (by omega) ?_
                rintro t res c ⟨c', ⟨hst', hcy', hmatch'⟩, _, rfl⟩ _
                exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch'⟩)).conseq (by omega) ?_
          rintro t res c ⟨s6, btRes, c2a, c2b, ⟨cB, ⟨_, _, _, _, _, _, _, _, _, _, _, hstB, hcyB⟩, _, rfl⟩, _,
            ⟨hst2, hcy2, hmatch2⟩, _, rfl⟩ _
          exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hmatch2⟩)).conseq (by rw [stepBound];change _≤560*htMaxCtr l+1120+treeLimit+60+stepBound rem';omega) ?_
    rintro t res cost ⟨s2, found, c1, c2, ⟨cW, ⟨hstW, hcyW, _⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch2⟩, _, rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; rw [stepBound];change _≤560*htMaxCtr l+1120+treeLimit+60+stepBound rem';omega,
      by simp only [ExecCost.add]; rw [cycleBound];change _≤830*htMaxCtr l+1140+treeLimit+60+cycleBound rem';omega, hmatch2⟩
#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignHt
