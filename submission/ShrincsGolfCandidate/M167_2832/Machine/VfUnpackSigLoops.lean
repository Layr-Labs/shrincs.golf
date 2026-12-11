import ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

/-!
# `M167_2832` `CODE_unpack_sig` `SMALL170` Loop Specifications (`VfUnpackSigLoops.lean`)

1. `us_load_limbs_loop` (`[15..21]`): loads 42 × 4 B LE limbs into `ADDR_SMALL_LIMBS[0..41]`.
2. `us_head_loop` (`[32..41]`): extracts 10 head digits via `RO_SMALL_HEAD[0..9]` at `n = 43`.
3. `us_176_loop` (`[46..59]`): extracts `3 × 3 = 9` base-176 digits (`10..18`) at `n = 39`.
4. `us_148_loop` (`[64..89]`): extracts `40 × 4 = 160` base-148 digits (`19..178`) with 4-tier
   limb shrinkage (`37 → 28 → 19 → 10 → 1`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def usLoadPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 15 2
private def usLoadPost : List (BitVec 32) := sliceCode CODE_unpack_sig 18 4
private def usHeadPre  : List (BitVec 32) := sliceCode CODE_unpack_sig 32 4
private def usHeadPost : List (BitVec 32) := sliceCode CODE_unpack_sig 37 5
private def us176Pre   : List (BitVec 32) := sliceCode CODE_unpack_sig 46 2
private def us176Post  : List (BitVec 32) := sliceCode CODE_unpack_sig 49 11
private def us148Chk0  : List (BitVec 32) := sliceCode CODE_unpack_sig 64 3
private def us148Chk1  : List (BitVec 32) := sliceCode CODE_unpack_sig 67 3
private def us148Chk2  : List (BitVec 32) := sliceCode CODE_unpack_sig 70 3
private def us148Chk3  : List (BitVec 32) := sliceCode CODE_unpack_sig 73 1
private def us148SetA0 : List (BitVec 32) := sliceCode CODE_unpack_sig 74 1
private def us148Post  : List (BitVec 32) := sliceCode CODE_unpack_sig 76 14

shrincs_block usSymLoadPre  := symRun {} usLoadPre  0x1000#64 4
shrincs_block usSymLoadPost := symRun {} usLoadPost 0x1000#64 6
shrincs_block usSymHeadPre  := symRun {} usHeadPre  0x1000#64 6
shrincs_block usSymHeadPost := symRun {} usHeadPost 0x1000#64 8
shrincs_block usSym176Pre   := symRun {} us176Pre   0x1000#64 4
shrincs_block usSym176Post  := symRun {} us176Post  0x1000#64 14
shrincs_block usSym148Chk0  := symRun {} us148Chk0  0x1000#64 5
shrincs_block usSym148Chk1  := symRun {} us148Chk1  0x1000#64 5
shrincs_block usSym148Chk2  := symRun {} us148Chk2  0x1000#64 5
shrincs_block usSym148Chk3  := symRun {} us148Chk3  0x1000#64 3
shrincs_block usSym148SetA0 := symRun {} us148SetA0 0x1000#64 3
shrincs_block usSym148Post  := symRun {} us148Post  0x1000#64 18

private theorem usIndepLoadPre  : allPcIndep usLoadPre  = true := rfl
private theorem usIndepLoadPost : allPcIndep usLoadPost = true := rfl
private theorem usIndepHeadPre  : allPcIndep usHeadPre  = true := rfl
private theorem usIndepHeadPost : allPcIndep usHeadPost = true := rfl
private theorem usIndep176Pre   : allPcIndep us176Pre   = true := rfl
private theorem usIndep176Post  : allPcIndep us176Post  = true := rfl
private theorem usIndep148Chk0  : allPcIndep us148Chk0  = true := rfl
private theorem usIndep148Chk1  : allPcIndep us148Chk1  = true := rfl
private theorem usIndep148Chk2  : allPcIndep us148Chk2  = true := rfl
private theorem usIndep148Chk3  : allPcIndep us148Chk3  = true := rfl
private theorem usIndep148SetA0 : allPcIndep us148SetA0 = true := rfl
private theorem usIndep148Post  : allPcIndep us148Post  = true := rfl

private theorem usMemLoadPre  : usSymLoadPre.res.st.mem  = [] := rfl
private theorem usMemHeadPre  : usSymHeadPre.res.st.mem  = [] := rfl
private theorem usMem176Pre   : usSym176Pre.res.st.mem   = [] := rfl
private theorem usMem148Chk0  : usSym148Chk0.res.st.mem  = [] := rfl
private theorem usMem148Chk1  : usSym148Chk1.res.st.mem  = [] := rfl
private theorem usMem148Chk2  : usSym148Chk2.res.st.mem  = [] := rfl
private theorem usMem148Chk3  : usSym148Chk3.res.st.mem  = [] := rfl
private theorem usMem148SetA0 : usSym148SetA0.res.st.mem = [] := rfl

private theorem us_jal_17 : CODE_unpack_sig[17]? = some 0xea5ff0ef#32 := by decide
private theorem us_jal_36 : CODE_unpack_sig[36]? = some 0xf31ff0ef#32 := by decide
private theorem us_jal_48 : CODE_unpack_sig[48]? = some 0xf01ff0ef#32 := by decide
private theorem us_jal_75 : CODE_unpack_sig[75]? = some 0xe95ff0ef#32 := by decide

private theorem dec_jal_17 : decodeInstruction 0xea5ff0ef#32 = some (.base (.JAL .x1 0x1ffea4#21)) := rfl
private theorem dec_jal_36 : decodeInstruction 0xf31ff0ef#32 = some (.base (.JAL .x1 0x1fff30#21)) := rfl
private theorem dec_jal_48 : decodeInstruction 0xf01ff0ef#32 = some (.base (.JAL .x1 0x1fff00#21)) := rfl
private theorem dec_jal_75 : decodeInstruction 0xe95ff0ef#32 = some (.base (.JAL .x1 0x1ffe94#21)) := rfl

/-- Loop `[15..21]` loading limbs `0..41` (42 × 4 B LE via `load_le_bytes`). -/
theorem us_load_limbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hllb : CodeAt image (base - 0x118#64) CODE_load_le_bytes)
    (hbase4 : base.toNat % 4 = 0) (raw : Sig) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 42) (s : MachineState),
      readBuffer s 80 S_BYTES = raw →
      s.pc = base + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k) →
      s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x18 = BitVec.ofNat 64 0x1950 →
      (∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) →
      ∃ t : MachineState,
        Steps image s (36 * (rem + 1)) (36 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x8 = BitVec.ofNat 64 0xb5a ∧
        t.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 42) ∧
        (∀ i < 42, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x28] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1950)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 42) (s : MachineState)
      (hraw : readBuffer s 80 S_BYTES = raw)
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 15))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k))
      (hx9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k))
      (hx18 : s.getReg .x18 = BitVec.ofNat 64 0x1950)
      (hpre : ∀ i < k, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)),
      ∃ u : MachineState,
        Steps image s 36 36 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 42 then 15 else 22)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * (k + 1)) ∧
        u.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) ∧
        (∀ i < k + 1, u.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) =
          BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * i)) % 2 ^ 32)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x28] s u ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u := by
    intro k hk s hraw hpc hx8 hx9 hx18 hpre
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) usLoadPre := by
      simpa [usLoadPre, sliceCode] using CodeAt.sub hcode 15 2 (by decide)
    have hstP := symRun_reloc usSymLoadPre usIndepLoadPre hsubP s hpc
      (by simp [Result.obligs, usSymLoadPre.res, Oblig.all])
    set u1 := usSymLoadPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemLoadPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hu1, SymState.toState_pc, usSymLoadPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1ffea4#21)) := by
      rw [CodeAt.fetch_at hcode 17 _ us_jal_17 u1 hu1pc, dec_jal_17]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffea4#21) with hu2
    have hu2pc : u2.pc = base - 0x118#64 := by
      change u1.pc + signExtend21 0x1ffea4#21 = base - 0x118#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 17) + signExtend21 0x1ffea4#21 = -0x118#64 by decide,
        ← sub_eq_add_neg]
    obtain ⟨u3, hstL, hu3pc, hu3_10, hregL, hmemL⟩ :=
      loadLeBytes_spec hllb u2 hu2pc (BitVec.ofNat 64 (0xab2 + 4 * k)) 4 (by decide) (by decide)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymLoadPre.res, RegFile.get, E.eval, BinOp.eval, hx8, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymLoadPre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 18) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 17 (by decide)
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
      rw [hmemL, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hraw2 : readBuffer u2 80 S_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD u2 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
      unfold MachineState.getByte; rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hu3_10' : u3.getReg .x10 =
        BitVec.ofNat 64 (((raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat / 2 ^ (32 * k)) % 2 ^ 32) := by
      rw [hu3_10, bv_ofNat_toNat_of_lt (by omega), small_limb4_of_readBuffer hraw2 k hk]
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 (0xab2 + 4 * k) := by
      rw [hregL .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) := by
      rw [hregL .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 0x1950 := by
      rw [hregL .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x18 (by decide), hx18]
    have haddrK_toNat : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) usLoadPost := by
      simpa [usLoadPost, sliceCode] using CodeAt.sub hcode 18 4 (by decide)
    have hoblQ : usSymLoadPost.res.obligs u3 := by
      simp only [Result.obligs, usSymLoadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_9, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddrK_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddrK_toNat]; omega)
    have hstQ := symRun_reloc usSymLoadPost usIndepLoadPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymLoadPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x8, .x9] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hnext9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_LIMBS + BitVec.ofNat 64 ·) (by omega)
    have hult_eq : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).ult (BitVec.ofNat 64 0x1950) = decide (k + 1 < 42) := by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1))).toNat = 0x1800 + 8 * (k + 1) := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      simp only [BitVec.ult, ha, bv_ofNat_toNat_of_lt (by decide : 0x1950 < 2 ^ 64)]
      by_cases h : k + 1 < 42
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have hmem_s4 : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * (k + 1))] s u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymLoadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_9, BitVec.add_zero] at h1
        rw [haddrK_toNat] at h1; omega), hmem3]
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstL.trans hstQ)))
        (by rw [show usSymLoadPre.res.steps = 2 from rfl, show usSymLoadPost.res.steps = 4 from rfl])
        (by rw [show usSymLoadPre.res.cycles = 2 from rfl, show usSymLoadPost.res.cycles = 4 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymLoadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_9, hu3_18, hnext9, hult_eq]
         by_cases h : k + 1 < 42
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymLoadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8,
           show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
         exact congrArg (BitVec.ofNat 64) (by omega),
      by simp only [hu4, SymState.toState_getReg, usSymLoadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_9, hnext9],
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu4, SymState.toState_getMem, usSymLoadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu3_9, hu3_10', BitVec.add_zero, ↓reduceIte]
        · have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; subst hr; omega)]
          exact hpre i (by omega),
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregL r (by intro h; apply hr; simp [loadLeBytesClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    have hk41 : k = 41 := by omega
    subst hk41
    obtain ⟨u, hst, hupc, hu8, hu9, hlim, hreg, hmem⟩ := hstep1 41 (by decide) s hraw hpc hx8 hx9 hx18 hpre
    exact ⟨u, hst, by simpa using hupc, by simpa using hu8, hu9, hlim, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hraw hpc hx8 hx9 hx18 hpre
    obtain ⟨u, hst1, hupc, hu8, hu9, hlim1, hreg1, hmem1⟩ := hstep1 k (by omega) s hraw hpc hx8 hx9 hx18 hpre
    have hrawU : readBuffer u 80 S_BYTES = raw := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
      unfold MachineState.getByte
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; left
                      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hb; omega)]
                      unfold S_BYTES at hb; omega)]
    obtain ⟨t, hstT, htpc, ht8, ht9, htLim, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hrawU (by simpa [show k + 1 < 42 by omega] using hupc) hu8 hu9
        (by rw [hreg1 .x18 (by decide), hx18]) hlim1
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht8, ht9, htLim,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
            hmem1 a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Loop `[32..41]` extracting the 10 head digits via `RO_SMALL_HEAD[0..9]` at `n = 43`. -/
theorem us_head_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 10) (s : MachineState),
      RodataAt s →
      LimbsInMem s 43 (v0 / (smallHeadList.take k).prod) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) k →
      s.pc = base + BitVec.ofNat 64 (4 * 32) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 10#64 →
      s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD →
      s.getReg .x19 = ADDR_SMALL_DIGS →
      ∃ t : MachineState,
        Steps image s (362 * (rem + 1)) (620 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 42) ∧
        LimbsInMem t 43 (v0 / smallHeadList.prod) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 10 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a50)] s t := by
  have hstep1 : ∀ (k : Nat) (hk : k < 10) (s : MachineState)
      (hro : RodataAt s)
      (hlimbs : LimbsInMem s 43 (v0 / (smallHeadList.take k).prod))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) k)
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 32))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 10#64)
      (hx18 : s.getReg .x18 = DATA_BASE + RO_SMALL_HEAD)
      (hx19 : s.getReg .x19 = ADDR_SMALL_DIGS),
      ∃ u : MachineState,
        Steps image s 362 620 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 10 then 32 else 42)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        LimbsInMem u 43 (v0 / (smallHeadList.take (k + 1)).prod) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (k + 1) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u := by
    intro k hk s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk8 : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
      rw [bv_shl_ofNat_eq k 3 (by decide) (by omega), show k * 2 ^ 3 = 8 * k by omega]
    have hro_addr_toNat : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * k)).toNat = 0xffffb0 + 8 * k := by
      rw [BitVec.toNat_add, show (DATA_BASE + RO_SMALL_HEAD).toNat = 0xffffb0 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) usHeadPre := by
      simpa [usHeadPre, sliceCode] using CodeAt.sub hcode 32 4 (by decide)
    have hoblP : usSymHeadPre.res.obligs s := by
      simp only [Result.obligs, usSymHeadPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hro_addr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hro_addr_toNat]; omega)
    have hstP := symRun_reloc usSymHeadPre usIndepHeadPre hsubP s hpc hoblP
    set u1 := usSymHeadPre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x5, .x6, .x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMemHeadPre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hu1, SymState.toState_pc, usSymHeadPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fff30#21)) := by
      rw [CodeAt.fetch_at hcode 36 _ us_jal_36 u1 hu1pc, dec_jal_36]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff30#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1fff30#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 36) + signExtend21 0x1fff30#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    have hradB := smallHeadRad_bounds k hk
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml 43 (v0 / (smallHeadList.take k).prod) (smallHeadRad k) (by decide) (by decide)
        hradB.1 hradB.2 u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSymHeadPre.res, RegFile.get, E.eval, BinOp.eval,
              hx8, hx18, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, hro.smallHead k hk])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSymHeadPre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 37) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 36 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 10#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_19 : u3.getReg .x19 = ADDR_SMALL_DIGS := by
      rw [hregD .x19 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x19 (by decide), hx19]
    have hdigAddr_toNat : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) usHeadPost := by
      simpa [usHeadPost, sliceCode] using CodeAt.sub hcode 37 5 (by decide)
    have hoblQ : usSymHeadPost.res.obligs u3 := by
      simp only [Result.obligs, usSymHeadPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdigAddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdigAddr_toNat]; omega)
    have hstQ := symRun_reloc usSymHeadPost usIndepHeadPost hsubQ u3 hu3pc' hoblQ
    set u4 := usSymHeadPost.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSymHeadPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu3_8, hu3_19, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hk8, BitVec.add_zero] at h1
        rw [hdigAddr_toNat] at h1; omega)]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * k, 0x1a00 + 8 * (k + 1))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hprod_step : (smallHeadList.take k).prod * smallHeadRad k = (smallHeadList.take (k + 1)).prod := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.toList_some,
        List.prod_append, List.prod_singleton, smallHeadRad_eq k hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
    have hdig_k : (v0 / (smallHeadList.take k).prod) % smallHeadRad k =
        (FracCodec.decode smallRadList v0).getD k 0 := by
      have hdrop : smallHeadList.drop k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) :: smallHeadList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by rw [smallHeadList_len]; exact hk)
      have hrad_k : smallHeadRad k = smallHeadList[k]'(by rw [smallHeadList_len]; exact hk) := by
        rw [smallHeadRad_eq k hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [smallHeadList_len]; exact hk), Option.getD_some]
      have hsplit : smallHeadList = smallHeadList.take k ++ (smallHeadRad k :: smallHeadList.drop (k + 1)) := by
        rw [hrad_k, ← hdrop, List.take_append_drop]
      have hrad_split : smallRadList = smallHeadList.take k ++
          (smallHeadRad k :: (smallHeadList.drop (k + 1) ++ List.replicate 9 176 ++ List.replicate 162 148)) := by
        conv_lhs => rw [smallRadList_eq_split, hsplit]
        simp only [List.append_assoc, List.cons_append]
      have hlen : (FracCodec.decode (smallHeadList.take k) v0).length = k := by
        rw [FracCodec.length_decode, List.length_take]; simp [smallHeadList_len]; omega
      conv_rhs => rw [hrad_split, decode_append, FracCodec.decode_cons]
      have hget := decode_getD_append_right (FracCodec.decode (smallHeadList.take k) v0)
        ((v0 / (smallHeadList.take k).prod) % smallHeadRad k ::
          FracCodec.decode (smallHeadList.drop (k + 1) ++ List.replicate 9 176 ++ List.replicate 162 148)
            (v0 / (smallHeadList.take k).prod / smallHeadRad k)) 0
      rw [hlen, Nat.add_zero] at hget
      exact hget.symm
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 10#64 = decide (k + 1 < 10) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl]
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSymHeadPre.res.steps = 4 from rfl, show usSymHeadPost.res.steps = 5 from rfl])
        (by rw [show usSymHeadPre.res.cycles = 4 from rfl, show usSymHeadPost.res.cycles = 5 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSymHeadPost.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases h : k + 1 < 10
         · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSymHeadPost.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by rw [Nat.div_div_eq_div_mul, hprod_step] at hlimbs3
         exact hlimbs3.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega),
      fun i hi => by
        by_cases hik : i = k
        · subst hik
          simp only [hu4, SymState.toState_getMem, usSymHeadPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hu3_8, hu3_19, hu3_10, show (3#64 : Word).toNat % 64 = 3 from rfl, hk8, BitVec.add_zero, ↓reduceIte, hdig_k]
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i (by omega),
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hk9 : k = 9 := by omega
    subst hk9
    obtain ⟨u, hst, hupc, _, hlim, hdg, hreg, hmem⟩ := hstep1 9 (by decide) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    exact ⟨u, hst, by simpa using hupc, by simpa [show smallHeadList.take 10 = smallHeadList from rfl] using hlim,
      hdg, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    obtain ⟨u, hst1, hupc, hu8, hlim1, hdg1, hreg1, hmem1⟩ :=
      hstep1 k (by omega) s hro hlimbs hdigs hpc hx8 hx9 hx18 hx19
    have hroU : RodataAt u := hro.of_memEqOutside hmem1
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO <;> omega)
    obtain ⟨t, hstT, htpc, htLim, htDg, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hroU hlim1 hdg1 (by simpa [show k + 1 < 10 by omega] using hupc) hu8
        (by rw [hreg1 .x9 (by decide), hx9]) (by rw [hreg1 .x18 (by decide), hx18])
        (by rw [hreg1 .x19 (by decide), hx19])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, htLim, htDg,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-- Loop `[46..59]` extracting `3 × 3 = 9` base-176 digits (`10..18`) at `n = 39`. -/
theorem us_176_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 3) (s : MachineState),
      LimbsInMem s 39 (v0 / (smallHeadList.prod * 176 ^ (3 * k))) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (10 + 3 * k) →
      s.pc = base + BitVec.ofNat 64 (4 * 46) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 3#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 (176 ^ 3) →
      ∃ t : MachineState,
        Steps image s (334 * (rem + 1)) (580 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 19) ∧
        LimbsInMem t 39 (v0 / (smallHeadList.prod * 176 ^ 9)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 19 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (10 + 3 * k), 0x1a00 + 8 * 19)] s t := by
  have h176_3_lt : (176 : Nat) ^ 3 < 2 ^ 32 := by decide
  have h176_3_pos : (0 : Nat) < 176 ^ 3 := by decide
  have hstep1 : ∀ (k : Nat) (hk : k < 3) (s : MachineState)
      (hlimbs : LimbsInMem s 39 (v0 / (smallHeadList.prod * 176 ^ (3 * k))))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (10 + 3 * k))
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 46))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 3#64)
      (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)))
      (hx20 : s.getReg .x20 = BitVec.ofNat 64 (176 ^ 3)),
      ∃ u : MachineState,
        Steps image s 334 580 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 3 then 46 else 60)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * (k + 1))) ∧
        LimbsInMem u 39 (v0 / (smallHeadList.prod * 176 ^ (3 * (k + 1)))) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (10 + 3 * (k + 1)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (10 + 3 * k), 0x1a00 + 8 * (10 + 3 * (k + 1)))] s u := by
    intro k hk s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) us176Pre := by
      simpa [us176Pre, sliceCode] using CodeAt.sub hcode 46 2 (by decide)
    have hstP := symRun_reloc usSym176Pre usIndep176Pre hsubP s hpc
      (by simp [Result.obligs, usSym176Pre.res, Oblig.all])
    set u1 := usSym176Pre.res.st.toState s _ with hu1
    have hregP : RegsPreserved [.x10, .x11] s u1 := SymState.regsPreserved (by decide) s _
    have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil usMem176Pre s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 48) := by
      simp only [hu1, SymState.toState_pc, usSym176Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fff00#21)) := by
      rw [CodeAt.fetch_at hcode 48 _ us_jal_48 u1 hu1pc, dec_jal_48]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fff00#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1fff00#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 48) + signExtend21 0x1fff00#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    set curV := v0 / (smallHeadList.prod * 176 ^ (3 * k))
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml 39 curV (176 ^ 3) (by decide) (by decide) h176_3_pos h176_3_lt u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [hu1, SymState.toState_getReg, usSym176Pre.res, RegFile.get, E.eval, BinOp.eval, hx20, BitVec.add_zero])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [hu1, usSym176Pre.res, RegFile.get, E.eval])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 49) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 48 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 3#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)) := by
      rw [hregD .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregP .x18 (by decide), hx18]
    have hda_off : ∀ j < 3, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)) + BitVec.ofNat 64 (8 * j) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + j)) := fun j _ => by
      rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have hda_toNat : ∀ j < 3, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + j))).toNat =
        0x1a00 + 8 * (10 + 3 * k + j) := fun j hj => by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hda_ne : ∀ j1 j2, j1 < 3 → j2 < 3 → j1 ≠ j2 →
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + j1)) ≠
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + j2)) := fun j1 j2 h1 h2 hne heq => by
      have h := congrArg BitVec.toNat heq; rw [hda_toNat j1 h1, hda_toNat j2 h2] at h; omega
    have hda_valid : ∀ j < 3, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + j))) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [hda_toNat j hj]; unfold MEMORY_BYTES; omega) (by rw [hda_toNat j hj]; omega)
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) us176Post := by
      simpa [us176Post, sliceCode] using CodeAt.sub hcode 49 11 (by decide)
    have hoblQ : usSym176Post.res.obligs u3 := by
      simp only [Result.obligs, usSym176Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_18, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        hda_off 1 (by decide), hda_off 2 (by decide), and_true]
      exact ⟨hda_valid 2 (by decide), hda_valid 1 (by decide),
             by simpa only [Nat.add_zero] using hda_valid 0 (by decide)⟩
    have hstQ := symRun_reloc usSym176Post usIndep176Post hsubQ u3 hu3pc' hoblQ
    set u4 := usSym176Post.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8, .x10, .x18] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * (10 + 3 * k), 0x1a00 + 8 * (10 + 3 * (k + 1)))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSym176Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu3_18, BitVec.add_zero,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            hda_off 1 (by decide), hda_off 2 (by decide)] at h1
          try rw [show 8 * (10 + 3 * k) = 8 * (10 + 3 * k + 0) by omega] at h1
          rw [hda_toNat _ (by decide)] at h1; omega))]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (10 + 3 * k), 0x1a00 + 8 * (10 + 3 * (k + 1)))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
    have hq_lt64 : curV % 176 ^ 3 < 2 ^ 64 := lt_trans (Nat.mod_lt _ h176_3_pos) (by decide)
    have hq1_lt64 : (curV % 176 ^ 3) / 176 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt64
    have hdm3 := div_mod_pow3 curV 176 (by decide)
    have hrad_split : smallRadList = (smallHeadList ++ List.replicate (3 * k) 176) ++
        (176 :: 176 :: 176 :: (List.replicate (9 - 3 * (k + 1)) 176 ++ List.replicate 162 148)) := by
      rw [smallRadList_eq_split]
      have hrep : List.replicate 9 176 =
          List.replicate (3 * k) 176 ++ (176 :: 176 :: 176 :: List.replicate (9 - 3 * (k + 1)) 176) := by
        conv_lhs => rw [show (9 : Nat) = 3 * k + (3 + (9 - 3 * (k + 1))) by omega, List.replicate_add, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rw [hrep]; simp only [List.append_assoc, List.cons_append]
    have hpref_len : (smallHeadList ++ List.replicate (3 * k) 176).length = 10 + 3 * k := by
      simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hpref_prod : (smallHeadList ++ List.replicate (3 * k) 176).prod =
        smallHeadList.prod * 176 ^ (3 * k) := by
      simp only [List.prod_append, List.prod_replicate]
    have hdig_at : ∀ j < 3, (FracCodec.decode smallRadList v0).getD (10 + 3 * k + j) 0 =
        match j with
        | 0 => curV % 176
        | 1 => (curV / 176) % 176
        | _ => (curV / 176 ^ 2) % 176 := fun j hj => by
      conv_lhs => rw [hrad_split, decode_append, hpref_prod]
      have hlen : (FracCodec.decode (smallHeadList ++ List.replicate (3 * k) 176) v0).length = 10 + 3 * k := by
        rw [FracCodec.length_decode]; exact hpref_len
      conv_lhs => arg 2; rw [← hlen]
      rw [decode_getD_append_right]
      simp only [FracCodec.decode_cons]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rfl
      · rfl
      · change ((curV / 176) / 176) % 176 = (curV / 176 ^ 2) % 176
        rw [Nat.div_div_eq_div_mul]; rfl
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)) + 24#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * (k + 1))) := by
      rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hlimbs_eq : curV / 176 ^ 3 = v0 / (smallHeadList.prod * 176 ^ (3 * (k + 1))) := by
      dsimp only [curV]; rw [Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 3 * k + 3 = 3 * (k + 1) by omega]
    have hlimbs4 : LimbsInMem u4 39 (v0 / (smallHeadList.prod * 176 ^ (3 * (k + 1)))) := by
      rw [hlimbs_eq] at hlimbs3
      exact hlimbs3.of_memEqOutside (by decide) hmemQ (by intro r hr; simp at hr; subst hr; omega)
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 3#64 = decide (k + 1 < 3) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (3#64 : Word).toNat = 3 from rfl]
    have h176_bv : (176#64 : Word) = BitVec.ofNat 64 176 := rfl
    have hda0 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + 3 * k + 0)) := by simp
    refine ⟨u4, Steps.of_eq (hstP.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSym176Pre.res.steps = 2 from rfl, show usSym176Post.res.steps = 11 from rfl])
        (by rw [show usSym176Pre.res.cycles = 2 from rfl, show usSym176Post.res.cycles = 23 from rfl]),
      by simp only [hu4, SymState.toState_pc, usSym176Post.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases hkn : k + 1 < 3
         · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSym176Post.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by simp only [hu4, SymState.toState_getReg, usSym176Post.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hnext18],
      hlimbs4,
      fun i hi => by
        by_cases hiold : i < 10 + 3 * k
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hiold
        · rcases (show i = 10 + 3 * k + 0 ∨ i = 10 + 3 * k + 1 ∨ i = 10 + 3 * k + 2 by omega) with
            rfl | rfl | rfl
          · rw [hdig_at 0 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym176Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide)]
            rw [hda0, if_neg (hda_ne 0 2 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 1 (by decide) (by decide) (by decide)), if_pos rfl,
                h176_bv, rv64_remu_ofNat _ 176 hq_lt64 (by decide) (by decide), hdm3.1]
          · rw [hdig_at 1 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym176Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide)]
            rw [if_neg (hda_ne 1 2 (by decide) (by decide) (by decide)), if_pos trivial,
                h176_bv, rv64_divu_ofNat _ 176 hq_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 176 hq1_lt64 (by decide) (by decide), hdm3.2.1]
          · rw [hdig_at 2 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym176Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), ↓reduceIte,
              h176_bv, rv64_divu_ofNat _ 176 hq_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 176 hq1_lt64 (by decide) (by decide), hdm3.2.2.1],
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hk2 : k = 2 := by omega
    subst hk2
    obtain ⟨u, hst, hupc, _, hu18, hlim, hdg, hreg, hmem⟩ :=
      hstep1 2 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    exact ⟨u, hst, by simpa using hupc, hu18, hlim, hdg, hreg, hmem⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u, hst1, hupc, hu8, hu18, hlim1, hdg1, hreg1, hmem1⟩ :=
      hstep1 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨t, hstT, htpc, ht18, htLim, htDg, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hlim1 hdg1 (by simpa [show k + 1 < 3 by omega] using hupc) hu8
        (by rw [hreg1 .x9 (by decide), hx9]) hu18 (by rw [hreg1 .x20 (by decide), hx20])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega), htpc, ht18, htLim, htDg,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

/-- Limb-count schedule `nl(k)` for `us_148_loop` (`k = 0..39`). -/
def nl148 (k : Nat) : Nat :=
  if k < 10 then 37 else if k < 20 then 28 else if k < 30 then 19 else 10

/-- Exact step/cycle count of the tier-selection branch cascade `[64..74]`. -/
def sel148St (k : Nat) : Nat :=
  if k < 10 then 4 else if k < 20 then 7 else if k < 30 then 10 else 11

/-- Exact step count of iteration `k` of `us_148_loop`. -/
def iterSt148 (k : Nat) : Nat :=
  sel148St k + 1 + (8 + 8 * nl148 k) + 14

/-- Exact cycle count of iteration `k` of `us_148_loop`. -/
def iterCyc148 (k : Nat) : Nat :=
  sel148St k + 1 + (8 + 14 * nl148 k) + 32

/-- Exact remaining step count from iteration `k` for `rem + 1` iterations. -/
def sumSt148 : Nat → Nat → Nat
  | 0, k => iterSt148 k
  | r + 1, k => iterSt148 k + sumSt148 r (k + 1)

/-- Exact remaining cycle count from iteration `k` for `rem + 1` iterations. -/
def sumCyc148 : Nat → Nat → Nat
  | 0, k => iterCyc148 k
  | r + 1, k => iterCyc148 k + sumCyc148 r (k + 1)

/-- Branch cascade `[64..74]` setting `a1 = nl148 k` and `a0 = 148^4`. -/
private theorem us148_select_nl {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig) (k : Nat) (hk : k < 40) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 64))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (148 ^ 4)) :
    ∃ t : MachineState,
      Steps image s (sel148St k) (sel148St k) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 75) ∧
      t.getReg .x10 = BitVec.ofNat 64 (148 ^ 4) ∧
      t.getReg .x11 = BitVec.ofNat 64 (nl148 k) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) us148Chk0 := by
    simpa [us148Chk0, sliceCode] using CodeAt.sub hcode 64 3 (by decide)
  have hst0 := symRun_reloc usSym148Chk0 usIndep148Chk0 hsub0 s hpc
    (by simp [Result.obligs, usSym148Chk0.res, Oblig.all])
  set u0 := usSym148Chk0.res.st.toState s _ with hu0
  have hreg0 : RegsPreserved [.x5, .x11] s u0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil usMem148Chk0 s _
  have finish : ∀ (u : MachineState) (stPre : Nat), stPre + 1 = sel148St k →
      Steps image s stPre stPre u →
      u.pc = base + BitVec.ofNat 64 (4 * 74) →
      u.getReg .x11 = BitVec.ofNat 64 (nl148 k) →
      RegsPreserved [.x5, .x11] s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image s (sel148St k) (sel148St k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 75) ∧ t.getReg .x10 = BitVec.ofNat 64 (148 ^ 4) ∧
        t.getReg .x11 = BitVec.ofNat 64 (nl148 k) ∧ RegsPreserved [.x5, .x10, .x11] s t ∧
        (∀ a, t.getMem a = s.getMem a) := fun u stPre hstEq hstU hupc hu11 hregU hmemU => by
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) us148SetA0 := by
      simpa [us148SetA0, sliceCode] using CodeAt.sub hcode 74 1 (by decide)
    have hstA := symRun_reloc usSym148SetA0 usIndep148SetA0 hsubA u hupc
      (by simp [Result.obligs, usSym148SetA0.res, Oblig.all])
    set t := usSym148SetA0.res.st.toState u _ with ht
    have hregA : RegsPreserved [.x10] u t := SymState.regsPreserved (by decide) u _
    exact ⟨t,
      Steps.of_eq (hstU.trans hstA)
        (by rw [show usSym148SetA0.res.steps = 1 from rfl, hstEq])
        (by rw [show usSym148SetA0.res.cycles = 1 from rfl, hstEq]),
      by simp only [ht, SymState.toState_pc, usSym148SetA0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, usSym148SetA0.res, RegFile.get, E.eval, BinOp.eval,
           hregU .x20 (by decide), hx20, BitVec.add_zero],
      by rw [hregA .x11 (by decide), hu11],
      (hregU.mono (by decide)).trans (hregA.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMem148SetA0, hmemU]⟩
  by_cases h10 : k < 10
  · have hlt : (BitVec.ofNat 64 k).ult 10#64 = true := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl, decide_eq_true h10]
    exact finish u0 3 (by simp [sel148St, h10])
      (Steps.of_eq hst0 (by rw [show usSym148Chk0.res.steps = 3 from rfl]) (by rw [show usSym148Chk0.res.cycles = 3 from rfl]))
      (by simp only [hu0, SymState.toState_pc, usSym148Chk0.res, E.eval, CmpOp.eval, hx8, hlt, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hu0, SymState.toState_getReg, usSym148Chk0.res, RegFile.get, E.eval, nl148, h10, ↓reduceIte])
      hreg0 hmem0
  · have hlt0 : (BitVec.ofNat 64 k).ult 10#64 = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (10#64 : Word).toNat = 10 from rfl, decide_eq_false h10]
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 67) := by
      simp only [hu0, SymState.toState_pc, usSym148Chk0.res, E.eval, CmpOp.eval, hx8, hlt0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 67)) us148Chk1 := by
      simpa [us148Chk1, sliceCode] using CodeAt.sub hcode 67 3 (by decide)
    have hst1 := symRun_reloc usSym148Chk1 usIndep148Chk1 hsub1 u0 hu0pc
      (by simp [Result.obligs, usSym148Chk1.res, Oblig.all])
    set u1 := usSym148Chk1.res.st.toState u0 _ with hu1
    have hreg1 : RegsPreserved [.x5, .x11] s u1 := hreg0.trans (SymState.regsPreserved (by decide) u0 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem148Chk1, hmem0]
    have hu0_8 : u0.getReg .x8 = BitVec.ofNat 64 k := by rw [hreg0 .x8 (by decide), hx8]
    by_cases h20 : k < 20
    · have hlt : (BitVec.ofNat 64 k).ult 20#64 = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (20#64 : Word).toNat = 20 from rfl, decide_eq_true h20]
      exact finish u1 6 (by simp [sel148St, h10, h20])
        (Steps.of_eq (hst0.trans hst1) (by rw [show usSym148Chk0.res.steps = 3 from rfl, show usSym148Chk1.res.steps = 3 from rfl])
          (by rw [show usSym148Chk0.res.cycles = 3 from rfl, show usSym148Chk1.res.cycles = 3 from rfl]))
        (by simp only [hu1, SymState.toState_pc, usSym148Chk1.res, E.eval, CmpOp.eval, hu0_8, hlt, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu1, SymState.toState_getReg, usSym148Chk1.res, RegFile.get, E.eval, nl148, h10, h20, ↓reduceIte])
        hreg1 hmem1
    · have hlt1 : (BitVec.ofNat 64 k).ult 20#64 = false := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (20#64 : Word).toNat = 20 from rfl, decide_eq_false h20]
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 70) := by
        simp only [hu1, SymState.toState_pc, usSym148Chk1.res, E.eval, CmpOp.eval, hu0_8, hlt1, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 70)) us148Chk2 := by
        simpa [us148Chk2, sliceCode] using CodeAt.sub hcode 70 3 (by decide)
      have hst2 := symRun_reloc usSym148Chk2 usIndep148Chk2 hsub2 u1 hu1pc
        (by simp [Result.obligs, usSym148Chk2.res, Oblig.all])
      set u2 := usSym148Chk2.res.st.toState u1 _ with hu2
      have hreg2 : RegsPreserved [.x5, .x11] s u2 := hreg1.trans (SymState.regsPreserved (by decide) u1 _) (fun _ h => h) (fun _ h => h)
      have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem148Chk2, hmem1]
      have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 k := by rw [hreg1 .x8 (by decide), hx8]
      by_cases h30 : k < 30
      · have hlt : (BitVec.ofNat 64 k).ult 30#64 = true := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (30#64 : Word).toNat = 30 from rfl, decide_eq_true h30]
        exact finish u2 9 (by simp [sel148St, h10, h20, h30])
          (Steps.of_eq (hst0.trans (hst1.trans hst2))
            (by rw [show usSym148Chk0.res.steps = 3 from rfl, show usSym148Chk1.res.steps = 3 from rfl, show usSym148Chk2.res.steps = 3 from rfl])
            (by rw [show usSym148Chk0.res.cycles = 3 from rfl, show usSym148Chk1.res.cycles = 3 from rfl, show usSym148Chk2.res.cycles = 3 from rfl]))
          (by simp only [hu2, SymState.toState_pc, usSym148Chk2.res, E.eval, CmpOp.eval, hu1_8, hlt, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl)
          (by simp only [hu2, SymState.toState_getReg, usSym148Chk2.res, RegFile.get, E.eval, nl148, h10, h20, h30, ↓reduceIte])
          hreg2 hmem2
      · have hlt2 : (BitVec.ofNat 64 k).ult 30#64 = false := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64), show (30#64 : Word).toNat = 30 from rfl, decide_eq_false h30]
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 73) := by
          simp only [hu2, SymState.toState_pc, usSym148Chk2.res, E.eval, CmpOp.eval, hu1_8, hlt2, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) us148Chk3 := by
          simpa [us148Chk3, sliceCode] using CodeAt.sub hcode 73 1 (by decide)
        have hst3 := symRun_reloc usSym148Chk3 usIndep148Chk3 hsub3 u2 hu2pc
          (by simp [Result.obligs, usSym148Chk3.res, Oblig.all])
        set u3 := usSym148Chk3.res.st.toState u2 _ with hu3
        have hreg3 : RegsPreserved [.x5, .x11] s u3 :=
          hreg2.trans ((SymState.regsPreserved (clob := [.x11]) (by decide) u2 _).mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil usMem148Chk3, hmem2]
        exact finish u3 10 (by simp [sel148St, h10, h20, h30])
          (Steps.of_eq (hst0.trans (hst1.trans (hst2.trans hst3)))
            (by rw [show usSym148Chk0.res.steps = 3 from rfl, show usSym148Chk1.res.steps = 3 from rfl,
                    show usSym148Chk2.res.steps = 3 from rfl, show usSym148Chk3.res.steps = 1 from rfl])
            (by rw [show usSym148Chk0.res.cycles = 3 from rfl, show usSym148Chk1.res.cycles = 3 from rfl,
                    show usSym148Chk2.res.cycles = 3 from rfl, show usSym148Chk3.res.cycles = 1 from rfl]))
          (by simp only [hu3, SymState.toState_pc, usSym148Chk3.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by simp only [hu3, SymState.toState_getReg, usSym148Chk3.res, RegFile.get, E.eval, nl148, h10, h20, h30, ↓reduceIte])
          hreg3 hmem3

/-- Loop `[64..89]` extracting `40 × 4 = 160` base-148 digits (`19..178`) with 4-tier limb shrinkage. -/
theorem us_148_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unpack_sig)
    (hdml : CodeAt image (base - 0x40#64) CODE_divmod_limbs32)
    (hbase4 : base.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1360) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 40) (s : MachineState),
      LimbsInMem s (nl148 k) (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * k))) →
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (19 + 4 * k) →
      s.pc = base + BitVec.ofNat 64 (4 * 64) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = 40#64 →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) →
      s.getReg .x20 = BitVec.ofNat 64 (148 ^ 4) →
      ∃ t : MachineState,
        Steps image s (sumSt148 rem k) (sumCyc148 rem k) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 90) ∧
        LimbsInMem t 1 (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ 160)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) 179 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s t ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * 179)] s t := by
  have h148_4_lt : (148 : Nat) ^ 4 < 2 ^ 32 := by decide
  have h148_4_pos : (0 : Nat) < 148 ^ 4 := by decide
  have hnl_bounds : ∀ k < 40, 1 ≤ nl148 k ∧ nl148 k ≤ 37 := fun k _ => by unfold nl148; split_ifs <;> omega
  have hshrink_next : ∀ k < 39,
      v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1))) < 2 ^ (32 * nl148 (k + 1)) := fun k hk => by
    have hPpos : 0 < smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1)) := by
      rw [smallHead_prod_val]; positivity
    have hmono : ∀ a b, a ≤ b →
        smallHeadList.prod * 176 ^ 9 * 148 ^ a ≤ smallHeadList.prod * 176 ^ 9 * 148 ^ b := fun a b hab =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab)
    unfold nl148
    split_ifs with h1 h2 h3
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_19 (Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_left (smallHeadList.prod * 176 ^ 9) (Nat.one_le_pow (4 * (k + 1)) 148 (by decide))
        simpa using this)))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_148_10 (Nat.mul_le_mul_right _ (hmono 40 _ (by omega))))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_148_20 (Nat.mul_le_mul_right _ (hmono 80 _ (by omega))))
    · exact div_lt_of_lt_mul_le hv0 hPpos (le_trans shrink_148_30 (Nat.mul_le_mul_right _ (hmono 120 _ (by omega))))
  have hstep1 : ∀ (k : Nat) (hk : k < 40) (s : MachineState)
      (hlimbs : LimbsInMem s (nl148 k) (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * k))))
      (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) (19 + 4 * k))
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * 64))
      (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
      (hx9 : s.getReg .x9 = 40#64)
      (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)))
      (hx20 : s.getReg .x20 = BitVec.ofNat 64 (148 ^ 4)),
      ∃ u : MachineState,
        Steps image s (iterSt148 k) (iterCyc148 k) u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 40 then 64 else 90)) ∧
        u.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧
        u.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * (k + 1))) ∧
        LimbsInMem u (nl148 k) (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1)))) ∧
        SmallDigsInMem u (FracCodec.decode smallRadList v0) (19 + 4 * (k + 1)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x18, .x28, .x29] s u ∧
        MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] s u := by
    intro k hk s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u1, hstSel, hu1pc, hu1_10, hu1_11, hregSel, hmemSel⟩ :=
      us148_select_nl hcode k hk s hpc hx8 hx20
    have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1ffe94#21)) := by
      rw [CodeAt.fetch_at hcode 75 _ us_jal_75 u1 hu1pc, dec_jal_75]
    have hjal := Steps.of_jal_ra hf_jal
    set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffe94#21) with hu2
    have hu2pc : u2.pc = base - 0x40#64 := by
      change u1.pc + signExtend21 0x1ffe94#21 = base - 0x40#64
      rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 75) + signExtend21 0x1ffe94#21 = -0x40#64 by decide,
        ← sub_eq_add_neg]
    have hnlB := hnl_bounds k hk
    set curV := v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * k))
    obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
      divmodLimbs32_spec hdml (nl148 k) curV (148 ^ 4) hnlB.1 (by omega) h148_4_pos h148_4_lt u2 hu2pc
        ⟨hlimbs.1, fun i hi => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSel]; exact hlimbs.2 i hi⟩
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_10])
        (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_11])
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 76) := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
      exact jal_ret_pc_eq hbase4 75 (by decide)
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 k := by
      rw [hregD .x8 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x8 (by decide), hx8]
    have hu3_9 : u3.getReg .x9 = 40#64 := by
      rw [hregD .x9 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x9 (by decide), hx9]
    have hu3_18 : u3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) := by
      rw [hregD .x18 (by decide), hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregSel .x18 (by decide), hx18]
    have hda_off : ∀ j < 4, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) + BitVec.ofNat 64 (8 * j) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j)) := fun j _ => by
      rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
    have hda_toNat : ∀ j < 4, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j))).toNat =
        0x1a00 + 8 * (19 + 4 * k + j) := fun j hj => by
      rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hda_ne : ∀ j1 j2, j1 < 4 → j2 < 4 → j1 ≠ j2 →
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j1)) ≠
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j2)) := fun j1 j2 h1 h2 hne heq => by
      have h := congrArg BitVec.toNat heq; rw [hda_toNat j1 h1, hda_toNat j2 h2] at h; omega
    have hda_valid : ∀ j < 4, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + j))) 8 = true := fun j hj =>
      accessValid_of_nat _ 8 (by rw [hda_toNat j hj]; unfold MEMORY_BYTES; omega) (by rw [hda_toNat j hj]; omega)
    have hsubQ : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) us148Post := by
      simpa [us148Post, sliceCode] using CodeAt.sub hcode 76 14 (by decide)
    have hoblQ : usSym148Post.res.obligs u3 := by
      simp only [Result.obligs, usSym148Post.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_18, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
        show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
        show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
        hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), and_true]
      exact ⟨hda_valid 3 (by decide), hda_valid 2 (by decide), hda_valid 1 (by decide),
             by simpa only [Nat.add_zero] using hda_valid 0 (by decide)⟩
    have hstQ := symRun_reloc usSym148Post usIndep148Post hsubQ u3 hu3pc' hoblQ
    set u4 := usSym148Post.res.st.toState u3 _ with hu4
    have hregQ : RegsPreserved [.x5, .x6, .x8, .x10, .x18] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemQ : MemEqOutside [(0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] u3 u4 := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu4, SymState.toState_getMem, memEval_eq_of_ne u3 _ a (by
        intro kv hkv; simp only [usSym148Post.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;> (
          intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hu3_18, BitVec.add_zero,
            show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
            show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
            show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
            hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)] at h1
          try rw [show 8 * (19 + 4 * k) = 8 * (19 + 4 * k + 0) by omega] at h1
          rw [hda_toNat _ (by decide)] at h1; omega))]
    have hmem_s4 : MemEqOutside [(0x1800, 0x1960), (0x1a00 + 8 * (19 + 4 * k), 0x1a00 + 8 * (19 + 4 * (k + 1)))] s u4 := by
      intro a ha
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemQ a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega),
          hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSel]
    have hq_lt64 : curV % 148 ^ 4 < 2 ^ 64 := lt_trans (Nat.mod_lt _ h148_4_pos) (by decide)
    have hq1_lt64 : (curV % 148 ^ 4) / 148 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt64
    have hq2_lt64 : ((curV % 148 ^ 4) / 148) / 148 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt64
    have hdm4 := div_mod_pow4 curV 148 (by decide)
    have hrad_split : smallRadList = (smallHeadList ++ List.replicate 9 176 ++ List.replicate (4 * k) 148) ++
        (148 :: 148 :: 148 :: 148 :: List.replicate (162 - 4 * (k + 1)) 148) := by
      rw [smallRadList_eq_split]
      have hrep : List.replicate 162 148 =
          List.replicate (4 * k) 148 ++ (148 :: 148 :: 148 :: 148 :: List.replicate (162 - 4 * (k + 1)) 148) := by
        conv_lhs => rw [show (162 : Nat) = 4 * k + (4 + (162 - 4 * (k + 1))) by omega, List.replicate_add, List.replicate_add]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rw [hrep]; simp only [List.append_assoc]
    have hpref_len : (smallHeadList ++ List.replicate 9 176 ++ List.replicate (4 * k) 148).length = 19 + 4 * k := by
      simp only [List.length_append, List.length_replicate, smallHeadList_len]
    have hpref_prod : (smallHeadList ++ List.replicate 9 176 ++ List.replicate (4 * k) 148).prod =
        smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * k) := by
      simp only [List.prod_append, List.prod_replicate]
    have hdig_at : ∀ j < 4, (FracCodec.decode smallRadList v0).getD (19 + 4 * k + j) 0 =
        match j with
        | 0 => curV % 148
        | 1 => (curV / 148) % 148
        | 2 => (curV / 148 ^ 2) % 148
        | _ => (curV / 148 ^ 3) % 148 := fun j hj => by
      conv_lhs => rw [hrad_split, decode_append, hpref_prod]
      have hlen : (FracCodec.decode (smallHeadList ++ List.replicate 9 176 ++ List.replicate (4 * k) 148) v0).length = 19 + 4 * k := by
        rw [FracCodec.length_decode]; exact hpref_len
      conv_lhs => arg 2; rw [← hlen]
      rw [decode_getD_append_right]
      simp only [FracCodec.decode_cons]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · change ((curV / 148) / 148) % 148 = (curV / 148 ^ 2) % 148
        rw [Nat.div_div_eq_div_mul]; rfl
      · change (((curV / 148) / 148) / 148) % 148 = (curV / 148 ^ 3) % 148
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) + 32#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * (k + 1))) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hlimbs_eq : curV / 148 ^ 4 = v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1))) := by
      dsimp only [curV]; rw [Nat.div_div_eq_div_mul, Nat.mul_assoc, ← pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hlimbs4 : LimbsInMem u4 (nl148 k) (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1)))) := by
      rw [hlimbs_eq] at hlimbs3
      exact hlimbs3.of_memEqOutside (by omega) hmemQ (by intro r hr; simp at hr; subst hr; omega)
    have hult_eq : (BitVec.ofNat 64 (k + 1)).ult 40#64 = decide (k + 1 < 40) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : k + 1 < 2 ^ 64), show (40#64 : Word).toNat = 40 from rfl]
    have h148_bv : (148#64 : Word) = BitVec.ofNat 64 148 := rfl
    have hda0 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k)) =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (19 + 4 * k + 0)) := by simp
    refine ⟨u4,
      Steps.of_eq (hstSel.trans (hjal.trans (hstD.trans hstQ)))
        (by rw [show usSym148Post.res.steps = 14 from rfl]; unfold iterSt148; omega)
        (by rw [show usSym148Post.res.cycles = 32 from rfl]; unfold iterCyc148; omega),
      by simp only [hu4, SymState.toState_pc, usSym148Post.res, E.eval, BinOp.eval, CmpOp.eval,
           hu3_8, hu3_9, hadd1, hult_eq]
         by_cases hkn : k + 1 < 40
         · simp only [hkn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [hu4, SymState.toState_getReg, usSym148Post.res, RegFile.get, E.eval, BinOp.eval, hu3_8, hadd1],
      by simp only [hu4, SymState.toState_getReg, usSym148Post.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hnext18],
      hlimbs4,
      fun i hi => by
        by_cases hiold : i < 19 + 4 * k
        · have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem_s4 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hiold
        · rcases (show i = 19 + 4 * k + 0 ∨ i = 19 + 4 * k + 1 ∨ i = 19 + 4 * k + 2 ∨ i = 19 + 4 * k + 3 by omega) with
            rfl | rfl | rfl | rfl
          · rw [hdig_at 0 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym148Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [hda0, if_neg (hda_ne 0 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 2 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 0 1 (by decide) (by decide) (by decide)), if_pos rfl,
                h148_bv, rv64_remu_ofNat _ 148 hq_lt64 (by decide) (by decide), hdm4.1]
          · rw [hdig_at 1 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym148Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 1 3 (by decide) (by decide) (by decide)),
                if_neg (hda_ne 1 2 (by decide) (by decide) (by decide)), if_pos trivial,
                h148_bv, rv64_divu_ofNat _ 148 hq_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 148 hq1_lt64 (by decide) (by decide), hdm4.2.1]
          · rw [hdig_at 2 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym148Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide)]
            rw [if_neg (hda_ne 2 3 (by decide) (by decide) (by decide)), if_pos trivial,
                h148_bv, rv64_divu_ofNat _ 148 hq_lt64 (by decide) (by decide),
                rv64_divu_ofNat _ 148 hq1_lt64 (by decide) (by decide),
                rv64_remu_ofNat _ 148 hq2_lt64 (by decide) (by decide), hdm4.2.2.1]
          · rw [hdig_at 3 (by decide)]
            simp only [hu4, SymState.toState_getMem, usSym148Post.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu3_18, hu3_10, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
              show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
              hda_off 1 (by decide), hda_off 2 (by decide), hda_off 3 (by decide), ↓reduceIte,
              h148_bv, rv64_divu_ofNat _ 148 hq_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 148 hq1_lt64 (by decide) (by decide),
              rv64_divu_ofNat _ 148 hq2_lt64 (by decide) (by decide), hdm4.2.2.2.1],
      fun r hr => by
        have h1 : u4.getReg r = u3.getReg r := hregQ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
        have h2 : u3.getReg r = u2.getReg r := hregD r (by intro h; apply hr; simp [divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have h3 : u2.getReg r = u1.getReg r := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide)]
        have h4 : u1.getReg r = s.getReg r := hregSel r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)
        exact h1.trans (h2.trans (h3.trans h4)),
      hmem_s4⟩
  intro rem
  induction rem with
  | zero =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hk39 : k = 39 := by omega
    subst hk39
    obtain ⟨u, hst1, hupc, _, _, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 39 (by decide) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hlimbs1 : LimbsInMem u 1 (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ 160)) :=
      hlimbsU.shrink (by decide) (div_lt_of_lt_mul_le hv0 (by rw [smallHead_prod_val]; positivity) shrink_148_40)
    exact ⟨u, hst1, by simpa using hupc, hlimbs1, hdigsU, hregU, hmemU⟩
  | succ rem ih =>
    intro k hkr s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    obtain ⟨u, hst1, hupc, hu8, hu18, hlimbsU, hdigsU, hregU, hmemU⟩ :=
      hstep1 k (by omega) s hlimbs hdigs hpc hx8 hx9 hx18 hx20
    have hnl_le : nl148 (k + 1) ≤ nl148 k := by unfold nl148; split_ifs <;> omega
    have hlimbsN : LimbsInMem u (nl148 (k + 1)) (v0 / (smallHeadList.prod * 176 ^ 9 * 148 ^ (4 * (k + 1)))) :=
      hlimbsU.shrink hnl_le (hshrink_next k (by omega))
    obtain ⟨t, hstT, htpc, htLimbs, htDigs, hregT, hmemT⟩ :=
      ih (k + 1) (by omega) u hlimbsN hdigsU (by simpa [show k + 1 < 40 by omega] using hupc)
        hu8 (by rw [hregU .x9 (by decide), hx9]) hu18 (by rw [hregU .x20 (by decide), hx20])
    exact ⟨t, hst1.trans hstT, htpc, htLimbs, htDigs,
      hregU.trans hregT (fun _ h => h) (fun _ h => h),
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmemT a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
            hmemU a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops
