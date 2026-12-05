import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerRead

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

shrincs_block entrySym := symRun {} (block 257 10) 0x1000#64 12

theorem entryIndep : allPcIndep (block 257 10) = true := rfl
theorem entryPres : regFilePreserved [.x2,.x17,.x22,.x23] entrySym.res.st.regs = true := rfl

theorem layer_prologue {image : Image} {base : Word}
    (hcode : CodeAt image base (block 257 10))
    (height : Nat) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height) :
    ∃ s1 : MachineState,
      Steps image s 10 10 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 10) ∧
      RegsPreserved [.x2, .x17, .x22, .x23] s s1 ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s s1 ∧
      (s1.getMem (s.getReg .x2 - 48#64) = s.getReg .x1 ∧
        s1.getMem (s.getReg .x2 - 48#64 + 8#64) = s.getReg .x22 ∧
        s1.getMem (s.getReg .x2 - 48#64 + 16#64) = s.getReg .x23 ∧
        s1.getMem (s.getReg .x2 - 48#64 + 24#64) = s.getReg .x24 ∧
        s1.getMem (s.getReg .x2 - 48#64 + 32#64) = s.getReg .x25) ∧
      s1.getReg .x2 = s.getReg .x2 - 48#64 ∧
      s1.getReg .x22 = s.getReg .x20 ∧
      s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) ∧
      s1.getReg .x17 = 1#64 := by
  set sp := s.getReg .x2
  have hsp_sub_nat : ∀ k : Nat, k ≤ 48 → (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsp_m16 : s.getReg .x2 + 0xfffffffffffffff0#64 = sp - 48#64 + 32#64 := by change sp + _ = _; bv_omega
  have hsp_m24 : s.getReg .x2 + 0xffffffffffffffe8#64 = sp - 48#64 + 24#64 := by change sp + _ = _; bv_omega
  have hsp_m32 : s.getReg .x2 + 0xffffffffffffffe0#64 = sp - 48#64 + 16#64 := by change sp + _ = _; bv_omega
  have hsp_m40 : s.getReg .x2 + 0xffffffffffffffd8#64 = sp - 48#64 + 8#64 := by change sp + _ = _; bv_omega
  have hsp_m48 : s.getReg .x2 + 0xffffffffffffffd0#64 = sp - 48#64 := by change sp + _ = _; bv_omega
  have hsubPro : CodeAt image (base + BitVec.ofNat 64 (4*0)) (block 257 10) := by simpa using hcode
  have hoblPro : entrySym.res.obligs s := by
    simp only [Result.obligs, entrySym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp_m16, hsp_m24, hsp_m32, hsp_m40, hsp_m48]
    refine ⟨accessValid_of_nat _ 8 (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega)
              (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega)
        (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega),
      accessValid_of_nat _ 8 (by have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
        (by have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)⟩
  have hstPro : Steps image s 10 10 _ :=
    Steps.of_eq (symRun_reloc entrySym entryIndep hsubPro s (by simpa using hpc) hoblPro) rfl rfl
  set s1 := entrySym.res.st.toState s (entrySym.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, entrySym.res, E.eval]
    simpa using bv_reloc_idx base 0 10
  have hregsPro : RegsPreserved [.x2, .x17, .x22, .x23] s s1 := SymState.regsPreserved entryPres s _
  have hmemPro : MemEqOutside [(sp.toNat - 48, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 48, sp.toNat) (by simp)
    simp only [entrySym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m16]; intro heq
      rw [heq, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m24]; intro heq
      rw [heq, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m32]; intro heq
      rw [heq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m40]; intro heq
      rw [heq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m48]; intro heq
      have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
      rw [heq, h0] at h1; omega
  have hhighPro : HighMemEqOutside (htBuildTreeMem sp) s s1 :=
    (HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by
      simp at hr; rw [hr]; exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
  have hnarrPro : ∀ W, NarrEqExcept W s s1 := fun W =>
    NarrEqExcept.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; right; omega)
  have hsp_saved : s1.getMem (sp - 48#64) = s.getReg .x1 ∧
      s1.getMem (sp - 48#64 + 8#64) = s.getReg .x22 ∧
      s1.getMem (sp - 48#64 + 16#64) = s.getReg .x23 ∧
      s1.getMem (sp - 48#64 + 24#64) = s.getReg .x24 ∧
      s1.getMem (sp - 48#64 + 32#64) = s.getReg .x25 := by
    have hne : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → sp - 48#64 + BitVec.ofNat 64 a ≠ sp - 48#64 + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
      have := congrArg BitVec.toNat heq; rw [hsp_sub_nat a (by omega), hsp_sub_nat b (by omega)] at this; omega
    have hstk_ne0 : ∀ (c : Word) (b : Nat), 0 < b → b ≤ 32 →
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
        sp - 48#64 ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun c b hb1 hb2 hc => by
      dsimp only [Addr.eval, E.eval]; rw [hc]
      have h := hne 0 b (by omega) hb2 (by omega)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
    have hstk_ne : ∀ (a : Nat) (c : Word) (b : Nat), a ≤ 32 → b ≤ 32 → a ≠ b →
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
        sp - 48#64 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c b ha hb hab hc => by
      dsimp only [Addr.eval, E.eval]; rw [hc]; exact hne a b ha hb hab
    have hstk_eq0 : sp - 48#64 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffd0#64⟩ := by
      dsimp only [Addr.eval, E.eval]; exact hsp_m48.symm
    have hstk_eq : ∀ (a : Nat) (c : Word),
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 a →
        sp - 48#64 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c hc => by
      dsimp only [Addr.eval, E.eval]; exact hc.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [entrySym.res, memEval]
      rw [if_neg (hstk_ne0 _ 32 (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne0 _ 24 (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne0 _ 16 (by omega) (by omega) hsp_m32),
          if_neg (hstk_ne0 _ 8 (by omega) (by omega) hsp_m40),
          if_pos hstk_eq0]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [entrySym.res, memEval]
      rw [if_neg (hstk_ne 8 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 8 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne 8 _ 16 (by omega) (by omega) (by omega) hsp_m32),
          if_pos (hstk_eq 8 _ hsp_m40)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [entrySym.res, memEval]
      rw [if_neg (hstk_ne 16 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 16 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_pos (hstk_eq 16 _ hsp_m32)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [entrySym.res, memEval]
      rw [if_neg (hstk_ne 24 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_pos (hstk_eq 24 _ hsp_m24)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [entrySym.res, memEval]
      rw [if_pos (hstk_eq 32 _ hsp_m16)]; rfl
  have hs1_2 : s1.getReg .x2 = sp - 48#64 := by
    simp only [s1, SymState.toState_getReg, entrySym.res, RegFile.get, E.eval, BinOp.eval, hsp_m48]
  have hs1_22 : s1.getReg .x22 = s.getReg .x20 := by
    simp [s1, entrySym.res, RegFile.get, E.eval]
  have hs1_23 : s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    simp only [s1, SymState.toState_getReg, entrySym.res, RegFile.get, E.eval, BinOp.eval, hs3]
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : height < 64),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul]
  have hs1_17 : s1.getReg .x17 = 1#64 := by simp [s1, entrySym.res, RegFile.get, E.eval]
  exact ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hsp_saved, hs1_2, hs1_22, hs1_23, hs1_17⟩

theorem layer_epilogue {image : Image}
    (lay : Layout image)
    (sp : Word) (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s2 : MachineState) (hpc : s2.pc = base + BitVec.ofNat 64 (4 * 209))
    (hx2 : s2.getReg .x2 = sp - 48#64) :
    ∃ t : MachineState,
      Steps image s2 7 7 t ∧
      t.pc = s2.getMem (sp - 48#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s2.getMem (sp - 48#64) ∧
      t.getReg .x2 = sp ∧
      t.getReg .x22 = s2.getMem (sp - 48#64 + 8#64) ∧
      t.getReg .x23 = s2.getMem (sp - 48#64 + 16#64) ∧
      t.getReg .x24 = s2.getMem (sp - 48#64 + 24#64) ∧
      t.getReg .x25 = s2.getMem (sp - 48#64 + 32#64) ∧
      RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25] s2 t ∧
      (∀ a, t.getMem a = s2.getMem a) := by
  have hsp_sub_nat : ∀ k : Nat, k ≤ 48 → (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsubEpi : CodeAt image (PC 209) hbtBlkEpilogue := lay.slice 209 6 (by decide)
  have hoblEpi : hbtSymEpilogue.res.obligs s2 := by
    simp only [Result.obligs, hbtSymEpilogue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx2, BitVec.add_zero]
    exact ⟨accessValid_of_nat _ 8 (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega)
        (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega)
        (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega),
      accessValid_of_nat _ 8 (by have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0; omega)
        (by have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0; omega)⟩
  have hstEpi := symRun_reloc hbtSymEpilogue hbtIndepEpilogue hsubEpi s2 hpc hoblEpi
  set s4 := hbtSymEpilogue.res.st.toState s2 (hbtSymEpilogue.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 209) - 0x1000#64))
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 215) := by
    simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; exact bv_reloc_idx base 209 6
  have hstRet := Steps.of_ret lay.codeAt 215 (show code[215]? = some 0x00008067#32 from rfl) s4 hpc4
  have hregsEpi : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25] s2 s4 := SymState.regsPreserved hbtPresEpilogue s2 _
  have hmemEpi : ∀ a, s4.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilEpilogue s2 _
  have h_ra : s4.getReg .x1 = s2.getMem (sp - 48#64) := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, hx2]
  have h_sp : s4.getReg .x2 = sp := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hx2]
    bv_omega
  have h_22 : s4.getReg .x22 = s2.getMem (sp - 48#64 + 8#64) := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hx2]
  have h_23 : s4.getReg .x23 = s2.getMem (sp - 48#64 + 16#64) := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hx2]
  have h_24 : s4.getReg .x24 = s2.getMem (sp - 48#64 + 24#64) := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hx2]
  have h_25 : s4.getReg .x25 = s2.getMem (sp - 48#64 + 32#64) := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hx2]
  refine ⟨s4.setPC (s4.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstEpi.trans hstRet) rfl rfl, ?_,
    by rw [MachineState.getReg_setPC]; exact h_ra, by rw [MachineState.getReg_setPC]; exact h_sp,
    by rw [MachineState.getReg_setPC]; exact h_22, by rw [MachineState.getReg_setPC]; exact h_23,
    by rw [MachineState.getReg_setPC]; exact h_24, by rw [MachineState.getReg_setPC]; exact h_25,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregsEpi r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmemEpi a⟩
  change s4.getReg .x1 &&& ~~~1#64 = _; rw [h_ra]

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
