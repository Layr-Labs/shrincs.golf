import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

/-!
# `S = 2,899 B` `ht_build_tree` on the merged layers `0..2` (`BuildTreeSign`)

Sign-side companion of `SignBuildTree.lean` (not needed by `Certificate` through `keygen`; consumed by `SignProof`).
- `hbtPrologue_spec` / `hbtEpilogue_spec`: the `rel 0..9` prologue and the `hbt_tree_done` epilogue (`rel 233..239`).
- `hbtMergeChild_spec`: the merged-root store (`rel 159..161`, `170..190`): the two root children go to
  `CHILD[0]`, `CHILD[1]` (`ChildAt`) and no `wireH` is queried.
- `htBuildTreeMerged_spec`: for `layer ≠ 3` the whole call lockstep-simulates `treeTopHM … height`
  (`= Scheme.treeTopM` at `height = htHeight layer`, `treeTopM_eq_treeTopHM`): both height-`(height - 1)` halves by
  `treehashM`, saved chains and the `height` auth nodes in `NARR`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `ht_build_tree` prologue (`rel 0..9`): push `ra, s6..s9`, `a7 ← 1`, `s6 ← 0`, `s7 ← 2^height`. -/
theorem hbtPrologue_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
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
      s1.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ height) ∧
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
  have hsubPro := lay.seg0_sub 0 10 (by decide)
  have hoblPro : hbtSymPrologue.res.obligs s := by
    simp only [Result.obligs, hbtSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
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
    Steps.of_eq (symRun_reloc hbtSymPrologue hbtIndepPrologue hsubPro s (by simpa using hpc) hoblPro) rfl rfl
  set s1 := hbtSymPrologue.res.st.toState s (hbtSymPrologue.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, hbtSymPrologue.res, E.eval]
    simpa using bv_reloc_idx base 0 10
  have hregsPro : RegsPreserved [.x2, .x17, .x22, .x23] s s1 := SymState.regsPreserved hbtPresPrologue s _
  have hmemPro : MemEqOutside [(sp.toNat - 48, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 48, sp.toNat) (by simp)
    simp only [hbtSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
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
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne0 _ 32 (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne0 _ 24 (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne0 _ 16 (by omega) (by omega) hsp_m32),
          if_neg (hstk_ne0 _ 8 (by omega) (by omega) hsp_m40),
          if_pos hstk_eq0]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 8 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 8 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne 8 _ 16 (by omega) (by omega) (by omega) hsp_m32),
          if_pos (hstk_eq 8 _ hsp_m40)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 16 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 16 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_pos (hstk_eq 16 _ hsp_m32)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 24 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_pos (hstk_eq 24 _ hsp_m24)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_pos (hstk_eq 32 _ hsp_m16)]; rfl
  have hs1_2 : s1.getReg .x2 = sp - 48#64 := by
    simp only [s1, SymState.toState_getReg, hbtSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hsp_m48]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ height) := by
    simp [s1, hbtSymPrologue.res, RegFile.get, E.eval]
  have hs1_23 : s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    simp only [s1, SymState.toState_getReg, hbtSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hs3]
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : height < 64),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul]
  have hs1_17 : s1.getReg .x17 = 1#64 := by simp [s1, hbtSymPrologue.res, RegFile.get, E.eval]
  exact ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hsp_saved, hs1_2, hs1_22, hs1_23, hs1_17⟩

/-- `hbt_tree_done` epilogue (`rel 233..239`): pop `ra, s6..s9`, `sp += 48`, `ret`. -/
theorem hbtEpilogue_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (sp : Word) (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s2 : MachineState) (hpc : s2.pc = base + BitVec.ofNat 64 (4 * (233 + cs)))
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
  have hsubEpi := lay.seg7_epi_sub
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
  set s4 := hbtSymEpilogue.res.st.toState s2 (hbtSymEpilogue.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (233 + cs)) - 0x1000#64))
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * (239 + cs)) := by
    simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; simpa [show 233 + cs + 6 = 239 + cs by omega] using bv_reloc_idx base (233 + cs) 6
  have hstRet := Steps.of_ret lay.hSeg7_tail 6 hbtSeg7_tail_6 s4
    (by rw [hpc4, BitVec.add_assoc, bv_ofNat_add]; exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega))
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

/-- The merged root's two children in `CHILD[0]` (`0x2a40`) and `CHILD[1]` (`0x2a60`), 24 bytes each. -/
def ChildAt (s : MachineState) (l r : Node) : Prop :=
  s.getMem ADDR_CHILD = nodeLo0 l ∧ s.getMem (ADDR_CHILD + 8#64) = nodeLo1 l ∧
  s.getMem (ADDR_CHILD + 16#64) = BitVec.ofNat 64 (nodeHiBit l) ∧
  s.getMem (ADDR_CHILD + 32#64) = nodeLo0 r ∧ s.getMem (ADDR_CHILD + 40#64) = nodeLo1 r ∧
  s.getMem (ADDR_CHILD + 48#64) = BitVec.ofNat 64 (nodeHiBit r)

theorem ChildAt.of_eq {s t : MachineState} {l r : Node} (h : ChildAt s l r)
    (hm : ∀ x, t.getMem x = s.getMem x) : ChildAt t l r :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2.1, (hm _).trans h.2.2.2.1,
    (hm _).trans h.2.2.2.2.1, (hm _).trans h.2.2.2.2.2⟩

/-- Merged-root store (`layer ≠ 3`, top merge `h + 1 = height`): `rel 159..161`, `170..190` → `hbt_tree_done`
    (`rel 233`). The left child (from `TSTACK[h]`) and the right child (`a4..a6`) go to `CHILD`; nothing is hashed. -/
theorem hbtMergeChild_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer height h : Nat) (left right : Node)
    (hl : layer < 16) (hlm : layer ≠ 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlast : h + 1 = height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * 0 + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    ∃ t : MachineState,
      Steps image s 24 24 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (233 + cs)) ∧
      ChildAt t left right ∧
      RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x2a40, 0x2a80)] s t := by
  obtain ⟨t1, hst1, hpc1, h25, h28, h29, h30, hregs1, hmem1⟩ :=
    hbtMergeLoad_spec lay height h 0 left hh1 hh2 (by omega) (by omega) s hpc hs3 hs8 hs9 ht0 ht8 ht16
  rw [if_pos hlast] at hpc1
  have hsubMC := lay.seg6a_sub 21 2 (by decide)
  have hstMC := symRun_reloc hbtSymMergeChk hbtIndepMergeChk hsubMC t1 hpc1 trivial
  set t2 := hbtSymMergeChk.res.st.toState t1 (hbtSymMergeChk.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * (159 + cs + 21)) - 0x1000#64))
  have hregsMC : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved hbtPresMergeChk t1 _
  have hmemMC : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hbtMemNilMergeChk t1 _
  have hne3 := bv_layer_ne_3 hl hlm
  have hpc2 : t2.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 23)) := by
    simp only [t2, SymState.toState_pc, hbtSymMergeChk.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1,
      beq_false_of_ne hne3, Bool.false_eq_true, ↓reduceIte]
    simpa [show 159 + cs + 21 + 2 = 159 + cs + 23 by omega] using bv_reloc_idx base (159 + cs + 21) 2
  have hsubCS := lay.seg6a_sub 23 9 (by decide)
  have hoblCS : hbtSymChildStore.res.obligs t2 := by
    simp [Result.obligs, hbtSymChildStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstCS := symRun_reloc hbtSymChildStore hbtIndepChildStore hsubCS t2 hpc2 hoblCS
  set t3 := hbtSymChildStore.res.st.toState t2 (hbtSymChildStore.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 23)) - 0x1000#64))
  have hregsCS : RegsPreserved [.x6] t2 t3 := SymState.regsPreserved hbtPresChildStore t2 _
  have hmemCS : MemEqOutside [(0x2a40, 0x2a80)] t2 t3 := by
    apply SymState.memEqOutside t2 _
    intro kv hkv a ha; have h1 := ha (0x2a40, 0x2a80) (by simp)
    simp only [hbtSymChildStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hx28 : t2.getReg .x28 = nodeLo0 left := by rw [hregsMC .x28 (by decide), h28]
  have hx29 : t2.getReg .x29 = nodeLo1 left := by rw [hregsMC .x29 (by decide), h29]
  have hx30 : t2.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) := by rw [hregsMC .x30 (by decide), h30]
  have hx14 : t2.getReg .x14 = nodeLo0 right := by rw [hregsMC .x14 (by decide), hregs1 .x14 (by decide), ha4]
  have hx15 : t2.getReg .x15 = nodeLo1 right := by rw [hregsMC .x15 (by decide), hregs1 .x15 (by decide), ha5]
  have hx16 : t2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by
    rw [hregsMC .x16 (by decide), hregs1 .x16 (by decide), ha6]
  refine ⟨t3, Steps.of_eq ((hst1.trans hstMC).trans hstCS) rfl rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    (hregs1.trans (hregsMC.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsCS.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmemCS a ha, hmemMC a, hmem1 a]⟩
  · simp only [t3, SymState.toState_pc, hbtSymChildStore.res, E.eval]; simpa [show 159 + cs + 23 + 51 = 233 + cs by omega] using bv_reloc_idx base (159 + cs + 23) 51
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx28]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx29]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx30]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx14]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx15]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx16]

/-- Return value of the merged tree: the root's children, the auth path (the last node is the sibling half)
    and the saved chains of the half that contains the target. -/
def treeTopRet (targetLeaf : Option Nat) (height : Nat)
    (lRes rRes : BitVec 256 × List Node × List Node) : (Node × Node) × List Node × List Node :=
  match targetLeaf with
  | none => ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), [], [])
  | some tl =>
      if tl / 2 ^ (height - 1) = 0 then
        ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
      else ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2)

/-- `Scheme.treeTopM` with the tree height as a parameter. -/
def treeTopHM (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (height : Nat) : OracleComp HashSpec ((Node × Node) × List Node × List Node) := do
  let lRes ← treehashM skSeed layer tree targetLeaf saveV (height - 1) 0
  let rRes ← treehashM skSeed layer tree targetLeaf saveV (height - 1) 1
  pure (treeTopRet targetLeaf height lRes rRes)

theorem treeTopM_eq_treeTopHM (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) :
    treeTopM skSeed layer tree targetLeaf saveV = treeTopHM skSeed layer tree targetLeaf saveV (htHeight layer) := by
  unfold treeTopM treeTopHM
  dsimp only
  refine bind_congr (fun lRes => ?_)
  obtain ⟨left, authL, svL⟩ := lRes
  dsimp only
  refine bind_congr (fun rRes => ?_)
  obtain ⟨right, authR, svR⟩ := rRes
  cases targetLeaf with
  | none => rfl
  | some tl => dsimp only [treeTopRet]; split_ifs <;> rfl

theorem hbtSubW_written {targetLeaf : Option Nat} {layer ob ab sI height k b j : Nat} (hk : k < height)
    (h : hbtSubW targetLeaf layer ob ab sI height k b j) :
    hbtWritten targetLeaf layer ob ab sI (htL layer) height j := by
  obtain ⟨tl, htl, ⟨_, hc | ⟨h', hh', hj⟩⟩ | ⟨_, _, hj⟩⟩ := h
  · exact ⟨by rw [htl]; simp, Or.inl hc⟩
  · exact ⟨by rw [htl]; simp, Or.inr ⟨h', by omega, hj⟩⟩
  · exact ⟨by rw [htl]; simp, Or.inr ⟨k, hk, hj⟩⟩

/-- Postcondition of a merged-layer `ht_build_tree` call. -/
def HbtMergedPost (s : MachineState) (targetLeaf : Option Nat) (layer ob ab sI height : Nat)
    (t : MachineState) (res : (Node × Node) × List Node × List Node) : Prop :=
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧
  ChildAt t res.1.1 res.1.2 ∧
  t.getReg .x17 = 1#64 ∧
  RegsPreserved htBuildTreeClob s t ∧
  HbtMemFrame (s.getReg .x2) (hbtWritten targetLeaf layer ob ab sI (htL layer) height) s t ∧
  (∀ tl, targetLeaf = some tl →
    res.2.1.length = height ∧
    res.2.2.length = htL layer ∧
    (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob sI ci) (res.2.2.getD ci 0)) ∧
    (∀ h < height, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0)))

/-- Merged layers (`layer ≠ 3`, i.e. `0..2`): a whole `ht_build_tree` call lockstep-simulates `treeTopHM`
    (`Scheme.treeTopM`): the root is not hashed, its two children are left in `CHILD`. -/
theorem htBuildTreeMerged_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree height ob ab sI : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl4 : layer < 4) (hlm : layer ≠ 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (htl_pres : ∀ tl, targetLeaf = some tl → tl < htN layer)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer))
    (hsave : ∀ tl, targetLeaf = some tl →
      sI < htL layer ∧ 8 + layer < ob ∧ ob + htL layer - 1 ≤ ab ∧ ab + height ≤ N_NARR ∧
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (treeTopHM skSeed layer tree targetLeaf saveV height)
      (htBuildTreeMaxSteps height)
      (fun t res cost =>
        HbtMergedPost s targetLeaf layer ob ab sI height t res ∧
        cost.steps ≤ htBuildTreeMaxSteps height ∧
        cost.cycles ≤ htBuildTreeMaxCycles height) := by
  obtain ⟨k, rfl⟩ : ∃ k, height = k + 1 := ⟨height - 1, by omega⟩
  have hl : layer < 16 := by omega
  obtain ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hsp_saved, hs1_2, hs1_22, hs1_23, hs1_17⟩ :=
    hbtPrologue_spec lay (k + 1) hh1 hh2 s hpc hsp_al hsp_lo hsp_hi hs3
  set sp := s.getReg .x2 with hspdef
  have h2pow_le : 2 ^ (k + 1) ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  have hkpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hhighPro : HighMemEqOutside (htBuildTreeMem sp) s s1 :=
    (HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by
      simp at hr; rw [hr]; exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
  have hnarrPro : ∀ W, NarrEqExcept W s s1 := fun W =>
    NarrEqExcept.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; right; omega)
  have hcfg : ∀ tl, targetLeaf = some tl →
      (∀ ci < htL layer, chainIdxNat layer ob sI ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob sI a = chainIdxNat layer ob sI b → a = b) ∧
      (∀ ci < htL layer, ∀ h < k + 1, chainIdxNat layer ob sI ci ≠ ab + h) ∧
      ab + (k + 1) ≤ N_NARR ∧ ob < 2 ^ 32 ∧ sI < 2 ^ 32 := fun tl htl => by
    obtain ⟨hs1L, hob, hab, habN, _⟩ := hsave tl htl
    have hL24 := htL_le_24 layer
    unfold N_NARR at habN ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_, habN, by omega, by omega⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  have hsave1 : ∀ (u : MachineState), HighMemEqOutside (htBuildTreeMem sp) s u →
      ∀ tl, targetLeaf = some tl →
        u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
          (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := fun u hu tl htl => by
    obtain ⟨_, _, _, _, hct, vf, hvf, hdigs⟩ := hsave tl htl
    exact ⟨by rw [hu.getMem_ctrs6 hsp_lo]; exact hct, vf, hvf, fun ci hci =>
      ⟨(hdigs ci hci).1, by rw [hu.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hdigs ci hci).2⟩⟩
  -- 1. left half `(k, 0)`
  have hleft := hbtSubtree_spec lay skSeed layer tree (k + 1) ob ab sI targetLeaf saveV sp
    hl hl4 (Or.inr hlm) hh1 hh2 htl_lt htl_pres hsp_al hsp_lo hsp_hi hcfg k 0 s1 (by omega)
    (by have := hpow_succ; omega) (fun _ => by omega) (fun h3 => absurd h3 hlm) hpc1
    hs1_2 (by rw [hregsPro .x8 (by decide), hs0]) (by rw [hregsPro .x9 (by decide), hs1])
    (by rw [hregsPro .x18 (by decide), hs2])
    (by rw [hregsPro .x19 (by decide), hs3]) (by rw [hregsPro .x20 (by decide), hs4])
    (by rw [hregsPro .x21 (by decide), hs5]) (by rw [hs1_22]; simp) hs1_23
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11]) hs1_17
    (by rw [hhighPro.getMem_low hsp_lo 16#64 (by decide), hsk0])
    (by rw [hhighPro.getMem_low hsp_lo 24#64 (by decide), hsk1])
    (by rw [hhighPro.getMem_htN hsp_lo layer hl4, hN])
    (hsave1 s1 hhighPro)
  unfold treeTopHM
  rw [show k + 1 - 1 = k from rfl]
  refine (SimRun.steps_then hstPro
    (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + 31)
      (P₂ := fun _ _ _ t res c =>
        HbtMergedPost s targetLeaf layer ob ab sI (k + 1) t res ∧
        c.steps ≤ 13 + subtreeMaxSteps k + 31 ∧ c.cycles ≤ 13 + subtreeMaxCycles k + 31)
      hleft (fun u1 lRes c1
        ⟨hu1_pc, hu1_22, hu1_24, hu1_25, hu1_14, hu1_15, hu1_16, _, hregsL, hhighL, hnarrL, hstkL, htsL,
          hinL, hsibL, hstL, hcyL⟩ _ => by
      -- 2. push the left half's root, advance to leaf `2^k`
      obtain ⟨u2, hstPush, hu2_pc, hu2_22, hu2_t0, hu2_t8, hu2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay (k + 1) k 0 (2 ^ k - 1) (merkleNodeOf lRes.1)
          hh1 hh2 (by omega) (by omega) (by rw [hpow_succ]; omega) u1 hu1_pc
          (by rw [hregsL .x19 (by decide), hregsPro .x19 (by decide), hs3])
          (by rw [hu1_22]; congr 1; omega)
          (by rw [hregsL .x23 (by decide), hs1_23]) hu1_24 hu1_25 hu1_14 hu1_15 hu1_16
      have hpush_disj : ∀ rng ∈ ([(0x1600 + 32 * k, 0x1600 + 32 * k + 24)] : List (Nat × Nat)),
          rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
      have hnarrPush : ∀ W, NarrEqExcept W u1 u2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
      have hhighPush : HighMemEqOutside (htBuildTreeMem sp) u1 u2 :=
        (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
          simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
      have hstkPush : StackSavedPreserved sp u1 u2 :=
        StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega)
      have hregs_1_2 : RegsPreserved hbtBodyClob s1 u2 := hregsL.trans hregsPush (by decide) (by decide)
      have hhigh_s_2 : HighMemEqOutside (htBuildTreeMem sp) s u2 := (hhighPro.trans hhighL).trans hhighPush
      -- 3. right half `(k, 1)`
      have hright := hbtSubtree_spec lay skSeed layer tree (k + 1) ob ab sI targetLeaf saveV sp
        hl hl4 (Or.inr hlm) hh1 hh2 htl_lt htl_pres hsp_al hsp_lo hsp_hi hcfg k 1 u2 (by omega)
        (by have := hpow_succ; omega) (fun _ => by omega) (fun h3 => absurd h3 hlm) hu2_pc
        (by rw [hregs_1_2 .x2 (by decide), hs1_2])
        (by rw [hregs_1_2 .x8 (by decide), hregsPro .x8 (by decide), hs0])
        (by rw [hregs_1_2 .x9 (by decide), hregsPro .x9 (by decide), hs1])
        (by rw [hregs_1_2 .x18 (by decide), hregsPro .x18 (by decide), hs2])
        (by rw [hregs_1_2 .x19 (by decide), hregsPro .x19 (by decide), hs3])
        (by rw [hregs_1_2 .x20 (by decide), hregsPro .x20 (by decide), hs4])
        (by rw [hregs_1_2 .x21 (by decide), hregsPro .x21 (by decide), hs5])
        (by rw [hu2_22]; congr 1; omega)
        (by rw [hregs_1_2 .x23 (by decide), hs1_23])
        (by rw [hregs_1_2 .x26 (by decide), hregsPro .x26 (by decide), hs10])
        (by rw [hregs_1_2 .x27 (by decide), hregsPro .x27 (by decide), hs11])
        (by rw [hregs_1_2 .x17 (by decide), hs1_17])
        (by rw [hhigh_s_2.getMem_low hsp_lo 16#64 (by decide), hsk0])
        (by rw [hhigh_s_2.getMem_low hsp_lo 24#64 (by decide), hsk1])
        (by rw [hhigh_s_2.getMem_htN hsp_lo layer hl4, hN])
        (hsave1 u2 hhigh_s_2)
      refine (SimRun.bind (m₂ := 31)
        (P₂ := fun _ _ _ t res c =>
          HbtMergedPost s targetLeaf layer ob ab sI (k + 1) t res ∧ c.steps ≤ 31 ∧ c.cycles ≤ 31)
        (SimRun.steps_then hstPush hright)
        (fun u3 rRes c2 ⟨c2', ⟨hu3_pc, hu3_22, hu3_24, hu3_25, hu3_14, hu3_15, hu3_16, _, hregsR, hhighR,
            hnarrR, hstkR, htsR, hinR, hsibR, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          have hregs_1_3 : RegsPreserved hbtBodyClob s1 u3 := hregs_1_2.trans hregsR (by decide) (by decide)
          have hts_k := htsR k le_rfl (by omega)
          -- 4. merged root: children to `CHILD`, jump to `hbt_tree_done`
          obtain ⟨u4, hstMC, hu4_pc, hchild, hregsMC, hmemMC⟩ :=
            hbtMergeChild_spec lay layer (k + 1) k (merkleNodeOf lRes.1) (merkleNodeOf rRes.1)
              hl hlm hh1 hh2 rfl u3 hu3_pc
              (by rw [hregs_1_3 .x9 (by decide), hregsPro .x9 (by decide), hs1])
              (by rw [hregs_1_3 .x19 (by decide), hregsPro .x19 (by decide), hs3])
              hu3_24 hu3_25 hu3_14 hu3_15 hu3_16
              (hts_k.1.trans hu2_t0) (hts_k.2.1.trans hu2_t8) (hts_k.2.2.trans hu2_t16)
          have hregs_1_4 : RegsPreserved hbtBodyClob s1 u4 :=
            hregs_1_3.trans (hregsMC.mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmc_disj : ∀ rng ∈ ([(0x2a40, 0x2a80)] : List (Nat × Nat)), rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by
            decide
          have hnarrMC : ∀ W, NarrEqExcept W u3 u4 := fun W => NarrEqExcept.of_memEqOutside hmemMC hmc_disj
          have hhighMC : HighMemEqOutside (htBuildTreeMem sp) u3 u4 :=
            (HighMemEqOutside.of_memEqOutside hmemMC).mono (fun r hr => by
              simp at hr; rw [hr]; exact ⟨(0x2a00, 0x2a80), by simp [htBuildTreeMem], by decide, le_rfl⟩)
          have hstkMC : StackSavedPreserved sp u3 u4 :=
            StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemMC) hsp_al hsp_lo hsp_hi
              (fun r hr => by simp at hr; rw [hr]; left; omega)
          have hstk_1_4 : StackSavedPreserved sp s1 u4 := ((hstkL.trans hstkPush).trans hstkR).trans hstkMC
          -- 5. epilogue
          obtain ⟨t, hstEpi, htpc, ht_ra, ht_sp, ht_22, ht_23, ht_24, ht_25, hregsEpi, hmemEpi⟩ :=
            hbtEpilogue_spec lay sp hsp_al hsp_lo hsp_hi u4 hu4_pc (by rw [hregs_1_4 .x2 (by decide), hs1_2])
          refine (SimRun.of_steps_val (treeTopRet targetLeaf (k + 1) lRes rRes) (hstMC.trans hstEpi)).conseq
            (m₂ := 31) le_rfl ?_
          rintro t' res c ⟨ht', rfl, rfl⟩ _
          subst t'
          have hstk0 : u4.getMem (sp - 48#64) = s1.getMem (sp - 48#64) := by
            have := hstk_1_4 0#64 (by simp); simpa only [BitVec.add_zero] using this
          have hnarr_3_t : ∀ W, NarrEqExcept W u3 t := fun W => (hnarrMC W).trans (NarrEqExcept.of_eq hmemEpi)
          have hpres3 : ∀ j nd, j < N_NARR → NarrAt u3 j nd → NarrAt t j nd := fun j nd hj hn =>
            (hnarr_3_t (fun _ => False)).narrAt hj (fun h => h) hn
          have hret1 : (treeTopRet targetLeaf (k + 1) lRes rRes).1 = (merkleNodeOf lRes.1, merkleNodeOf rRes.1) := by
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only [treeTopRet]; split_ifs <;> rfl
          refine ⟨⟨by rw [htpc, hstk0, hsp_saved.1], by rw [hret1]; exact hchild.of_eq hmemEpi,
            by rw [hregsEpi .x17 (by decide), hregs_1_4 .x17 (by decide), hs1_17], ?_,
            ⟨((((hhighPro.trans hhighL).trans hhighPush).trans hhighR).trans hhighMC).trans
                (HighMemEqOutside.of_eq hmemEpi),
              ((((hnarrPro _).trans (hnarrL.mono (fun j hj => hbtSubW_written (by omega) hj))).trans
                (hnarrPush _)).trans (hnarrR.mono (fun j hj => hbtSubW_written (by omega) hj))).trans
                (hnarr_3_t _)⟩, ?_⟩, le_rfl, le_rfl⟩
          · -- registers
            intro r hr
            by_cases h1 : r = .x1; · subst h1; rw [ht_ra, hstk0, hsp_saved.1]
            by_cases h2 : r = .x2; · subst h2; exact ht_sp.trans hspdef
            by_cases h22 : r = .x22; · subst h22; rw [ht_22, hstk_1_4 8#64 (by simp), hsp_saved.2.1]
            by_cases h23 : r = .x23; · subst h23; rw [ht_23, hstk_1_4 16#64 (by simp), hsp_saved.2.2.1]
            by_cases h24 : r = .x24; · subst h24; rw [ht_24, hstk_1_4 24#64 (by simp), hsp_saved.2.2.2.1]
            by_cases h25 : r = .x25; · subst h25; rw [ht_25, hstk_1_4 32#64 (by simp), hsp_saved.2.2.2.2]
            have hnotE : r ∉ ([.x1, .x2, .x22, .x23, .x24, .x25] : List Reg) := by simp [h1, h2, h22, h23, h24, h25]
            have hnotB : r ∉ hbtBodyClob := hbtBodyClob_of_htBuildTreeClob r hr h1 h2 h22 h23 h24 h25
            have h17 : r ≠ .x17 := fun h => hr (by subst h; decide)
            have hnotP : r ∉ ([.x2, .x17, .x22, .x23] : List Reg) := by simp [h2, h17, h22, h23]
            rw [hregsEpi r hnotE, hregs_1_4 r hnotB, hregsPro r hnotP]
          · -- saved chains and auth path
            intro tl htl
            obtain ⟨hcLt, _, hcDisj, habN, _, _⟩ := hcfg tl htl
            have htlp := htl_lt tl htl
            have hsplit : tl / 2 ^ k = 0 ∨ tl / 2 ^ k = 1 := by
              have hlt2 : tl / 2 ^ k < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]; omega
              generalize tl / 2 ^ k = q at hlt2 ⊢
              omega
            rcases hsplit with hL | hR
            · -- target in the LEFT half; the RIGHT half wrote auth `k`
              have hret_eq : treeTopRet targetLeaf (k + 1) lRes rRes =
                  ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2) := by
                simp [treeTopRet, htl, hL]
              rw [hret_eq]
              obtain ⟨hlAuthLen, hlSvLen, hlCh, hlAu⟩ := hinL tl htl hL
              have hrAu := hsibR tl htl (by omega) (by simp [hL])
              have hpresL : ∀ j nd, j < N_NARR → j ≠ ab + k → NarrAt u1 j nd → NarrAt t j nd := fun j nd hj hjk hn =>
                hpres3 j nd hj (hnarrR.narrAt hj (hbtSubW_not_sib htl (by omega) hjk)
                  ((hnarrPush (fun _ => False)).narrAt hj (fun h => h) hn))
              refine ⟨by simp [hlAuthLen], hlSvLen, fun ci hci => ?_, fun h hh => ?_⟩
              · exact hpresL _ _ (hcLt ci hci) (hcDisj ci hci k (by omega)) (hlCh ci hci)
              · rw [getD_append_sing, hlAuthLen]
                by_cases hhk : h < k
                · simp only [hhk, ↓reduceIte]
                  exact ⟨hpresL _ _ (by omega) (by omega) (hlAu h hhk).1, (hlAu h hhk).2⟩
                · have heqk : h = k := by omega
                  subst heqk; simp only [lt_irrefl, ↓reduceIte]
                  exact ⟨hpres3 _ _ (by omega) hrAu, inMerkle_merkleNodeOf _⟩
            · -- target in the RIGHT half; the LEFT half wrote auth `k`
              have hneL : tl / 2 ^ k ≠ 0 := by omega
              have hret_eq : treeTopRet targetLeaf (k + 1) lRes rRes =
                  ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2) := by
                simp [treeTopRet, htl, hneL]
              rw [hret_eq]
              have hlAu := hsibL tl htl (by omega) (by simp [hR])
              obtain ⟨hrAuthLen, hrSvLen, hrCh, hrAu⟩ := hinR tl htl hR
              refine ⟨by simp [hrAuthLen], hrSvLen, fun ci hci => ?_, fun h hh => ?_⟩
              · exact hpres3 _ _ (hcLt ci hci) (hrCh ci hci)
              · rw [getD_append_sing, hrAuthLen]
                by_cases hhk : h < k
                · simp only [hhk, ↓reduceIte]
                  exact ⟨hpres3 _ _ (by omega) (hrAu h hhk).1, (hrAu h hhk).2⟩
                · have heqk : h = k := by omega
                  subst heqk; simp only [lt_irrefl, ↓reduceIte]
                  exact ⟨hpres3 _ _ (by omega)
                    (hnarrR.narrAt (by omega)
                      (hbtSubW_not_in htl hR (fun ci hci he => hcDisj ci hci h (by omega) he.symm) (fun h' hh' => by omega))
                      ((hnarrPush (fun _ => False)).narrAt (by omega) (fun h => h) hlAu)),
                    inMerkle_merkleNodeOf _⟩)).conseq
          (m₂ := 13 + subtreeMaxSteps k + 31) le_rfl ?_
      rintro t res c ⟨u3, rRes, c2, c3, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨hpost, hst3, hcy3⟩, _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩))).conseq
    (m₂ := htBuildTreeMaxSteps (k + 1)) (by simp only [htBuildTreeMaxSteps, subtreeMaxSteps]; omega) ?_
  rintro t res c ⟨c', ⟨u1, lRes, c1, c23, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
    ⟨hpost, hst23, hcy23⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨hpost, by simp only [ExecCost.add, htBuildTreeMaxSteps, subtreeMaxSteps]; omega,
    by simp only [ExecCost.add, htBuildTreeMaxCycles, subtreeMaxCycles]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
