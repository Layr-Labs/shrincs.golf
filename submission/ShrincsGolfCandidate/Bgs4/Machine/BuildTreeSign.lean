import ShrincsGolfCandidate.Bgs4.Machine.BuildTree

/-!
# `S = 2,889 B` `ht_build_tree` on the merged layers `0..2` with precomputed sibling (`BuildTreeSign`)

Sign-side companion of `BuildTree.lean` (not needed by `Certificate` through `keygen`; consumed by `SignHt`).
- `hbtPrologue_spec` / `hbtEpilogue_spec`: the `entryBase` prologue (`10` insns) and the `hbt_tree_done`
  epilogue (`rel 233..239`).
- `hbtMergeChild_spec`: the merged-root store (`rel 159..161`, `170..190`): the two root children go to
  `CHILD[0]`, `CHILD[1]` (`ChildAt`) and no `wireH` is queried.
- `hbtSubtreePre_spec`: post-order subtree induction with the 7-insn pre-sibling check at `entryBase + 4*10`
  (`xori t0, s4, 1; bne s6, t0, hbt_leaf_compute; ld a4..a6 from 0x51000; j hbt_leaf_ready`), lockstep-simulating
  `Scheme.treehashPreM`.
- `htBuildTreePre_spec`: for `layer < 3` the whole call lockstep-simulates `Scheme.treeTopPreM`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `ht_build_tree` prologue (`entryBase .. entryBase + 40`): push `ra, s6..s9`, `a7 ← 1`, `s6 ← 0`, `s7 ← 2^height`. -/
theorem hbtPrologue_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (height : Nat) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (s : MachineState) (hpc : s.pc = lay.entryBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height) :
    ∃ s1 : MachineState,
      Steps image s 10 10 s1 ∧
      s1.pc = lay.entryBase + BitVec.ofNat 64 (4 * 10) ∧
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
  have hsubPro : CodeAt image lay.entryBase hbtBlkPrologue := lay.hPrologue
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
    Steps.of_eq (symRun_reloc hbtSymPrologue hbtIndepPrologue hsubPro s hpc hoblPro) rfl rfl
  set s1 := hbtSymPrologue.res.st.toState s (hbtSymPrologue.res.pc.eval s + (lay.entryBase - 0x1000#64))
  have hpc1 : s1.pc = lay.entryBase + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, hbtSymPrologue.res, E.eval]; bv_omega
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
theorem hbtEpilogue_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (sp : Word) (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s2 : MachineState) (hpc : s2.pc = base + BitVec.ofNat 64 (4 * 233))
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
  have hsubEpi : CodeAt image (base + BitVec.ofNat 64 (4 * 233)) hbtBlkEpilogue := by
    have := lay.seg7_sub 4 6 (by decide)
    simpa [hbtBlkEpilogue] using this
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
  set s4 := hbtSymEpilogue.res.st.toState s2 (hbtSymEpilogue.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 233) - 0x1000#64))
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 239) := by
    simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; exact bv_reloc_idx base 233 6
  have hstRet := lay.ret_epilogue s4 hpc4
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
theorem hbtMergeChild_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (layer height h : Nat) (left right : Node)
    (hl : layer < 16) (hlm : layer ≠ 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlast : h + 1 = height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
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
      t.pc = base + BitVec.ofNat 64 (4 * 233) ∧
      ChildAt t left right ∧
      RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x2a40, 0x2a80)] s t := by
  obtain ⟨t1, hst1, hpc1, h25, h28, h29, h30, hregs1, hmem1⟩ :=
    hbtMergeLoad_spec lay height h 0 left hh1 hh2 (by omega) (by omega) s hpc hs3 hs8 hs9 ht0 ht8 ht16
  rw [if_pos hlast] at hpc1
  have hsubMC := lay.seg6_sub 21 2 (by decide)
  have hstMC := symRun_reloc hbtSymMergeChk hbtIndepMergeChk hsubMC t1 hpc1 trivial
  set t2 := hbtSymMergeChk.res.st.toState t1 (hbtSymMergeChk.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * (159 + 21)) - 0x1000#64))
  have hregsMC : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved hbtPresMergeChk t1 _
  have hmemMC : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hbtMemNilMergeChk t1 _
  have hne3 := bv_layer_ne_3 hl hlm
  have hpc2 : t2.pc = base + BitVec.ofNat 64 (4 * (159 + 23)) := by
    simp only [t2, SymState.toState_pc, hbtSymMergeChk.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1,
      beq_false_of_ne hne3, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base (159 + 21) 2
  have hsubCS := lay.seg6_sub 23 9 (by decide)
  have hoblCS : hbtSymChildStore.res.obligs t2 := by
    simp [Result.obligs, hbtSymChildStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstCS := symRun_reloc hbtSymChildStore hbtIndepChildStore hsubCS t2 hpc2 hoblCS
  set t3 := hbtSymChildStore.res.st.toState t2 (hbtSymChildStore.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * (159 + 23)) - 0x1000#64))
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
  · simp only [t3, SymState.toState_pc, hbtSymChildStore.res, E.eval]; exact bv_reloc_idx base (159 + 23) 51
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx28]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx29]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx30]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx14]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx15]
  · simp [t3, SymState.toState_getMem, hbtSymChildStore.res, memEval, Addr.eval, E.eval, ADDR_CHILD, hx16]

/-! ### Precomputed sibling leaf (`0x51000`) and 7-insn `hbt_leaf_loop` check -/

/-- Scratch address where `sign_ht_loop` caches the precomputed sibling leaf (`leaf ^^^ 1`) for layers `0..2`. -/
def ADDR_PRESIB : Word := 0x51000#64

/-- Precomputed sibling leaf `nd` stored at `0x51000..0x51018`. -/
def PreSibAt (s : MachineState) (nd : Node) : Prop :=
  s.getMem 0x51000#64 = nodeLo0 nd ∧
  s.getMem 0x51008#64 = nodeLo1 nd ∧
  s.getMem 0x51010#64 = BitVec.ofNat 64 (nodeHiBit nd)

theorem PreSibAt.of_highMem {sp : Word} {s t : MachineState} {nd : Node}
    (h : PreSibAt s nd) (hm : HighMemEqOutside (htBuildTreeMem sp) s t)
    (hsp_lo : 0x52000 ≤ sp.toNat - 48) : PreSibAt t nd := by
  have key : ∀ a : Word, 0x51000 ≤ a.toNat → a.toNat < 0x51018 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (by omega) (fun r hr => by
      simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
  exact ⟨(key _ (by decide) (by decide)).trans h.1, (key _ (by decide) (by decide)).trans h.2.1,
    (key _ (by decide) (by decide)).trans h.2.2⟩

/-- The 7-instruction pre-sibling check at `SG_PC_ht_build_tree + 4*10` (`0x2474..0x2490`). -/
def hbtPreSibCode : List (BitVec 32) :=
  [0x001a4293#32, 0x005b1c63#32, 0x000512b7#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x2340006f#32]

theorem codeAt_SG_hbtPreSib :
    CodeAt signImage (AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10)) hbtPreSibCode :=
  CodeAt.sub AutoLayout.codeAt_SG_ht_build_tree 10 7 (by decide)

def hbtPreChkBlk : List (BitVec 32) := hbtPreSibCode.take 2
def hbtPreLdBlk : List (BitVec 32) := hbtPreSibCode.drop 2
def hbtLeafReadyBlk : List (BitVec 32) := (hbtSeg5.drop 4).take 2

shrincs_block hbtSymPreChk := symRun {} hbtPreChkBlk 0x1000#64 5
shrincs_block hbtSymPreLd := symRun {} hbtPreLdBlk 0x1000#64 8
shrincs_block hbtSymLeafReady := symRun {} hbtLeafReadyBlk 0x1000#64 5

theorem hbtIndepPreChk : allPcIndep hbtPreChkBlk = true := rfl
theorem hbtIndepPreLd : allPcIndep hbtPreLdBlk = true := rfl
theorem hbtIndepLeafReady : allPcIndep hbtLeafReadyBlk = true := rfl

theorem hbtPresPreChk : regFilePreserved [.x5] hbtSymPreChk.res.st.regs = true := rfl
theorem hbtPresPreLd : regFilePreserved [.x5, .x14, .x15, .x16] hbtSymPreLd.res.st.regs = true := rfl
theorem hbtPresLeafReady : regFilePreserved [.x24, .x25] hbtSymLeafReady.res.st.regs = true := rfl

theorem hbtMemNilPreChk : hbtSymPreChk.res.st.mem = [] := rfl
theorem hbtMemNilPreLd : hbtSymPreLd.res.st.mem = [] := rfl
theorem hbtMemNilLeafReady : hbtSymLeafReady.res.st.mem = [] := rfl

/-- Pre-sibling hit (`baseIdx = tl ^^^ 1`): 9 steps (`hbtPreChkBlk` + `hbtPreLdBlk` + `hbtLeafReadyBlk`),
    loading `merkleNodeOf pnd` from `0x51000` and jumping directly to `hbt_climb` (`base + 4*152`) with 0 hashes. -/
private theorem hbtPreHit_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (hpre : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreSibCode)
    (hgap : lay.entryBase + 28#64 = base)
    (tl : Nat) (htl : tl < 4096) (nd : Node)
    (s : MachineState) (hpc : s.pc = lay.entryBase + BitVec.ofNat 64 (4 * 10))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (tl ^^^ 1))
    (hps : PreSibAt s nd) :
    ∃ s1 : MachineState,
      Steps image s 9 9 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 152) ∧
      s1.getReg .x14 = nodeLo0 nd ∧
      s1.getReg .x15 = nodeLo1 nd ∧
      s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      s1.getReg .x24 = BitVec.ofNat 64 0 ∧
      s1.getReg .x25 = BitVec.ofNat 64 (tl ^^^ 1) ∧
      RegsPreserved [.x5, .x14, .x15, .x16, .x24, .x25] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hsubChk : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreChkBlk := by
    have := CodeAt.sub hpre 0 2 (by decide)
    simpa [hbtPreChkBlk] using this
  have hsubLd : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 12)) hbtPreLdBlk := by
    have := CodeAt.sub hpre 2 5 (by decide)
    rwa [BitVec.add_assoc, bv_ofNat_add] at this
  have hsubLR : CodeAt image (base + BitVec.ofNat 64 (4 * 150)) hbtLeafReadyBlk := by
    have := lay.seg5_sub 4 2 (by decide)
    simpa [hbtLeafReadyBlk] using this
  -- 1. Check: `s6 == s4 ^^^ 1` (falls through to `entryBase + 4*12`)
  have hstChk := symRun_reloc hbtSymPreChk hbtIndepPreChk hsubChk s hpc trivial
  set s1 := hbtSymPreChk.res.st.toState s (hbtSymPreChk.res.pc.eval s + (lay.entryBase + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresPreChk s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilPreChk s _
  have hpc1 : s1.pc = lay.entryBase + BitVec.ofNat 64 (4 * 12) := by
    simp only [s1, SymState.toState_pc, hbtSymPreChk.res, E.eval, BinOp.eval, CmpOp.eval, hs4, hs6,
      bv_ofNat_xor_one tl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    bv_omega
  -- 2. Load `0x51000..0x51010` and jump to `base + 4*150`
  have hoblLd : hbtSymPreLd.res.obligs s1 := by
    simp [Result.obligs, hbtSymPreLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstLd := symRun_reloc hbtSymPreLd hbtIndepPreLd hsubLd s1 hpc1 hoblLd
  set s2 := hbtSymPreLd.res.st.toState s1 (hbtSymPreLd.res.pc.eval s1 + (lay.entryBase + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hreg2 : RegsPreserved [.x5, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved hbtPresPreLd s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hbtMemNilPreLd s1 _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 150) := by
    simp only [s2, SymState.toState_pc, hbtSymPreLd.res, E.eval]
    have hcalc : 4676#64 + (lay.entryBase + BitVec.ofNat 64 (4 * 12) - 4096#64) =
        (lay.entryBase + 28#64) + BitVec.ofNat 64 (4 * 150) := by bv_omega
    rwa [hgap] at hcalc
  have hs2_14 : s2.getReg .x14 = nodeLo0 nd := by
    simp only [s2, SymState.toState_getReg, hbtSymPreLd.res, RegFile.get, E.eval, Addr.eval, hmem1]
    exact hps.1
  have hs2_15 : s2.getReg .x15 = nodeLo1 nd := by
    simp only [s2, SymState.toState_getReg, hbtSymPreLd.res, RegFile.get, E.eval, Addr.eval, hmem1]
    exact hps.2.1
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by
    simp only [s2, SymState.toState_getReg, hbtSymPreLd.res, RegFile.get, E.eval, Addr.eval, hmem1]
    exact hps.2.2
  -- 3. `hbt_leaf_ready`: `s8 := 0; s9 := s6` → `base + 4*152`
  have hstLR := symRun_reloc hbtSymLeafReady hbtIndepLeafReady hsubLR s2 hpc2 trivial
  set s3 := hbtSymLeafReady.res.st.toState s2 (hbtSymLeafReady.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 150) - 0x1000#64))
  have hreg3 : RegsPreserved [.x24, .x25] s2 s3 := SymState.regsPreserved hbtPresLeafReady s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilLeafReady s2 _
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 152) := by
    simp only [s3, SymState.toState_pc, hbtSymLeafReady.res, E.eval]
    exact bv_reloc_idx base 150 2
  refine ⟨s3, Steps.of_eq ((hstChk.trans hstLd).trans hstLR) rfl rfl, hpc3,
    (hreg3 .x14 (by decide)).trans hs2_14,
    (hreg3 .x15 (by decide)).trans hs2_15,
    (hreg3 .x16 (by decide)).trans hs2_16,
    by simp [s3, hbtSymLeafReady.res, RegFile.get, E.eval],
    by simp [s3, hbtSymLeafReady.res, RegFile.get, E.eval, BinOp.eval,
         (hreg2 .x22 (by decide)).trans ((hreg1 .x22 (by decide)).trans hs6)],
    ((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩

/-- Pre-sibling miss (`baseIdx ≠ tl ^^^ 1`): 2 steps (`hbtPreChkBlk`) jumping to `base + 4*10` (`hbt_leaf_compute`). -/
private theorem hbtPreMiss_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (hpre : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreSibCode)
    (hgap : lay.entryBase + 28#64 = base)
    (tl baseIdx : Nat) (htl : tl < 4096) (hbi : baseIdx < 4096) (hne : baseIdx ≠ tl ^^^ 1)
    (s : MachineState) (hpc : s.pc = lay.entryBase + BitVec.ofNat 64 (4 * 10))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 baseIdx) :
    ∃ s1 : MachineState,
      Steps image s 2 2 s1 ∧
      s1.pc = base + BitVec.ofNat 64 (4 * 10) ∧
      RegsPreserved [.x5] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hsubChk : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreChkBlk := by
    have := CodeAt.sub hpre 0 2 (by decide)
    simpa [hbtPreChkBlk] using this
  have hstChk := symRun_reloc hbtSymPreChk hbtIndepPreChk hsubChk s hpc trivial
  set s1 := hbtSymPreChk.res.st.toState s (hbtSymPreChk.res.pc.eval s + (lay.entryBase + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have htlx : tl ^^^ 1 < 4096 := Nat.xor_lt_two_pow (n := 12) htl (by decide)
  have hne_bv : BitVec.ofNat 64 baseIdx ≠ BitVec.ofNat 64 (tl ^^^ 1) := by
    intro heq; apply hne
    have := congrArg BitVec.toNat heq
    rwa [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, hbtSymPreChk.res, E.eval, BinOp.eval, CmpOp.eval, hs4, hs6,
      bv_ofNat_xor_one tl, bne_iff_ne.mpr hne_bv, ↓reduceIte]
    have hcalc : 4124#64 + (lay.entryBase + BitVec.ofNat 64 (4 * 10) - 4096#64) =
        (lay.entryBase + 28#64) + BitVec.ofNat 64 (4 * 10) := by bv_omega
    rwa [hgap] at hcalc
  exact ⟨s1, Steps.of_eq hstChk rfl rfl, hpc1, SymState.regsPreserved hbtPresPreChk s _,
    SymState.memEq_of_nil hbtMemNilPreChk s _⟩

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

theorem hbtSubW_written {targetLeaf : Option Nat} {layer ob ab sI height k b j : Nat} (hk : k < height)
    (h : hbtSubW targetLeaf layer ob ab sI height k b j) :
    hbtWritten targetLeaf layer ob ab sI (htL layer) height j := by
  obtain ⟨tl, htl, ⟨_, hc | ⟨h', hh', hj⟩⟩ | ⟨_, _, hj⟩⟩ := h
  · exact ⟨by rw [htl]; simp, Or.inl hc⟩
  · exact ⟨by rw [htl]; simp, Or.inr ⟨h', by omega, hj⟩⟩
  · exact ⟨by rw [htl]; simp, Or.inr ⟨k, hk, hj⟩⟩

/-- Post-order subtree induction with precomputed sibling leaf (`entryBase + 4*10` → `base + 4*159`):
    lockstep-simulates `Scheme.treehashPreM` on merged layers (`layer < 3`). -/
theorem hbtSubtreePre_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (hpre : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreSibCode)
    (hgap : lay.entryBase + 28#64 = base)
    (skSeed : BitVec 128) (layer tree height ob ab s1 tl : Nat)
    (vf : Nat → Nat) (pnd : BitVec 256) (sp : Word)
    (hl3 : layer < 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : tl < 2 ^ height) (htl_pres : tl < htN layer)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x52000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hcfg :
      (∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
      (∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob s1 ci ≠ ab + h) ∧
      ab + height ≤ N_NARR ∧ ob < 2 ^ 32 ∧ s1 < 2 ^ 32) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k < height → (baseIdx + 1) * 2 ^ k ≤ 2 ^ height →
      s.pc = lay.entryBase + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x20 = BitVec.ofNat 64 tl →
      s.getReg .x21 = BitVec.ofNat 64 ob →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) →
      s.getReg .x26 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer) →
      PreSibAt s (merkleNodeOf pnd) →
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 →
      (∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SimRun image s (treehashPreM skSeed layer tree (some tl) (some vf) (tl ^^^ 1) pnd k baseIdx) (subtreeMaxSteps k)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (k ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height k baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          (tl / 2 ^ k = baseIdx →
            res.2.1.length = k ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
          (tl / 2 ^ k = baseIdx ^^^ 1 →
            NarrAt t (ab + k) (merkleNodeOf res.1)) ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) := by
  have hl : layer < 16 := by omega
  have hl4 : layer < 4 := by omega
  have hsp_lo6 : 0x6000 ≤ sp.toNat - 48 := by omega
  have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  have htl4096 : tl < 4096 := by omega
  have htl_opt : ∀ x, some tl = some x → x < 2 ^ height := fun x hx => by injection hx with h; subst h; exact htl_lt
  have hmem_sub : ∀ rng₁ ∈ ([(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
      (sp.toNat - 8, sp.toNat)] : List (Nat × Nat)),
      ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2800, 0x2980), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2a00, 0x2a80), by simp [htBuildTreeMem], le_rfl, by decide⟩
    · exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], by dsimp only; omega, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro baseIdx s hk hbound hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hs17 hsk0 hsk1 hN hps hct hdigs
    have hbi_lt : baseIdx < 4096 := by simp at hbound; omega
    unfold treehashPreM
    by_cases hpb : baseIdx = tl ^^^ 1
    · -- Precomputed sibling leaf: 0 hash queries!
      rw [if_pos hpb]
      obtain ⟨s1', hstPre, hs1_pc, hs1_14, hs1_15, hs1_16, hs1_24, hs1_25, hregsPre, hmemPre⟩ :=
        hbtPreHit_spec lay hpre hgap tl htl4096 (merkleNodeOf pnd) s hpc hs4
          (by simpa [hpb] using hs6) hps
      obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
        hbtAuthCheck_spec lay height 0 baseIdx ab (some tl) (merkleNodeOf pnd) hh1 hh2 (Nat.zero_le _) hbi_lt htl_opt
          s1' hs1_pc (by rw [hregsPre .x8 (by decide), hs0]) (by rw [hregsPre .x19 (by decide), hs3])
          (by rw [hregsPre .x20 (by decide), hs4]; rfl) hs1_24 (by rw [← hpb] at hs1_25; exact hs1_25)
          hs1_14 hs1_15 hs1_16 (fun tl' htl' _ _ => by have := hcfg.2.2.2.1; omega)
      refine (SimRun.of_steps_val (pnd, ([] : List Node), ([] : List Node)) (hstPre.trans hstA)).conseq
        (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
      rintro t' res c ⟨ht', rfl, rfl⟩ _
      subst t'
      have hhigh_all : HighMemEqOutside (htBuildTreeMem sp) s t :=
        (HighMemEqOutside.of_eq hmemPre).trans (hhighA.mono (by simp))
      have hstk : StackSavedPreserved sp s t :=
        StackSavedPreserved.of_highMem ((HighMemEqOutside.of_eq hmemPre).trans hhighA) hsp_al hsp_lo6 hsp_hi (by simp)
      have hts_all : TStackPreservedFrom 0 s t :=
        (TStackPreservedFrom.of_eq hmemPre).trans htsA
      refine ⟨htpc, by rw [hregsA .x22 (by decide), hregsPre .x22 (by decide), hs6]; simp,
        by rw [hregsA .x24 (by decide), hs1_24],
        by rw [hregsA .x25 (by decide), hs1_25, hpb],
        by rw [hregsA .x14 (by decide), hs1_14],
        by rw [hregsA .x15 (by decide), hs1_15],
        by rw [hregsA .x16 (by decide), hs1_16],
        fun h0 => absurd rfl h0,
        hregsPre.trans hregsA (by decide) (by decide),
        hhigh_all,
        (NarrEqExcept.of_eq hmemPre).trans
          (hnarrA.mono (fun j ⟨tl', htl', hlt, hm, hj⟩ => ⟨tl', htl', Or.inr ⟨hlt, nat_xor_one_symm hm, hj⟩⟩)),
        hstk, hts_all, ?_, ?_, by simp only [subtreeMaxSteps]; omega, by simp only [subtreeMaxCycles]; omega⟩
      · intro heq; simp only [pow_zero, Nat.div_one] at heq
        exact absurd (heq.trans hpb).symm (nat_xor_one_ne tl)
      · intro hsib; exact hauthA tl rfl hk (nat_xor_one_symm hsib)
    · -- Non-sibling leaf: 2-step miss branch to `base + 4*10`, then normal leaf / pad leaf
      rw [if_neg hpb]
      obtain ⟨s0', hstMiss, hs0_pc, hregsMiss, hmemMiss⟩ :=
        hbtPreMiss_spec lay hpre hgap tl baseIdx htl4096 hbi_lt hpb s hpc hs4 (by simpa using hs6)
      have hs0_2 : s0'.getReg .x2 = sp - 48#64 := (hregsMiss .x2 (by decide)).trans hsp
      have hs0_8 : s0'.getReg .x8 = BitVec.ofNat 64 ab := (hregsMiss .x8 (by decide)).trans hs0
      have hs0_9 : s0'.getReg .x9 = BitVec.ofNat 64 layer := (hregsMiss .x9 (by decide)).trans hs1
      have hs0_18 : s0'.getReg .x18 = BitVec.ofNat 64 tree := (hregsMiss .x18 (by decide)).trans hs2
      have hs0_19 : s0'.getReg .x19 = BitVec.ofNat 64 height := (hregsMiss .x19 (by decide)).trans hs3
      have hs0_20 : s0'.getReg .x20 = targetLeafWord (some tl) := (hregsMiss .x20 (by decide)).trans hs4
      have hs0_21 : s0'.getReg .x21 = BitVec.ofNat 64 ob := (hregsMiss .x21 (by decide)).trans hs5
      have hs0_22 : s0'.getReg .x22 = BitVec.ofNat 64 baseIdx := by rw [hregsMiss .x22 (by decide)]; simpa using hs6
      have hs0_26 : s0'.getReg .x26 = BitVec.ofNat 64 (htL layer) := (hregsMiss .x26 (by decide)).trans hs10
      have hs0_27 : s0'.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) := (hregsMiss .x27 (by decide)).trans hs11
      have hs0_17 : s0'.getReg .x17 = 1#64 := (hregsMiss .x17 (by decide)).trans hs17
      by_cases hpres : baseIdx < htN layer
      · rw [if_pos hpres]
        have hleaf := hbtLeaf_spec lay skSeed layer tree baseIdx ob s1 (some tl) (some vf) sp
          hl hbi_lt (fun x hx => by injection hx with h; subst h; omega)
          (fun _ hl3eq => by omega) hpres hsp_al hsp_lo6 hsp_hi
          s0' hs0_pc hs0_2 hs0_9 hs0_18 hs0_20 hs0_21 hs0_22 hs0_26 hs0_27 hs0_17
          (by rw [hmemMiss, hsk0]) (by rw [hmemMiss, hsk1]) (by rw [hmemMiss, hN])
          (fun h => by
            obtain ⟨hlt, hinj, _, _, hob, hs1b⟩ := hcfg
            exact ⟨hlt, hinj, hob, hs1b, by rw [hmemMiss, hct], vf, rfl, fun ci hci =>
              ⟨(hdigs ci hci).1, by unfold MachineState.getByte; rw [hmemMiss]; exact (hdigs ci hci).2⟩⟩)
        refine (SimRun.steps_then hstMiss (SimRun.bind (ideal₂ := fun r => pure (r.1, [], r.2)) (m₂ := 16)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
            t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
            t.getReg .x24 = BitVec.ofNat 64 0 ∧
            t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
            t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            (0 ≠ 0 → HoutAt t res.1) ∧
            RegsPreserved hbtBodyClob s t ∧
            HighMemEqOutside (htBuildTreeMem sp) s t ∧
            NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height 0 baseIdx) s t ∧
            StackSavedPreserved sp s t ∧
            TStackPreservedFrom 0 s t ∧
            (tl / 2 ^ 0 = baseIdx →
              res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
              (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
              (∀ h < 0, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
            (tl / 2 ^ 0 = baseIdx ^^^ 1 →
              NarrAt t (ab + 0) (merkleNodeOf res.1)) ∧
            ∃ kA, kA ≤ 16 ∧ c2 = ⟨kA, kA, 0, 0⟩)
          hleaf (fun s1' lRes c1 ⟨hs1_pc, hlen2, hs1_14, hs1_15, hs1_16, hs1_hout, hs1_22, hs1_24, hs1_25,
              hregsL, hhighL, hnarrL, hsvL, hstL, hcyL⟩ _ => by
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheck_spec lay height 0 baseIdx ab (some tl) (merkleNodeOf lRes.1) hh1 hh2 (Nat.zero_le _) hbi_lt htl_opt
                s1' hs1_pc (by rw [hregsL .x8 (by decide), hs0_8]) (by rw [hregsL .x19 (by decide), hs0_19])
                (by rw [hregsL .x20 (by decide), hs0_20]) hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
                (fun _ _ _ _ => by have := hcfg.2.2.2.1; omega)
            refine (SimRun.of_steps_val (lRes.1, [], lRes.2) hstA).conseq (m₂ := 16) hkA ?_
            rintro t' res c2 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hhigh_all : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
                (sp.toNat - 8, sp.toNat)] s t :=
              (HighMemEqOutside.of_eq hmemMiss).trans (hhighL.trans (hhighA.mono (by simp)))
            have hts_all : TStackPreservedFrom 0 s t := by
              have htsL : TStackPreservedFrom 0 s s1' := fun j _ hj =>
                have hgo : ∀ off : Nat, off < 24 →
                    s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
                  have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  rw [← hmemMiss]
                  exact hhighL _ (by omega) (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
                ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
              exact htsL.trans htsA
            have hstk : StackSavedPreserved sp s t :=
              StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo6 hsp_hi (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
              by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
              by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
              by rw [hregsA .x16 (by decide), hs1_16],
              fun h0 => absurd rfl h0,
              (hregsMiss.trans hregsL (by decide) (by decide)).trans hregsA (fun _ h => h) (by decide),
              hhigh_all.mono hmem_sub,
              (NarrEqExcept.of_eq hmemMiss).trans
                ((hnarrL.mono (fun j ⟨h1, ci, hci, hj⟩ => ⟨baseIdx, h1, Or.inl ⟨by simp, Or.inl ⟨ci, hci, hj⟩⟩⟩)).trans
                  (hnarrA.mono (fun j ⟨tl', htl', hlt, hm, hj⟩ => ⟨tl', htl', Or.inr ⟨hlt, nat_xor_one_symm hm, hj⟩⟩))),
              hstk, hts_all, ?_, ?_, kA, hkA, rfl⟩
            · intro heq; simp only [pow_zero, Nat.div_one] at heq; subst heq
              refine ⟨rfl, by rw [hlen2, if_pos rfl], fun ci hci => ?_, fun _ h0 => by omega⟩
              exact hnarrA.narrAt (hcfg.1 ci hci)
                (fun ⟨tl', htl', _, hm, _⟩ => by
                  injection htl' with h'; subst h'
                  simp only [pow_zero, Nat.div_one] at hm; exact nat_xor_one_ne tl hm.symm)
                (hsvL rfl ci hci)
            · intro hsib; exact hauthA tl rfl hk (nat_xor_one_symm hsib)))).conseq
            (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
        rintro t res c ⟨c0, ⟨s1', lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
          ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩, _, rfl⟩ _
        exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
          by simp only [ExecCost.add, subtreeMaxSteps]; omega,
          by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
      · -- Pad leaf (`htN layer ≤ baseIdx`)
        rw [if_neg hpres]
        have hpadL := hbtPadLeaf_spec lay skSeed layer tree baseIdx hl hbi_lt hpres s0' hs0_pc hs0_9 hs0_18
          hs0_22 hs0_26 (by rw [hmemMiss, hsk0]) (by rw [hmemMiss, hsk1]) (by rw [hmemMiss, hN])
        refine (SimRun.steps_then hstMiss (SimRun.bind (ideal₂ := fun nd => pure (nd, ([] : List Node), ([] : List Node))) (m₂ := 16)
          (P₂ := fun _ _ _ t res c2 =>
            t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
            t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
            t.getReg .x24 = BitVec.ofNat 64 0 ∧
            t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
            t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            (0 ≠ 0 → HoutAt t res.1) ∧
            RegsPreserved hbtBodyClob s t ∧
            HighMemEqOutside (htBuildTreeMem sp) s t ∧
            NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height 0 baseIdx) s t ∧
            StackSavedPreserved sp s t ∧
            TStackPreservedFrom 0 s t ∧
            (tl / 2 ^ 0 = baseIdx →
              res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
              (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
              (∀ h < 0, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
            (tl / 2 ^ 0 = baseIdx ^^^ 1 →
              NarrAt t (ab + 0) (merkleNodeOf res.1)) ∧
            ∃ kA, kA ≤ 16 ∧ c2 = ⟨kA, kA, 0, 0⟩)
          hpadL (fun s1' nd c1 ⟨hs1_pc, hs1_14, hs1_15, hs1_16, hs1_hout, hs1_22, hs1_24, hs1_25,
              hregsL, hmemL, hstL, hcyL⟩ _ => by
            have hL_disj : ∀ rng ∈ ([(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980)] : List (Nat × Nat)),
                rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by decide
            have hhighL : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
                (sp.toNat - 8, sp.toNat)] s s1' := fun a _ h2 =>
              (hmemL a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> exact h2 _ (by simp))).trans (hmemMiss a)
            have hnarrL : NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height 0 baseIdx) s s1' :=
              (NarrEqExcept.of_eq hmemMiss).trans (NarrEqExcept.of_memEqOutside hmemL hL_disj)
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheck_spec lay height 0 baseIdx ab (some tl) (merkleNodeOf nd) hh1 hh2 (Nat.zero_le _) hbi_lt htl_opt
                s1' hs1_pc (by rw [hregsL .x8 (by decide), hs0_8]) (by rw [hregsL .x19 (by decide), hs0_19])
                (by rw [hregsL .x20 (by decide), hs0_20]) hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
                (fun _ _ _ _ => by have := hcfg.2.2.2.1; omega)
            refine (SimRun.of_steps_val (nd, ([] : List Node), ([] : List Node)) hstA).conseq (m₂ := 16) hkA ?_
            rintro t' res c2 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hhigh_all : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
                (sp.toNat - 8, sp.toNat)] s t := hhighL.trans (hhighA.mono (by simp))
            have hts_all : TStackPreservedFrom 0 s t := by
              have htsL : TStackPreservedFrom 0 s s1' := fun j _ hj =>
                have hgo : ∀ off : Nat, off < 24 →
                    s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
                  have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  exact hhighL _ (by omega) (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
                ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
              exact htsL.trans htsA
            have hstk : StackSavedPreserved sp s t :=
              StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo6 hsp_hi (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
              by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
              by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
              by rw [hregsA .x16 (by decide), hs1_16],
              fun h0 => absurd rfl h0,
              (hregsMiss.trans hregsL (by decide) (by decide)).trans hregsA (fun _ h => h) (by decide),
              hhigh_all.mono hmem_sub,
              hnarrL.trans
                (hnarrA.mono (fun j ⟨tl', htl', hlt, hm, hj⟩ => ⟨tl', htl', Or.inr ⟨hlt, nat_xor_one_symm hm, hj⟩⟩)),
              hstk, hts_all, ?_, ?_, kA, hkA, rfl⟩
            · intro heq; simp only [pow_zero, Nat.div_one] at heq; subst heq; exact absurd htl_pres hpres
            · intro hsib; exact hauthA tl rfl hk (nat_xor_one_symm hsib)))).conseq
            (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
        rintro t res c ⟨c0, ⟨s1', lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
          ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩, _, rfl⟩ _
        exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
          by simp only [ExecCost.add, subtreeMaxSteps]; omega,
          by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
    intro baseIdx s hk1_lt hbound hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hs17 hsk0 hsk1 hN hps hct hdigs
    have hk_lt : k < height := by omega
    have hbi_boundL : (2 * baseIdx + 1) * 2 ^ k ≤ 2 ^ height := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by rw [pow_succ']; nlinarith
      omega
    have hbi_boundR : (2 * baseIdx + 1 + 1) * 2 ^ k ≤ 2 ^ height := by
      have heq : (2 * baseIdx + 1 + 1) * 2 ^ k = (baseIdx + 1) * 2 ^ (k + 1) := by rw [pow_succ']; ring
      rw [heq]; exact hbound
    have hbi2_lt : 2 * baseIdx + 1 < 4096 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : (2 * baseIdx + 1) * 1 ≤ (2 * baseIdx + 1) * 2 ^ k := Nat.mul_le_mul_left _ h1
      omega
    -- 1. Left subtree `(k, 2 * baseIdx)`
    have hleft := ih (2 * baseIdx) s hk_lt hbi_boundL hpc hsp hs0 hs1 hs2 hs3 hs4 hs5
      (by rw [hs6, show 2 * baseIdx * 2 ^ k = baseIdx * 2 ^ (k + 1) by rw [pow_succ']; ring])
      hs7 hs10 hs11 hs17 hsk0 hsk1 hN hps hct hdigs
    unfold treehashPreM
    refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + (65 + 16))
      (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c234 =>
        t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        (k + 1 ≠ 0 → HoutAt t res.1) ∧
        RegsPreserved hbtBodyClob s t ∧
        HighMemEqOutside (htBuildTreeMem sp) s t ∧
        NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height (k + 1) baseIdx) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom (k + 1) s t ∧
        (tl / 2 ^ (k + 1) = baseIdx →
          res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
          (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
        (tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
          NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
        c234.steps ≤ 13 + subtreeMaxSteps k + 65 + 16 ∧
        c234.cycles ≤ 13 + subtreeMaxCycles k + 197 + 16)
      hleft (fun s1' lRes c1
      ⟨hs1_pc, hs1_22, hs1_24, hs1_25, hs1_14, hs1_15, hs1_16, hs1_hout, hregsL, hhighL, hnarrL, hstkL, htsL,
        hinL, hsibL, hstL, hcyL⟩ _ => by
      -- 2. Push left root onto `TSTACK[k]` and advance `s6` to `(2*baseIdx + 1) * 2^k`
      have hleafL_next : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 = (2 * baseIdx + 1) * 2 ^ k := by
        have h2 : 0 < (2 * baseIdx + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
        omega
      have hleafL_lt : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 < 2 ^ height := by
        rw [hleafL_next]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by rw [pow_succ']; nlinarith
        omega
      obtain ⟨s2, hstPush, hs2_pc, hs2_22, hs2_t0, hs2_t8, hs2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) (merkleNodeOf lRes.1)
          hh1 hh2 hk_lt (by omega) hleafL_lt s1' hs1_pc
          (by rw [hregsL .x19 (by decide), hs3]) hs1_22 (by rw [hregsL .x23 (by decide), hs7])
          hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
      have hpush_disj : ∀ rng ∈ ([(0x1600 + 32 * k, 0x1600 + 32 * k + 24)] : List (Nat × Nat)),
          rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
      have hnarrPush : ∀ W, NarrEqExcept W s1' s2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
      have hhighPush : HighMemEqOutside (htBuildTreeMem sp) s1' s2 :=
        (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
          simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
      have hhigh_0_2 : HighMemEqOutside (htBuildTreeMem sp) s s2 := hhighL.trans hhighPush
      have hstk_0_2 : StackSavedPreserved sp s s2 :=
        hstkL.trans (StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo6 hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega))
      have hts_1_2 : TStackPreservedFrom (k + 1) s1' s2 := fun j hkj hj => by
        have hgo : ∀ off : Nat, off < 24 →
            s2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
          hmemPush _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
      have hregs_0_2 : RegsPreserved hbtBodyClob s s2 := hregsL.trans hregsPush (by decide) (by decide)
      -- 3. Right subtree `(k, 2 * baseIdx + 1)`
      have hright := ih (2 * baseIdx + 1) s2 hk_lt hbi_boundR hs2_pc
        (by rw [hregs_0_2 .x2 (by decide), hsp]) (by rw [hregs_0_2 .x8 (by decide), hs0])
        (by rw [hregs_0_2 .x9 (by decide), hs1])
        (by rw [hregs_0_2 .x18 (by decide), hs2]) (by rw [hregs_0_2 .x19 (by decide), hs3])
        (by rw [hregs_0_2 .x20 (by decide), hs4]) (by rw [hregs_0_2 .x21 (by decide), hs5])
        (by rw [hs2_22, hleafL_next]) (by rw [hregs_0_2 .x23 (by decide), hs7])
        (by rw [hregs_0_2 .x26 (by decide), hs10]) (by rw [hregs_0_2 .x27 (by decide), hs11])
        (by rw [hregs_0_2 .x17 (by decide), hs17])
        (by rw [hhigh_0_2.getMem_low hsp_lo6 16#64 (by decide), hsk0])
        (by rw [hhigh_0_2.getMem_low hsp_lo6 24#64 (by decide), hsk1])
        (by rw [hhigh_0_2.getMem_htN hsp_lo6 layer hl4, hN])
        (hps.of_highMem hhigh_0_2 hsp_lo)
        (by rw [hhigh_0_2.getMem_ctrs6 hsp_lo6, hct])
        (fun ci hci => ⟨(hdigs ci hci).1,
          by rw [hhigh_0_2.getByte_digits hsp_lo6 (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hdigs ci hci).2⟩)
      have hstepR := SimRun.steps_then hstPush hright
      refine (SimRun.bind (m₂ := 65 + 16)
        (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c34 =>
          t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (k + 1 ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height (k + 1) baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom (k + 1) s t ∧
          (tl / 2 ^ (k + 1) = baseIdx →
            res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
          (tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
            NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
          c34.steps ≤ 65 + 16 ∧ c34.cycles ≤ 197 + 16)
        hstepR
        (fun s3 rRes c2 ⟨c2', ⟨hs3_pc, hs3_22, hs3_24, hs3_25, hs3_14, hs3_15, hs3_16, hs3_hout, hregsR, hhighR,
            hnarrR, hstkR, htsR, hinR, hsibR, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          -- 4. Merge `merkleNodeOf lRes.1` (from `TSTACK[k]`) and `merkleNodeOf rRes.1` via `wireH`
          have hts_k := htsR k le_rfl (by omega)
          have hregs_0_3 : RegsPreserved hbtBodyClob s s3 := hregs_0_2.trans hregsR (by decide) (by decide)
          have hmerge := hbtMerge_spec lay layer tree height k baseIdx (merkleNodeOf lRes.1) (merkleNodeOf rRes.1)
            (some tl) hl hh1 hh2 hk_lt hbi2_lt (fun _ => hk1_lt) (fun h3 => by omega) htl_opt
            s3 hs3_pc (by rw [hregs_0_3 .x9 (by decide), hs1]) (by rw [hregs_0_3 .x18 (by decide), hs2])
            (by rw [hregs_0_3 .x19 (by decide), hs3]) (by rw [hregs_0_3 .x20 (by decide), hs4]; rfl)
            hs3_24 hs3_25 hs3_14 hs3_15 hs3_16
            (hts_k.1.trans hs2_t0) (hts_k.2.1.trans hs2_t8) (hts_k.2.2.trans hs2_t16)
          refine (SimRun.bind (m₂ := 16)
            (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c4 =>
              t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
              t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
              t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
              t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
              t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
              t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
              (k + 1 ≠ 0 → HoutAt t res.1) ∧
              RegsPreserved hbtBodyClob s t ∧
              HighMemEqOutside (htBuildTreeMem sp) s t ∧
              NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height (k + 1) baseIdx) s t ∧
              StackSavedPreserved sp s t ∧
              TStackPreservedFrom (k + 1) s t ∧
              (tl / 2 ^ (k + 1) = baseIdx →
                res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
                (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
                (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
              (tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
                NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
              ∃ kA, kA ≤ 16 ∧ c4 = ⟨kA, kA, 0, 0⟩)
            hmerge (fun s4 mAns c3 ⟨hs4_pc, hs4_14, hs4_15, hs4_16, hs4_hout, hs4_24, hs4_25, hregsM, hmemM, hc3s, hc3c⟩ _ => by
            have hregs_0_4 : RegsPreserved hbtBodyClob s s4 := hregs_0_3.trans hregsM (by decide) (by decide)
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheck_spec lay height (k + 1) baseIdx ab (some tl) (merkleNodeOf mAns)
                hh1 hh2 (by omega) (by omega) htl_opt s4 hs4_pc
                (by rw [hregs_0_4 .x8 (by decide), hs0])
                (by rw [hregs_0_4 .x19 (by decide), hs3]) (by rw [hregs_0_4 .x20 (by decide), hs4]; rfl)
                hs4_24 hs4_25 hs4_14 hs4_15 hs4_16
                (fun _ _ _ _ => by have := hcfg.2.2.2.1; omega)
            set root := mAns
            set retVal := treehashMRet (some tl) k baseIdx root lRes rRes
            have hret_pure :
                (if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
                 else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2)
                 else pure (root, [], []) : OracleComp HashSpec (BitVec 256 × List Node × List Node)) = pure retVal := by
              dsimp only [retVal, treehashMRet]; split_ifs <;> rfl
            dsimp only
            rw [hret_pure]
            refine (SimRun.of_steps_val retVal hstA).conseq (m₂ := 16) hkA ?_
            rintro t' res c4 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hmerge_disj : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
                rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by decide
            have hnarrM : ∀ W, NarrEqExcept W s3 s4 := fun W => NarrEqExcept.of_memEqOutside hmemM hmerge_disj
            have hhighM : HighMemEqOutside (htBuildTreeMem sp) s3 s4 :=
              (HighMemEqOutside.of_memEqOutside hmemM).mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, by omega⟩
                · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
            have hstkM : StackSavedPreserved sp s3 s4 :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemM) hsp_al hsp_lo6 hsp_hi
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; omega))
            have hstkA : StackSavedPreserved sp s4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo6 hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) s3 s4 :=
              TStackPreservedFrom.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hts_all : TStackPreservedFrom (k + 1) s t :=
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans (htsM.trans (htsA.mono (Nat.zero_le _)))
            have hret1 : retVal.1 = root := by dsimp only [retVal, treehashMRet]; split_ifs <;> rfl
            have hpres3 : ∀ j nd, j < N_NARR →
                (¬ ∃ tl', some tl = some tl' ∧ k + 1 < height ∧ baseIdx = (tl' / 2 ^ (k + 1)) ^^^ 1 ∧ j = ab + (k + 1)) →
                NarrAt s3 j nd → NarrAt t j nd := fun j nd hj hW hn =>
              hnarrA.narrAt hj hW ((hnarrM (fun _ => False)).narrAt hj (fun h => h) hn)
            refine ⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hs3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hs4_24], by rw [hregsA .x25 (by decide), hs4_25],
              by rw [hregsA .x14 (by decide), hs4_14, hret1],
              by rw [hregsA .x15 (by decide), hs4_15, hret1],
              by rw [hregsA .x16 (by decide), hs4_16, hret1],
              fun _ => by rw [hret1]; exact hs4_hout.of_highMem hhighA (by simp),
              hregs_0_4.trans hregsA (by decide) (by decide),
              ((hhigh_0_2.trans hhighR).trans hhighM).trans (hhighA.mono (by simp)),
              ((hnarrL.mono (fun j hj => hbtSubW_left hj)).trans (hnarrPush _)).trans
                (((hnarrR.mono (fun j hj => hbtSubW_right hj)).trans (hnarrM _)).trans
                  (hnarrA.mono (fun j hj => hbtSubW_auth hj))),
              ((hstk_0_2.trans hstkR).trans hstkM).trans hstkA,
              hts_all, ?_, ?_, kA, hkA, rfl⟩
            · intro hP
              obtain ⟨hcLt, _, hcDisj, habN, _, _⟩ := hcfg
              have hnoAuth : ∀ j, ¬ ∃ tl', some tl = some tl' ∧ k + 1 < height ∧
                  baseIdx = (tl' / 2 ^ (k + 1)) ^^^ 1 ∧ j = ab + (k + 1) := fun j ⟨tl', htl', _, hm, _⟩ => by
                injection htl' with h'; subst h'
                rw [hP] at hm; exact nat_xor_one_ne baseIdx hm.symm
              have hsplit : tl / 2 ^ k = 2 * baseIdx ∨ tl / 2 ^ k = 2 * baseIdx + 1 := by
                rw [div_pow_succ] at hP; omega
              rcases hsplit with hL | hR
              · have hret_eq : retVal = (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2) := by
                  simp [retVal, treehashMRet, hL]
                rw [hret_eq]
                obtain ⟨hlAuthLen, hlSvLen, hlCh, hlAu⟩ := hinL hL
                have hrAu := hsibR (by rw [two_mul_add_one_xor_one]; exact hL)
                have hpresL : ∀ j nd, j < N_NARR → j ≠ ab + k → NarrAt s1' j nd → NarrAt t j nd := fun j nd hj hjk hn =>
                  hpres3 j nd hj (hnoAuth j) (hnarrR.narrAt hj (hbtSubW_not_sib rfl (by omega) hjk)
                    ((hnarrPush (fun _ => False)).narrAt hj (fun h => h) hn))
                refine ⟨by simp [hlAuthLen], hlSvLen, fun ci hci => ?_, fun h hh => ?_⟩
                · exact hpresL _ _ (hcLt ci hci) (hcDisj ci hci k hk_lt) (hlCh ci hci)
                · rw [getD_append_sing, hlAuthLen]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact hpresL _ _ (by omega) (by omega) (hlAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact hpres3 _ _ (by omega) (hnoAuth _) hrAu
              · have hneLR : tl / 2 ^ k ≠ 2 * baseIdx := by omega
                have hret_eq : retVal = (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2) := by
                  simp [retVal, treehashMRet, hneLR, hR]
                rw [hret_eq]
                have hlAu := hsibL (by rw [two_mul_xor_one]; exact hR)
                obtain ⟨hrAuthLen, hrSvLen, hrCh, hrAu⟩ := hinR hR
                refine ⟨by simp [hrAuthLen], hrSvLen, fun ci hci => ?_, fun h hh => ?_⟩
                · exact hpres3 _ _ (hcLt ci hci) (hnoAuth _) (hrCh ci hci)
                · rw [getD_append_sing, hrAuthLen]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact hpres3 _ _ (by omega) (hnoAuth _) (hrAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact hpres3 _ _ (by omega) (hnoAuth _)
                      (hnarrR.narrAt (by omega)
                        (hbtSubW_not_in rfl hR (fun ci hci he => hcDisj ci hci h hk_lt he.symm) (fun h' hh' => by omega))
                        ((hnarrPush (fun _ => False)).narrAt (by omega) (fun h => h) hlAu))
            · intro hSib
              rw [hret1]; exact hauthA tl rfl hk1_lt (nat_xor_one_symm hSib))).conseq (m₂ := 65 + 16) le_rfl ?_
          rintro t res c34 ⟨s4, mAns, c3, c4, ⟨_, _, _, _, _, _, _, _, _, hc3s, hc3c⟩, _,
            ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩ _
          exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 13 + subtreeMaxSteps k + (65 + 16)) le_rfl ?_
      rintro t res c234 ⟨s3, rRes, c2, c34, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, hst34, hcy34⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega⟩)).conseq
      (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
    rintro t res c ⟨s1', lRes, c1, c234, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, hst234, hcy234⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

/-- Postcondition of a merged-layer `ht_build_tree` call with precomputed sibling. -/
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
    (∀ h < height, NarrAt t (ab + h) (res.2.1.getD h 0)))

/-- Merged layers (`layer < 3`): a whole `ht_build_tree` call in `signImage` lockstep-simulates
    `Scheme.treeTopPreM`, reusing the precomputed sibling leaf in `0x51000` and leaving the root's two
    children in `CHILD`. -/
theorem htBuildTreePre_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (hpre : CodeAt image (lay.entryBase + BitVec.ofNat 64 (4 * 10)) hbtPreSibCode)
    (hgap : lay.entryBase + 28#64 = base)
    (skSeed : BitVec 128) (layer tree ob ab sI tl : Nat)
    (vf : Nat → Nat) (pnd : BitVec 256)
    (hl3 : layer < 3) (htl_lt : tl < 2 ^ htHeight layer) (htl_pres : tl < htN layer)
    (s : MachineState) (hpc : s.pc = lay.entryBase)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x52000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (htHeight layer))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer))
    (hps : PreSibAt s (merkleNodeOf pnd))
    (hsave : sI < htL layer ∧ 8 + layer < ob ∧ ob + htL layer - 1 ≤ ab ∧ ab + htHeight layer ≤ N_NARR ∧
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (treeTopPreM skSeed layer tree tl vf (tl ^^^ 1) pnd)
      (htBuildTreeMaxSteps (htHeight layer))
      (fun t res cost =>
        HbtMergedPost s (some tl) layer ob ab sI (htHeight layer) t res ∧
        cost.steps ≤ htBuildTreeMaxSteps (htHeight layer) ∧
        cost.cycles ≤ htBuildTreeMaxCycles (htHeight layer)) := by
  have hh1 : 1 ≤ htHeight layer := by
    rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hh2 : htHeight layer ≤ 10 := by
    rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 by omega) with rfl | rfl | rfl <;> decide
  have hsp_lo6 : 0x6000 ≤ (s.getReg .x2).toNat - 48 := by omega
  have hl : layer < 16 := by omega
  have hl4 : layer < 4 := by omega
  have hlm : layer ≠ 3 := by omega
  obtain ⟨k, hk_eq⟩ : ∃ k, htHeight layer = k + 1 := ⟨htHeight layer - 1, by omega⟩
  obtain ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hsp_saved, hs1_2, hs1_22, hs1_23, hs1_17⟩ :=
    hbtPrologue_spec lay (k + 1) (by omega) (by omega) s hpc hsp_al hsp_lo6 hsp_hi (by rw [← hk_eq]; exact hs3)
  set sp := s.getReg .x2 with hspdef
  have h2pow_le : 2 ^ (k + 1) ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ 10)
  have hkpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hhighPro : HighMemEqOutside (htBuildTreeMem sp) s s1 :=
    (HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by
      simp at hr; rw [hr]; exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
  have hnarrPro : ∀ W, NarrEqExcept W s s1 := fun W =>
    NarrEqExcept.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; right; omega)
  have hcfg :
      (∀ ci < htL layer, chainIdxNat layer ob sI ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob sI a = chainIdxNat layer ob sI b → a = b) ∧
      (∀ ci < htL layer, ∀ h < k + 1, chainIdxNat layer ob sI ci ≠ ab + h) ∧
      ab + (k + 1) ≤ N_NARR ∧ ob < 2 ^ 32 ∧ sI < 2 ^ 32 := by
    obtain ⟨hs1L, hob, hab, habN, _⟩ := hsave
    rw [hk_eq] at habN
    have hL24 := htL_le_24 layer
    unfold N_NARR at habN ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_, habN, by omega, by omega⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  have hleft := hbtSubtreePre_spec lay hpre hgap skSeed layer tree (k + 1) ob ab sI tl vf pnd sp
    hl3 (by omega) (by omega) (by rw [← hk_eq]; exact htl_lt) htl_pres hsp_al hsp_lo hsp_hi hcfg k 0 s1 (by omega)
    (by have := hpow_succ; omega) hpc1 hs1_2
    (by rw [hregsPro .x8 (by decide), hs0]) (by rw [hregsPro .x9 (by decide), hs1])
    (by rw [hregsPro .x18 (by decide), hs2]) (by rw [hregsPro .x19 (by decide), ← hk_eq, hs3])
    (by rw [hregsPro .x20 (by decide), hs4]) (by rw [hregsPro .x21 (by decide), hs5])
    (by rw [hs1_22]; simp) hs1_23
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11]) hs1_17
    (by rw [hhighPro.getMem_low hsp_lo6 16#64 (by decide), hsk0])
    (by rw [hhighPro.getMem_low hsp_lo6 24#64 (by decide), hsk1])
    (by rw [hhighPro.getMem_htN hsp_lo6 layer hl4, hN])
    (hps.of_highMem hhighPro hsp_lo)
    (by rw [hhighPro.getMem_ctrs6 hsp_lo6]; exact hsave.2.2.2.2.1)
    (fun ci hci => ⟨(hsave.2.2.2.2.2 ci hci).1,
      by rw [hhighPro.getByte_digits hsp_lo6 (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hsave.2.2.2.2.2 ci hci).2⟩)
  unfold treeTopPreM
  dsimp only
  rw [hk_eq, show k + 1 - 1 = k from rfl]
  refine (SimRun.steps_then hstPro
    (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + 31)
      (P₂ := fun _ _ _ t res c =>
        HbtMergedPost s (some tl) layer ob ab sI (k + 1) t res ∧
        c.steps ≤ 13 + subtreeMaxSteps k + 31 ∧ c.cycles ≤ 13 + subtreeMaxCycles k + 31)
      hleft (fun u1 lRes c1
        ⟨hu1_pc, hu1_22, hu1_24, hu1_25, hu1_14, hu1_15, hu1_16, _, hregsL, hhighL, hnarrL, hstkL, htsL,
          hinL, hsibL, hstL, hcyL⟩ _ => by
      -- 2. push the left half's root, advance to leaf `2^k`
      obtain ⟨u2, hstPush, hu2_pc, hu2_22, hu2_t0, hu2_t8, hu2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay (k + 1) k 0 (2 ^ k - 1) (merkleNodeOf lRes.1)
          (by omega) (by omega) (by omega) (by omega) (by rw [hpow_succ]; omega) u1 hu1_pc
          (by rw [hregsL .x19 (by decide), hregsPro .x19 (by decide), ← hk_eq, hs3])
          (by rw [hu1_22]; congr 1; omega)
          (by rw [hregsL .x23 (by decide), hs1_23]) hu1_24 hu1_25 hu1_14 hu1_15 hu1_16
      have hpush_disj : ∀ rng ∈ ([(0x1600 + 32 * k, 0x1600 + 32 * k + 24)] : List (Nat × Nat)),
          rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
      have hnarrPush : ∀ W, NarrEqExcept W u1 u2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
      have hhighPush : HighMemEqOutside (htBuildTreeMem sp) u1 u2 :=
        (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
          simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
      have hstkPush : StackSavedPreserved sp u1 u2 :=
        StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo6 hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega)
      have hregs_1_2 : RegsPreserved hbtBodyClob s1 u2 := hregsL.trans hregsPush (by decide) (by decide)
      have hhigh_s_2 : HighMemEqOutside (htBuildTreeMem sp) s u2 := (hhighPro.trans hhighL).trans hhighPush
      -- 3. right half `(k, 1)`
      have hright := hbtSubtreePre_spec lay hpre hgap skSeed layer tree (k + 1) ob ab sI tl vf pnd sp
        hl3 (by omega) (by omega) (by rw [← hk_eq]; exact htl_lt) htl_pres hsp_al hsp_lo hsp_hi hcfg k 1 u2 (by omega)
        (by have := hpow_succ; omega) hu2_pc
        (by rw [hregs_1_2 .x2 (by decide), hs1_2])
        (by rw [hregs_1_2 .x8 (by decide), hregsPro .x8 (by decide), hs0])
        (by rw [hregs_1_2 .x9 (by decide), hregsPro .x9 (by decide), hs1])
        (by rw [hregs_1_2 .x18 (by decide), hregsPro .x18 (by decide), hs2])
        (by rw [hregs_1_2 .x19 (by decide), hregsPro .x19 (by decide), ← hk_eq, hs3])
        (by rw [hregs_1_2 .x20 (by decide), hregsPro .x20 (by decide), hs4])
        (by rw [hregs_1_2 .x21 (by decide), hregsPro .x21 (by decide), hs5])
        (by rw [hu2_22]; congr 1; omega)
        (by rw [hregs_1_2 .x23 (by decide), hs1_23])
        (by rw [hregs_1_2 .x26 (by decide), hregsPro .x26 (by decide), hs10])
        (by rw [hregs_1_2 .x27 (by decide), hregsPro .x27 (by decide), hs11])
        (by rw [hregs_1_2 .x17 (by decide), hs1_17])
        (by rw [hhigh_s_2.getMem_low hsp_lo6 16#64 (by decide), hsk0])
        (by rw [hhigh_s_2.getMem_low hsp_lo6 24#64 (by decide), hsk1])
        (by rw [hhigh_s_2.getMem_htN hsp_lo6 layer hl4, hN])
        (hps.of_highMem hhigh_s_2 hsp_lo)
        (by rw [hhigh_s_2.getMem_ctrs6 hsp_lo6]; exact hsave.2.2.2.2.1)
        (fun ci hci => ⟨(hsave.2.2.2.2.2 ci hci).1,
          by rw [hhigh_s_2.getByte_digits hsp_lo6 (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hsave.2.2.2.2.2 ci hci).2⟩)
      refine (SimRun.bind (m₂ := 31)
        (P₂ := fun _ _ _ t res c =>
          HbtMergedPost s (some tl) layer ob ab sI (k + 1) t res ∧ c.steps ≤ 31 ∧ c.cycles ≤ 31)
        (SimRun.steps_then hstPush hright)
        (fun u3 rRes c2 ⟨c2', ⟨hu3_pc, hu3_22, hu3_24, hu3_25, hu3_14, hu3_15, hu3_16, _, hregsR, hhighR,
            hnarrR, hstkR, htsR, hinR, hsibR, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          have hregs_1_3 : RegsPreserved hbtBodyClob s1 u3 := hregs_1_2.trans hregsR (by decide) (by decide)
          have hts_k := htsR k le_rfl (by omega)
          obtain ⟨u4, hstMC, hu4_pc, hchild, hregsMC, hmemMC⟩ :=
            hbtMergeChild_spec lay layer (k + 1) k (merkleNodeOf lRes.1) (merkleNodeOf rRes.1)
              hl hlm (by omega) (by omega) rfl u3 hu3_pc
              (by rw [hregs_1_3 .x9 (by decide), hregsPro .x9 (by decide), hs1])
              (by rw [hregs_1_3 .x19 (by decide), hregsPro .x19 (by decide), ← hk_eq, hs3])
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
            StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemMC) hsp_al hsp_lo6 hsp_hi
              (fun r hr => by simp at hr; rw [hr]; left; omega)
          have hstk_1_4 : StackSavedPreserved sp s1 u4 := ((hstkL.trans hstkPush).trans hstkR).trans hstkMC
          obtain ⟨t, hstEpi, htpc, ht_ra, ht_sp, ht_22, ht_23, ht_24, ht_25, hregsEpi, hmemEpi⟩ :=
            hbtEpilogue_spec lay sp hsp_al hsp_lo6 hsp_hi u4 hu4_pc (by rw [hregs_1_4 .x2 (by decide), hs1_2])
          have hret_pure :
              (if tl / 2 ^ k = 0 then pure ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
               else pure ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2) :
                 OracleComp HashSpec ((Node × Node) × List Node × List Node)) =
              pure (treeTopRet (some tl) (k + 1) lRes rRes) := by
            dsimp only [treeTopRet]; rw [show k + 1 - 1 = k from rfl]; split_ifs <;> rfl
          rw [hret_pure]
          refine (SimRun.of_steps_val (treeTopRet (some tl) (k + 1) lRes rRes) (hstMC.trans hstEpi)).conseq
            (m₂ := 31) le_rfl ?_
          rintro t' res c ⟨ht', rfl, rfl⟩ _
          subst t'
          have hstk0 : u4.getMem (sp - 48#64) = s1.getMem (sp - 48#64) := by
            have := hstk_1_4 0#64 (by simp); simpa only [BitVec.add_zero] using this
          have hnarr_3_t : ∀ W, NarrEqExcept W u3 t := fun W => (hnarrMC W).trans (NarrEqExcept.of_eq hmemEpi)
          have hpres3 : ∀ j nd, j < N_NARR → NarrAt u3 j nd → NarrAt t j nd := fun j nd hj hn =>
            (hnarr_3_t (fun _ => False)).narrAt hj (fun h => h) hn
          have hret1 : (treeTopRet (some tl) (k + 1) lRes rRes).1 = (merkleNodeOf lRes.1, merkleNodeOf rRes.1) := by
            dsimp only [treeTopRet]; split_ifs <;> rfl
          refine ⟨⟨by rw [htpc, hstk0, hsp_saved.1], by rw [hret1]; exact hchild.of_eq hmemEpi,
            by rw [hregsEpi .x17 (by decide), hregs_1_4 .x17 (by decide), hs1_17], ?_,
            ⟨((((hhighPro.trans hhighL).trans hhighPush).trans hhighR).trans hhighMC).trans
                (HighMemEqOutside.of_eq hmemEpi),
              ((((hnarrPro _).trans (hnarrL.mono (fun j hj => hbtSubW_written (by omega) hj))).trans
                (hnarrPush _)).trans (hnarrR.mono (fun j hj => hbtSubW_written (by omega) hj))).trans
                (hnarr_3_t _)⟩, ?_⟩, le_rfl, le_rfl⟩
          · intro r hr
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
          · intro tl' htl'
            injection htl' with heq; subst heq
            obtain ⟨hcLt, _, hcDisj, habN, _, _⟩ := hcfg
            have htlp : tl < 2 ^ (k + 1) := by rw [← hk_eq]; exact htl_lt
            have hsplit : tl / 2 ^ k = 0 ∨ tl / 2 ^ k = 1 := by
              have hlt2 : tl / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]; omega
              generalize tl / 2 ^ k = q at hlt2 ⊢; omega
            rcases hsplit with hL | hR
            · have hret_eq : treeTopRet (some tl) (k + 1) lRes rRes =
                  ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2) := by
                simp [treeTopRet, hL]
              rw [hret_eq]
              obtain ⟨hlAuthLen, hlSvLen, hlCh, hlAu⟩ := hinL hL
              have hrAu := hsibR (by simp [hL])
              have hpresL : ∀ j nd, j < N_NARR → j ≠ ab + k → NarrAt u1 j nd → NarrAt t j nd := fun j nd hj hjk hn =>
                hpres3 j nd hj (hnarrR.narrAt hj (hbtSubW_not_sib rfl (by omega) hjk)
                  ((hnarrPush (fun _ => False)).narrAt hj (fun h => h) hn))
              refine ⟨by simp [hlAuthLen], hlSvLen, fun ci hci => ?_, fun h hh => ?_⟩
              · exact hpresL _ _ (hcLt ci hci) (hcDisj ci hci k (by omega)) (hlCh ci hci)
              · rw [getD_append_sing, hlAuthLen]
                by_cases hhk : h < k
                · simp only [hhk, ↓reduceIte]
                  exact hpresL _ _ (by omega) (by omega) (hlAu h hhk)
                · have heqk : h = k := by omega
                  subst heqk; simp only [lt_irrefl, ↓reduceIte]
                  exact hpres3 _ _ (by omega) hrAu
            · have hneL : tl / 2 ^ k ≠ 0 := by omega
              have hret_eq : treeTopRet (some tl) (k + 1) lRes rRes =
                  ((merkleNodeOf lRes.1, merkleNodeOf rRes.1), rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2) := by
                simp [treeTopRet, hneL]
              rw [hret_eq]
              have hlAu := hsibL (by simp [hR])
              obtain ⟨hrAuthLen, hrSvLen, hrCh, hrAu⟩ := hinR hR
              refine ⟨by simp [hrAuthLen], hrSvLen, fun ci hci => ?_, fun h hh => ?_⟩
              · exact hpres3 _ _ (hcLt ci hci) (hrCh ci hci)
              · rw [getD_append_sing, hrAuthLen]
                by_cases hhk : h < k
                · simp only [hhk, ↓reduceIte]
                  exact hpres3 _ _ (by omega) (hrAu h hhk)
                · have heqk : h = k := by omega
                  subst heqk; simp only [lt_irrefl, ↓reduceIte]
                  exact hpres3 _ _ (by omega)
                    (hnarrR.narrAt (by omega)
                      (hbtSubW_not_in rfl hR (fun ci hci he => hcDisj ci hci h (by omega) he.symm) (fun h' hh' => by omega))
                      ((hnarrPush (fun _ => False)).narrAt (by omega) (fun h => h) hlAu)))).conseq
          (m₂ := 13 + subtreeMaxSteps k + 31) le_rfl ?_
      rintro t res c ⟨u3, rRes, c2, c3, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨hpost, hst3, hcy3⟩, _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩))).conseq
    (m₂ := htBuildTreeMaxSteps (k + 1)) (by simp only [htBuildTreeMaxSteps, subtreeMaxSteps]; omega) ?_
  rintro t res c ⟨c', ⟨u1, lRes, c1, c23, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
    ⟨hpost, hst23, hcy23⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨hpost, by simp only [ExecCost.add, htBuildTreeMaxSteps, subtreeMaxSteps]; omega,
    by simp only [ExecCost.add, htBuildTreeMaxCycles, subtreeMaxCycles]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
