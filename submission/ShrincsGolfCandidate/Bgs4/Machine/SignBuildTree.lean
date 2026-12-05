import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreeSub

/-!
# `S = 2,899 B` (`D180-2899`) shared `ht_build_tree` subroutine and complete `keygen` verification

Port of the Wave D (`2,925 B`) `Machine/SignBuildTree.lean` onto the `2,899 B` machine, split over
`BuildTreeDefs` (layout, footprints, symbolic blocks), `BuildTreeLeaf` (`leafM`, zero leaf),
`BuildTreeSub` (climb / auth / push / merge, `treehashM` subtree induction) and this file.

Proves:
1. `htBuildTree_spec`: on the non-merged top layer (`layer = 3`) with `targetLeaf = none` (the `keygen`
   call, `s4 = -1`), the shared `ht_build_tree` RV64IM subroutine (`240` instructions, identical in
   `keygenImage` at `KG_PC_ht_build_tree = 0x1148` and `signImage` at `SG_PC_ht_build_tree = 0x20d8` modulo its
   7 PC-relative `call`s) lockstep-simulates `Scheme.treehashM skSeed layer tree none none height 0`, including
   the zero-leaf padding (`HT_PARAMS[layer].N = htN layer` present leaves; leaf `≥ N` is the zero node and is
   not hashed) and `run_chain` with `thr = 1` (step 0 → `step1NodeOf`, later steps → `chainNodeOf`).
   The raw 256-bit root answer is left in `HOUT[0, 32)`.
2. The `keygen` exports used by `Certificate`: `keygen_execSim`, `keygen_output`, `keygen_compressions`,
   `keygen_calls`, `keygen_termination` (PK = `HOUT[0, 16)` = `pkRootOf root`).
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

/-! ============================================================================
    SECTION 5: Top-Level `htBuildTree_spec` (`rel 0..239` ↔ `Scheme.treehashM`, full tree)
    ============================================================================ -/

/-- Step upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxSteps (height : Nat) : Nat := subtreeMaxSteps height + 20

/-- Cycle upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxCycles (height : Nat) : Nat := subtreeMaxCycles height + 20

theorem hbtBodyClob_of_htBuildTreeClob (r : Reg)
    (hr : r ∉ htBuildTreeClob) (h1 : r ≠ .x1) (h2 : r ≠ .x2) (h22 : r ≠ .x22)
    (h23 : r ≠ .x23) (h24 : r ≠ .x24) (h25 : r ≠ .x25) : r ∉ hbtBodyClob := by
  cases r <;> simp_all [hbtBodyClob, htBuildTreeClob]

/-- Complete specification of the shared `ht_build_tree` RV64IM subroutine (valid for both
    `keygenImage` via `htBuildTreeLayout_keygen` and `signImage` via `htBuildTreeLayout_sign`,
    and for both `targetLeaf = none` and `targetLeaf = some tl`). -/
theorem htBuildTree_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree height ob ab sI : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl : layer < 16) (hskip : cs = 0 ∨ layer ≠ 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (hl3 : layer = 3) (htn : targetLeaf = none)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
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
    SimRun image s (treehashM skSeed layer tree targetLeaf saveV height 0)
      (htBuildTreeMaxSteps height)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        HoutAt t res.1 ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        t.getReg .x17 = 1#64 ∧
        RegsPreserved htBuildTreeClob s t ∧
        HbtMemFrame (s.getReg .x2) (hbtWritten targetLeaf layer ob ab sI (htL layer) height) s t ∧
        (∀ tl, targetLeaf = some tl →
          res.2.1.length = height ∧
          res.2.2.length = htL layer ∧
          (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob sI ci) (res.2.2.getD ci 0)) ∧
          (∀ h < height, NarrAt t (ab + h) (res.2.1.getD h 0))) ∧
        cost.steps ≤ htBuildTreeMaxSteps height ∧
        cost.cycles ≤ htBuildTreeMaxCycles height) := by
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
  have hsubNA0 := lay.seg6a_sub 0 1 (by decide)
  have hsubEpi := lay.seg7_epi_sub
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
  have hcfg : ∀ tl, targetLeaf = some tl →
      (∀ ci < htL layer, chainIdxNat layer ob sI ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob sI a = chainIdxNat layer ob sI b → a = b) ∧
      (∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob sI ci ≠ ab + h) ∧
      ab + height ≤ N_NARR ∧ ob < 2 ^ 32 ∧ sI < 2 ^ 32 := fun tl htl => by
    obtain ⟨hs1L, hob, hab, habN, _⟩ := hsave tl htl
    have hL24 := htL_le_24 layer
    unfold N_NARR at habN ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_, habN, by omega, by omega⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  have hsub := hbtSubtree_spec lay skSeed layer tree height ob ab sI targetLeaf saveV sp
    hl (by omega) hskip hh1 hh2 htl_lt (fun _ h => by rw [htn] at h; cases h) hsp_al hsp_lo hsp_hi hcfg height 0 s1 le_rfl (by simp)
    (fun hne => absurd hl3 hne) (fun _ _ h => by rw [htn] at h; cases h) hpc1
    hs1_2 (by rw [hregsPro .x8 (by decide), hs0]) (by rw [hregsPro .x9 (by decide), hs1])
    (by rw [hregsPro .x18 (by decide), hs2])
    (by rw [hregsPro .x19 (by decide), hs3]) (by rw [hregsPro .x20 (by decide), hs4])
    (by rw [hregsPro .x21 (by decide), hs5]) hs1_22 hs1_23
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11]) hs1_17
    (by rw [hhighPro.getMem_low hsp_lo 16#64 (by decide), hsk0])
    (by rw [hhighPro.getMem_low hsp_lo 24#64 (by decide), hsk1])
    (by rw [hhighPro.getMem_htN hsp_lo layer (by omega), hN])
    (fun tl htl => by
      obtain ⟨_, _, _, _, hct, vf, hvf, hdigs⟩ := hsave tl htl
      exact ⟨by rw [hhighPro.getMem_ctrs6 hsp_lo]; exact hct, vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by rw [hhighPro.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hdigs ci hci).2⟩⟩)
  have hpro_sub := SimRun.steps_then hstPro hsub
  have hfinal := SimRun.then_steps hpro_sub
    (f := fun s2 =>
      let s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 0)) - 0x1000#64))
      let s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * (233 + cs)) - 0x1000#64))
      s4.setPC (s4.getReg .x1 &&& ~~~1#64))
    (k := 8) (cyc := 8)
    (fun s2 _ _ ⟨_, ⟨hs2_pc, _, hs2_24, _, _, _, _, _, hregsS, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
      have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s2 hs2_pc trivial
      set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 0)) - 0x1000#64))
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * (233 + cs)) := by
        simp only [s3, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval,
          hs2_24, hregsS .x19 (by decide), hregsPro .x19 (by decide), hs3, beq_self_eq_true, ↓reduceIte]
        simpa [show 159 + cs + 0 + 74 = 233 + cs by omega] using bv_reloc_idx base (159 + cs + 0) 74
      have hs3_2 : s3.getReg .x2 = sp - 48#64 := by
        rw [SymState.regsPreserved hbtPresNoAuth0 s2 _ .x2 (by simp), hregsS .x2 (by decide), hs1_2]
      have hoblEpi : hbtSymEpilogue.res.obligs s3 := by
        simp only [Result.obligs, hbtSymEpilogue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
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
      have hstEpi := symRun_reloc hbtSymEpilogue hbtIndepEpilogue hsubEpi s3 hpc3 hoblEpi
      set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * (233 + cs)) - 0x1000#64))
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * (239 + cs)) := by
        simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; simpa [show 233 + cs + 6 = 239 + cs by omega] using bv_reloc_idx base (233 + cs) 6
      have hstRet := Steps.of_ret lay.hSeg7_tail 6 hbtSeg7_tail_6 s4
        (by rw [hpc4, BitVec.add_assoc, bv_ofNat_add]; exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega))
      exact Steps.of_eq ((hstNA0.trans hstEpi).trans hstRet) rfl rfl)
  refine hfinal.conseq (m₂ := htBuildTreeMaxSteps height) (by unfold htBuildTreeMaxSteps; omega) ?_
  rintro t res c ⟨s2, c1, ⟨cSub, ⟨_, _, _, _, hs2_14, hs2_15, hs2_16, hs2_hout, hregsS, hhighS, hnarrS, hstkS, _, hinS, _, hstS, hcyS⟩, _, rfl⟩, _, rfl, rfl⟩ _
  set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 0)) - 0x1000#64))
  set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * (233 + cs)) - 0x1000#64))
  have hregsNA0 : RegsPreserved [] s2 s3 := SymState.regsPreserved hbtPresNoAuth0 s2 _
  have hmemNA0 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s2 _
  have hregsEpi : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25] s3 s4 := SymState.regsPreserved hbtPresEpilogue s3 _
  have hmemEpi : ∀ a, s4.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilEpilogue s3 _ a).trans (hmemNA0 a)
  have hs3_2 : s3.getReg .x2 = sp - 48#64 := by rw [hregsNA0 .x2 (by simp), hregsS .x2 (by decide), hs1_2]
  have hs4_ra : s4.getReg .x1 = s.getReg .x1 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, hs3_2, hmemNA0]
    have := hstkS 0#64 (by simp); simp only [BitVec.add_zero] at this; rw [this, hsp_saved.1]
  have hs4_sp : s4.getReg .x2 = sp := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2]
    bv_omega
  have hs4_22 : s4.getReg .x22 = s.getReg .x22 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 8#64 (by simp), hsp_saved.2.1]
  have hs4_23 : s4.getReg .x23 = s.getReg .x23 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 16#64 (by simp), hsp_saved.2.2.1]
  have hs4_24 : s4.getReg .x24 = s.getReg .x24 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 24#64 (by simp), hsp_saved.2.2.2.1]
  have hs4_25 : s4.getReg .x25 = s.getReg .x25 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 32#64 (by simp), hsp_saved.2.2.2.2]
  have hmem_s2_t : ∀ a, (s4.setPC (s4.getReg .x1 &&& ~~~1#64)).getMem a = s2.getMem a := fun a => by
    rw [MachineState.getMem_setPC, hmemEpi a]
  refine ⟨by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_ra],
    (hs2_hout (by omega)).of_eq hmem_s2_t,
    by rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hregsNA0 .x14 (by simp), hs2_14],
    by rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hregsNA0 .x15 (by simp), hs2_15],
    by rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hregsNA0 .x16 (by simp), hs2_16],
    by rw [MachineState.getReg_setPC, hregsEpi .x17 (by decide), hregsNA0 .x17 (by simp), hregsS .x17 (by decide), hs1_17],
    ?_,
    ⟨(hhighPro.trans hhighS).trans (HighMemEqOutside.of_eq hmem_s2_t),
     ((hnarrPro _).trans (hnarrS.mono (fun j ⟨tl, htl, hj⟩ => ⟨by rw [htl]; simp, by
        rcases hj with ⟨_, hj⟩ | ⟨hlt, _, _⟩
        · exact hj
        · exact absurd hlt (lt_irrefl _)⟩))).trans (NarrEqExcept.of_eq hmem_s2_t)⟩,
    ?_,
    by simp only [ExecCost.add, htBuildTreeMaxSteps]; omega,
    by simp only [ExecCost.add, htBuildTreeMaxCycles]; omega⟩
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases h1 : r = .x1; · subst h1; exact hs4_ra
    by_cases h2 : r = .x2; · subst h2; exact hs4_sp
    by_cases h22 : r = .x22; · subst h22; exact hs4_22
    by_cases h23 : r = .x23; · subst h23; exact hs4_23
    by_cases h24 : r = .x24; · subst h24; exact hs4_24
    by_cases h25 : r = .x25; · subst h25; exact hs4_25
    have hnotE : r ∉ ([.x1, .x2, .x22, .x23, .x24, .x25] : List Reg) := by simp [h1, h2, h22, h23, h24, h25]
    have hnotB : r ∉ hbtBodyClob := hbtBodyClob_of_htBuildTreeClob r hr h1 h2 h22 h23 h24 h25
    have h17 : r ≠ .x17 := fun h => hr (by subst h; decide)
    have hnotP : r ∉ ([.x2, .x17, .x22, .x23] : List Reg) := by simp [h2, h17, h22, h23]
    rw [hregsEpi r hnotE, hregsNA0 r (by simp), hregsS r hnotB, hregsPro r hnotP]
  · intro tl htl
    have hdiv0 : tl / 2 ^ height = 0 := Nat.div_eq_of_lt (htl_lt tl htl)
    obtain ⟨hlA, hlS, hCh, hAu⟩ := hinS tl htl hdiv0
    exact ⟨hlA, hlS,
      fun ci hci => (NarrEqExcept.of_eq (W := fun _ => False) hmem_s2_t).narrAt
        ((hcfg tl htl).1 ci hci) (fun h => h) (hCh ci hci),
      fun h hh => (NarrEqExcept.of_eq (W := fun _ => False) hmem_s2_t).narrAt
        (by have := (hcfg tl htl).2.2.2.1; omega) (fun h => h) (hAu h hh).1⟩

theorem HbtMemFrame.getMem_ge_sp {sp : Word} {W : Nat → Prop} {s t : MachineState}
    (h : HbtMemFrame sp W s t) (a : Word) (hge : sp.toNat ≤ a.toNat) (hsp : 0x46c0 ≤ sp.toNat) :
    t.getMem a = s.getMem a :=
  h.1 a (by omega) fun rng hrng => by
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
