import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildSubtree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx bv_ofNat_toNat_small hbtIndepPrologue hbtIndepNoAuth0 hbtIndepEpilogue hbtPresPrologue hbtPresNoAuth0 hbtPresEpilogue hbtMemNilNoAuth0 hbtMemNilEpilogue hbtSeg5_61 htL_le_23 hbtBodyClob_of_htBuildTreeClob from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem tree {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x2e00 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hsave : ∀ tl, targetLeaf = some tl →
      sigBase + htL layer + height ≤ TOTAL_NODES ∧
      SigHiZeroRange sigBase (sigBase + htL layer + height) s ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    WidthLift.Run (WidthLift.physical image) s (treehashM skSeed layer tree targetLeaf saveV height 0)
      (htBuildTreeMaxSteps height)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved htBuildTreeClob s t ∧
        HbtMemFrame (s.getReg .x2) targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        (∀ tl, targetLeaf = some tl →
          res.2.1.length = height ∧
          res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < height, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0))) ∧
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
  have hsubPro := HtBuildTreeLayout.seg0_sub lay 0 9 (by decide)
  have hsubNA0 := HtBuildTreeLayout.seg5_sub lay 0 1 (by decide)
  have hsubEpi := HtBuildTreeLayout.seg5_sub lay 55 6 (by decide)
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
  have hstPro : Steps image s 9 9 _ :=
    Steps.of_eq (symRun_reloc hbtSymPrologue hbtIndepPrologue hsubPro s (by simpa using hpc) hoblPro) rfl rfl
  set s1 := hbtSymPrologue.res.st.toState s (hbtSymPrologue.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, hbtSymPrologue.res, E.eval]
    simpa using bv_reloc_idx base 0 9
  have hregsPro : RegsPreserved [.x2, .x22, .x23] s s1 := SymState.regsPreserved hbtPresPrologue s _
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
  have hmfPro : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s1 :=
    HbtMemFrame.of_memEqOutside_single hmemPro ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩ (by omega)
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
  have hsub := subtree lay skSeed layer tree height sigBase targetLeaf saveV sp
    hl hh1 hh2 htl_lt hsp_al hsp_lo hsp_hi height 0 s1 le_rfl (by simp) hpc1
    hs1_2 (by rw [hregsPro .x9 (by decide), hs1]) (by rw [hregsPro .x18 (by decide), hs2])
    (by rw [hregsPro .x19 (by decide), hs3]) (by rw [hregsPro .x20 (by decide), hs4])
    (by rw [hregsPro .x21 (by decide), hs5]) hs1_22 hs1_23
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11])
    (by rw [hmfPro.getMem_skSeed.1, hsk0]) (by rw [hmfPro.getMem_skSeed.2, hsk1])
    (fun tl htl => by
      obtain ⟨hsb, hhz, vf, hvf, hdigs⟩ := hsave tl htl
      refine ⟨hsb, fun _ idx h1 h2 h3 => ?_, fun hlt => absurd hlt (lt_irrefl _), vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by rw [hmfPro.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_23 layer))]; exact (hdigs ci hci).2⟩⟩
      exact (SigSlotEq.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; omega) h3).hi_zero (hhz idx h1 h2 h3))
  have hpro_sub := WidthLift.Mirror.steps_then hstPro hsub
  have hfinal := WidthLift.Mirror.then_steps hpro_sub
    (f := fun s2 =>
      let s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
      let s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
      s4.setPC (s4.getReg .x1 &&& ~~~1#64))
    (k := 8) (cyc := 8)
    (fun s2 _ _ ⟨_, ⟨hs2_pc, _, hs2_24, _, _, _, _, hregsS, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
      have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s2 hs2_pc trivial
      set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 196) := by
        simp only [s3, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval,
          hs2_24, hregsS .x19 (by decide), hregsPro .x19 (by decide), hs3, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 141 55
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
      set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 202) := by
        simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; exact bv_reloc_idx base 196 6
      have hstRet := Steps.of_ret lay.hSeg5 61 hbtSeg5_61 s4
        (by rw [hpc4, BitVec.add_assoc, bv_ofNat_add])
      exact Steps.of_eq ((hstNA0.trans hstEpi).trans hstRet) rfl rfl)
  refine hfinal.conseq (m₂ := htBuildTreeMaxSteps height) (by unfold htBuildTreeMaxSteps; omega) ?_
  rintro t res c ⟨s2, c1, ⟨cSub, ⟨_, _, _, _, hs2_14, hs2_15, hs2_16, hregsS, hmfS, hstkS, _, hc1S, _, _, hstS, hcyS⟩, _, rfl⟩, _, rfl, rfl⟩ _
  set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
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
    by rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hregsNA0 .x14 (by simp), hs2_14],
    by rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hregsNA0 .x15 (by simp), hs2_15],
    by rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hregsNA0 .x16 (by simp), hs2_16],
    ?_, (hmfPro.trans hmfS).trans (HbtMemFrame.of_eq hmem_s2_t), ?_,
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
    have hnotP : r ∉ ([.x2, .x22, .x23] : List Reg) := by simp [h2, h22, h23]
    rw [hregsEpi r hnotE, hregsNA0 r (by simp), hregsS r hnotB, hregsPro r hnotP]
  · intro tl htl
    have hdiv0 : tl / 2 ^ height = 0 := Nat.div_eq_of_lt (htl_lt tl htl)
    obtain ⟨hlA, hlS, hCh, hAu, _⟩ := hc1S tl htl hdiv0
    exact ⟨hlA, hlS,
      fun ci hci => (SigSlotEq.of_eq hmem_s2_t (sigBase + ci)).sigNodeAt (hCh ci hci),
      fun h hh => (SigSlotEq.of_eq hmem_s2_t (sigBase + htL layer + h)).sigNodeAt (hAu h hh)⟩

#print axioms tree
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
