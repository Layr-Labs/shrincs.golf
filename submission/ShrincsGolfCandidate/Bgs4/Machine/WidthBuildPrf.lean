import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx HtBuildTreeLayout.seg0_sub bv_ofNat_toNat_small packHdr0_prfHt hbtIndepChainPar hbtIndepPrfPre hbtIndepPrfPost hbtPresChainPar hbtPresPrfPre hbtPresPrfPost hbtMemNilChainPar nodeLo0_seedNode_lo nodeLo1_seedNode_lo nodeLo0_seedNode_hi nodeLo1_seedNode_hi SigSlotEq.of_eq TStackPreservedFrom.of_eq HighMemEqOutside.of_eq HighMemEqOutside.mono HighMemEqOutside.trans StackSavedPreserved.trans from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem prf {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    WidthLift.Run (WidthLift.physical image) s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 38
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 53) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨38, 167, 1, 1⟩) := by
  have hsubPar := HtBuildTreeLayout.seg0_sub lay 11 2 (by decide)
  have hsubPre := HtBuildTreeLayout.seg0_sub lay 13 24 (by decide)
  have hsubPost := HtBuildTreeLayout.seg0_sub lay 38 11 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 11 2
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblPre : hbtSymPrfPre.res.obligs s1 := by
    simp [Result.obligs, hbtSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPre := symRun_reloc hbtSymPrfPre hbtIndepPrfPre hsubPre s1 hpc1 hoblPre
  set s2 := hbtSymPrfPre.res.st.toState s1 (hbtSymPrfPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 37) := by
    simp only [s2, SymState.toState_pc, hbtSymPrfPre.res, E.eval]
    exact bv_reloc_idx base 13 24
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved hbtPresPrfPre s1 _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsPar .x9 (by decide), hs1]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsPar .x18 (by decide), hs2]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregsPar .x22 (by decide), hs6]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 (2 * pair) := by rw [hregsPar .x24 (by decide), hs8]
  have hq : hashInput s2 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_9, hs1_22, hs1_24]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, bv_ofNat_shr (by omega), show 2 * pair / 2 ^ 1 = pair by omega]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs1_18]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk0]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk1]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hPreHash := WidthLift.Mirror.steps_then (Steps.of_eq (hstPar.trans hstPre) rfl rfl : Steps image s 26 26 s2)
    (WidthLift.Gate.exec (old:=image) (pc:=base+148#64) s2 _ hpc2 hs2_5 hval hq)
  rw [← bind_pure (hQuery (wirePrfHt layer tree leaf pair skSeed))]
  refine (WidthLift.Run.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 53) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = base + BitVec.ofNat 64 (4 * 38) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + 4#64 = BitVec.ofNat 64 (4 * 38) by decide]
      have hoblPost : hbtSymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, hbtSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstPost : Steps image (writeHash s2 ans) 11 11 _ :=
        Steps.of_eq (symRun_reloc hbtSymPrfPost hbtIndepPrfPost hsubPost (writeHash s2 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s2 ans
      rw [hs2_12] at hw
      refine (WidthLift.Mirror.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymPrfPost.res.pc.eval (writeHash s2 ans) + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) :=
        SymState.regsPreserved hbtPresPrfPost (writeHash s2 ans) pcPost
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) := by
        apply SymState.memEqOutside (writeHash s2 ans) pcPost
        intro kv hkv a ha
        have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [hbtSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymPrfPost.res, E.eval]; exact bv_reloc_idx base 38 15
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_seedNode_lo]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED]
        have hne : (0x2a00#64 : Word) ≠ 0x2a08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeLo0_seedNode_hi]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED,
          show (0x2a00#64 + 8#64 : Word) = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by decide, hw.2.2.2, nodeLo1_seedNode_hi]
      · exact (((hregsPar.mono (by decide)).trans (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s2 ans) (fun _ h => h) (fun _ h => h)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1040) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        have ha3 := ha (0x2a00, 0x2a10) (by simp)
        rw [hmemPost a (fun r hr => by simp at hr; rwa [hr]),
          writeHash_getMem_ne s2 ans a
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemPre a (fun r hr => by simp at hr; rwa [hr]), hmemPar a])).conseq (m₂ := 38) (by omega) ?_
  rintro t ans cost ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, ho0, ho1, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, ho0, ho1, hr, hm,
    by simp [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]⟩
#print axioms prf
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
