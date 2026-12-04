import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx bv_ofNat_ult_small packHdr0_wotsLeaf hbtIndepLeafHdr hbtIndepLeafZpSet hbtIndepLeafPre hbtIndepLeafPost hbtPresLeafHdr hbtPresLeafZpSet hbtPresLeafPre hbtPresLeafPost hbtMemNilLeafZpSet hbtMemNilLeafPre hbtMemNilLeafPost hbtCopyLoop_spec hbtZeroPadLoop_spec from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem leafHash {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree leaf L : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 23) (hlen : endpoints.length = L)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 93))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hebuf : ∀ i < L,
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (endpoints.getD i 0) ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (endpoints.getD i 0)) :
    WidthLift.Run (WidthLift.physical image) s (hQuery (wireWotsLeaf layer tree leaf endpoints)) 450
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 450 ∧ cost.cycles ≤ 1225) := by
  have hsubHdr := HtBuildTreeLayout.seg4_sub lay 10 14 (by decide)
  have hsubZpSet := HtBuildTreeLayout.seg4_sub lay 30 3 (by decide)
  have hsubPre := HtBuildTreeLayout.seg4_sub lay 36 5 (by decide)
  have hsubPost := HtBuildTreeLayout.seg4_sub lay 42 8 (by decide)
  have hoblHdr : hbtSymLeafHdr.res.obligs s := by
    simp [Result.obligs, hbtSymLeafHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstHdr := symRun_reloc hbtSymLeafHdr hbtIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := hbtSymLeafHdr.res.st.toState s (hbtSymLeafHdr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 107) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafHdr.res, E.eval]; exact bv_reloc_idx base 93 14
  have hregsHdr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved hbtPresLeafHdr s _
  have hmemHdr : MemEqOutside [(0x1000, 0x1010)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [hbtSymLeafHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs1_hdr0 : s1.getMem ADDR_HBUF = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf endpoints) := by
    simp only [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HBUF, hs1, hs6, hs9, show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
    exact packHdr0_wotsLeaf layer leaf endpoints hl hlf (by omega)
  have hs1_hdr1 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2]
  have hs1_x6 : s1.getReg .x6 = ADDR_HBUF := by simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    simp only [s1, SymState.toState_getReg, hbtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, hs10]
    change BitVec.ofNat 64 L <<< 4 = _; rw [bv_ofNat_shl]; congr 1; omega
  obtain ⟨s2, hstCp, hpc2, hs2_28, hs2_cp, hregsCp, hmemCp⟩ :=
    hbtCopyLoop_spec lay (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  have hstZpSet := symRun_reloc hbtSymLeafZpSet hbtIndepLeafZpSet hsubZpSet s2 hpc2 trivial
  set s3 := hbtSymLeafZpSet.res.st.toState s2 (hbtSymLeafZpSet.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hregsZpSet : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved hbtPresLeafZpSet s2 _
  have hmemZpSet : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilLeafZpSet s2 _
  have hs3_29 : s3.getReg .x29 = 0x1180#64 := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval,
      hregsCp .x6 (by decide), hs1_x6, ADDR_HBUF]; decide
  have hs3_28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) := by
    rw [hregsZpSet .x28 (by decide), hs2_28]; simp
  have hstZp : ∃ s4, Steps image s3 (3 * (46 - 2 * L)) (3 * (46 - 2 * L)) s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 119) ∧
      (∀ w, 2 + 2 * L ≤ w → w < 48 → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1010 + 8 * (2 * L), 0x1180)] s3 s4 := by
    have hult_set : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L))) 0x1180#64 = decide (2 * L < 46) := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add,
        show (0x1180#64 : Word) = BitVec.ofNat 64 0x1180 from rfl, bv_ofNat_ult_small (by omega) (by decide)]
      by_cases hlt : 2 * L < 46 <;> simp [hlt] <;> omega
    by_cases hL23 : 2 * L = 46
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 119) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add,
          show (ADDR_HBUF + 0x180#64 : Word) = 0x1180#64 by decide, hult_set,
          show ¬ (2 * L < 46) by omega, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 113 6
      refine ⟨s3, by rw [show 46 - 2 * L = 0 by omega]; exact Steps.refl s3, hpc3,
        fun w hw1 hw2 => by omega, RegsPreserved.refl _ s3, MemEqOutside.refl _ s3⟩
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 116) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add,
          show (ADDR_HBUF + 0x180#64 : Word) = 0x1180#64 by decide, hult_set,
          show 2 * L < 46 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 113 3
      obtain ⟨s4, hst4, hpc4, hzero, hregs4, hmem4⟩ :=
        hbtZeroPadLoop_spec lay (46 - 2 * L) (2 * L) s3 (by omega) (by omega) hpc3 hs3_28 hs3_29
      refine ⟨s4, hst4, hpc4, fun w hw1 hw2 => ?_, hregs4, hmem4⟩
      have h1 := hzero (w - (2 + 2 * L)) (by omega)
      rwa [show 16 + 8 * (2 * L + (w - (2 + 2 * L))) = 8 * w by omega] at h1
  obtain ⟨s4, hst4, hpc4, hs4_zero, hregs4, hmem4⟩ := hstZp
  have hstPre := symRun_reloc hbtSymLeafPre hbtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := hbtSymLeafPre.res.st.toState s4 (hbtSymLeafPre.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
  have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 124) := by
    simp only [s5, SymState.toState_pc, hbtSymLeafPre.res, E.eval]; exact bv_reloc_idx base 119 5
  have hregsPre : RegsPreserved [.x5, .x10, .x11, .x12] s4 s5 := SymState.regsPreserved hbtPresLeafPre s4 _
  have hmemPre : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hbtMemNilLeafPre s4 _
  have hs5_5 : s5.getReg .x5 = 0#64 := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 6 hs5_10 hs5_11 hs5_12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s5 = wireWotsLeaf layer tree leaf endpoints := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 6 (by decide) hs5_10 hs5_11 (by decide) (by decide)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmemPre]
    by_cases hw0 : w = 0
    · subst hw0; simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte]
      rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
        hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr0]
    · by_cases hw1 : w = 1
      · subst hw1; simp only [hw0, ↓reduceIte]
        rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
          hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr1]
      · simp only [hw0, hw1, ↓reduceIte, nodesPayloadWord]
        by_cases hlt : w < 2 + 2 * L
        · have hj : w - 2 < 2 * L := by omega
          have hi : (w - 2) / 2 < L := by omega
          rw [hmem4 _ (fun r hr => by
            simp at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmemZpSet]
          have hcp := hs2_cp (w - 2) hj
          rw [show 16 + 8 * (0 + (w - 2)) = 8 * w by omega, Nat.zero_add] at hcp
          rw [hcp, hmemHdr _ (fun r hr => by
            simp at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have he := hebuf ((w - 2) / 2) hi
          have hget : endpoints[(w - 2) / 2]? = some (endpoints.getD ((w - 2) / 2) 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hget]
          by_cases hev : (w - 2) % 2 = 0
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega, he.1]
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega, he.2]
        · rw [hs4_zero w (by omega) hw, List.getElem?_eq_none (by omega)]; rfl
  have hst_0_5 : Steps image s (14 + 6 * (2 * L) + 3 + 3 * (46 - 2 * L) + 5)
      (14 + 6 * (2 * L) + 3 + 3 * (46 - 2 * L) + 5) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpSet).trans hst4).trans hstPre) rfl rfl
  have hPreHash := WidthLift.Mirror.steps_then hst_0_5 (WidthLift.Gate.exec (old:=image) (pc:=base+496#64) s5 _ hpc5 hs5_5 hval hq)
  rw [← bind_pure (hQuery (wireWotsLeaf layer tree leaf endpoints))]
  refine (WidthLift.Run.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨8, 8, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s5 ans).pc = base + BitVec.ofNat 64 (4 * 125) := by
        rw [writeHash_pc, hpc5, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + 4#64 = BitVec.ofNat 64 (4 * 125) by decide]
      have hoblPost : hbtSymLeafPost.res.obligs (writeHash s5 ans) := by
        simp [Result.obligs, hbtSymLeafPost.res, Oblig.all, Oblig.holds]
      have hstPost : Steps image (writeHash s5 ans) 8 8 _ :=
        Steps.of_eq (symRun_reloc hbtSymLeafPost hbtIndepLeafPost hsubPost (writeHash s5 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s5 ans
      rw [hs5_12] at hw
      have hregs_0_5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 :=
        ((((hregsHdr.mono (by decide)).trans (hregsCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsZpSet.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine (WidthLift.Mirror.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymLeafPost.res.pc.eval (writeHash s5 ans) + (base + BitVec.ofNat 64 (4 * 125) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x14, .x15, .x16, .x24, .x25] (writeHash s5 ans) (hbtSymLeafPost.res.st.toState (writeHash s5 ans) pcPost) :=
        SymState.regsPreserved hbtPresLeafPost (writeHash s5 ans) pcPost
      have hmemPost : ∀ a, (hbtSymLeafPost.res.st.toState (writeHash s5 ans) pcPost).getMem a = (writeHash s5 ans).getMem a :=
        SymState.memEq_of_nil hbtMemNilLeafPost (writeHash s5 ans) pcPost
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymLeafPost.res, E.eval]; exact bv_reloc_idx base 125 8
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_ansNode]
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_ansNode]
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeHiBit_eq_and1]
      · simp [hbtSymLeafPost.res, RegFile.get, E.eval]
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, writeHash_getReg,
          hregs_0_5 .x22 (by decide), hs6]
      · exact ((hregs_0_5.mono (by decide)).trans (writeHash_regsPreserved _ s5 ans) (fun _ h => h) (fun _ h => h)).trans
          (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1180) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a, writeHash_getMem_ne s5 ans a
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemPre a,
          hmem4 a (fun r hr => by simp at hr; rw [hr]; omega), hmemZpSet a,
          hmemCp a (fun r hr => by simp at hr; rw [hr]; omega),
          hmemHdr a (fun r hr => by simp at hr; rw [hr]; omega)])).conseq (m₂ := 450) (by omega) ?_
  rintro t ans c ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, h16, h24, h25, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, h24, h25, hr, hm,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, blocks_wireWotsLeaf, ORACLE_QUERY_RISCV_CYCLES]; omega⟩

#print axioms leafHash
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
