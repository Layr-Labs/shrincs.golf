import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthBuildFields
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
open ShrincsGolf Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images BuildTree
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open private bv_reloc_idx bv_reloc_sub bv_ofNat_toNat_small packHdr0_H_ht hbtIndepNoAuth0 hbtIndepNoAuth1 hbtIndepMergePre hbtIndepMergePost hbtPresNoAuth0 hbtPresNoAuth1 hbtPresMergePre hbtPresMergePost hbtMemNilNoAuth0 hbtMemNilNoAuth1 hbtMemNilMergePost from ShrincsGolfCandidate.Bgs4.Machine.BuildTree

theorem merge {image : Image} [WidthLift.Mirror image] {base rcBase wsnBase : Word} [WidthLift.Gate image (base+148#64)] [WidthLift.Gate image (base+496#64)] [WidthLift.Gate image (base+740#64)] [WidthLift.Gate image (rcBase+92#64)]
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree height h baseIdx : Nat) (left right : Node)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 141))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    WidthLift.Run (WidthLift.physical image) s (hQuery (wireH layer tree baseIdx h left right)) 45
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost = ⟨45, 174, 1, 1⟩) := by
  have hsubNA0 := HtBuildTreeLayout.seg5_sub lay 0 1 (by decide)
  have hsubNA1 := HtBuildTreeLayout.seg5_sub lay 1 2 (by decide)
  have hsubMP := HtBuildTreeLayout.seg5_sub lay 11 33 (by decide)
  have hsubPost := HtBuildTreeLayout.seg5_sub lay 45 8 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := hbtSymNoAuth0.res.st.toState s (hbtSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  have hne_h : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 height := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 142) := by
    simp only [s1, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3,
      beq_false_of_ne hne_h, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 141 1
  have hregsNA0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresNoAuth0 s _
  have hmemNA0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s _
  have hstNA1 := symRun_reloc hbtSymNoAuth1 hbtIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := hbtSymNoAuth1.res.st.toState s1 (hbtSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * baseIdx + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * baseIdx + 1 &&& 1) = 1; rw [Nat.and_one_is_mod]; omega
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 152) := by
    simp only [s2, SymState.toState_pc, hbtSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsNA0 .x25 (by simp), hs9, hodd, show (1#64 != 0#64) = true by decide, ↓reduceIte]
    exact bv_reloc_idx base 142 10
  have hregsNA1 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresNoAuth1 s1 _
  have hmemNA1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilNoAuth1 s1 _ a).trans (hmemNA0 a)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts0 : BitVec.ofNat 64 h <<< 5 + 0x1600#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_TSTACK = 0x1600#64 from rfl]; congr 2; omega
  have hts8 : BitVec.ofNat 64 h <<< 5 + 0x1608#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    rw [show (0x1608#64 : Word) = 0x1600#64 + 8#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hts16 : BitVec.ofNat 64 h <<< 5 + 0x1610#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    rw [show (0x1610#64 : Word) = 0x1600#64 + 16#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hn0 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)).toNat = 0x1600 + 32 * h := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn8 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)).toNat = 0x1600 + 32 * h + 8 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn16 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)).toNat = 0x1600 + 32 * h + 16 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hregsNA1 .x24 (by decide), hregsNA0 .x24 (by simp), hs8]
  have hoblMP : hbtSymMergePre.res.obligs s2 := by
    simp only [Result.obligs, hbtSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16]
    have h0 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn0]; unfold MEMORY_BYTES; omega) (by rw [hn0]; omega)
    have h8 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn8]; unfold MEMORY_BYTES; omega) (by rw [hn8]; omega)
    have h16 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn16]; unfold MEMORY_BYTES; omega) (by rw [hn16]; omega)
    simp [h0, h8, h16]
  have hstMP := symRun_reloc hbtSymMergePre hbtIndepMergePre hsubMP s2 hpc2 hoblMP
  set s3 := hbtSymMergePre.res.st.toState s2 (hbtSymMergePre.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 152) - 0x1000#64))
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 185) := by
    simp only [s3, SymState.toState_pc, hbtSymMergePre.res, E.eval]; exact bv_reloc_idx base 152 33
  have hregsMP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] s2 s3 :=
    SymState.regsPreserved hbtPresMergePre s2 _
  have hmemMP : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymMergePre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs3_5 : s3.getReg .x5 = 0#64 := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsNA1 .x9 (by decide), hregsNA0 .x9 (by simp), hs1]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsNA1 .x18 (by decide), hregsNA0 .x18 (by simp), hs2]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1) := by rw [hregsNA1 .x25 (by decide), hregsNA0 .x25 (by simp), hs9]
  have hs2_14 : s2.getReg .x14 = nodeLo0 right := by rw [hregsNA1 .x14 (by decide), hregsNA0 .x14 (by simp), ha4]
  have hs2_15 : s2.getReg .x15 = nodeLo1 right := by rw [hregsNA1 .x15 (by decide), hregsNA0 .x15 (by simp), ha5]
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by rw [hregsNA1 .x16 (by decide), hregsNA0 .x16 (by simp), ha6]
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 baseIdx := by
    simp only [s3, SymState.toState_getReg, hbtSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs2_25]
    change BitVec.ofNat 64 (2 * baseIdx + 1) >>> 1 = BitVec.ofNat 64 baseIdx
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hq : hashInput s3 = wireH layer tree baseIdx h left right := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs2_9, hs2_24, hs2_25, hs2_16, hsh5, hts16, hmemNA1, ht16]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
      have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, hsh40, hsh41, bv_ofNat_shr (by omega), show (2 * baseIdx + 1) / 2 ^ 1 = baseIdx by omega]
      exact packHdr0_H_ht layer baseIdx h left right hl (by omega) (by omega)
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_18]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_24, hsh5, hts0, hmemNA1, ht0, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_24, hsh5, hts8, hmemNA1, ht8, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_14, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_15, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
  have hPreHash := WidthLift.Mirror.steps_then (Steps.of_eq ((hstNA0.trans hstNA1).trans hstMP) rfl rfl : Steps image s 36 36 s3)
    (WidthLift.Gate.exec (old:=image) (pc:=base+740#64) s3 _ hpc3 hs3_5 hval hq)
  rw [← bind_pure (hQuery (wireH layer tree baseIdx h left right))]
  refine (WidthLift.Run.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨8, 8, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s3 ans).pc = base + BitVec.ofNat 64 (4 * 186) := by
        rw [writeHash_pc, hpc3, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 185) + 4#64 = BitVec.ofNat 64 (4 * 186) by decide]
      have hoblPost : hbtSymMergePost.res.obligs (writeHash s3 ans) := by
        simp [Result.obligs, hbtSymMergePost.res, Oblig.all, Oblig.holds]
      have hstPost : Steps image (writeHash s3 ans) 8 8 _ :=
        Steps.of_eq (symRun_reloc hbtSymMergePost hbtIndepMergePost hsubPost (writeHash s3 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s3 ans
      rw [hs3_12] at hw
      refine (WidthLift.Mirror.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymMergePost.res.pc.eval (writeHash s3 ans) + (base + BitVec.ofNat 64 (4 * 186) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x14, .x15, .x16, .x24] (writeHash s3 ans) (hbtSymMergePost.res.st.toState (writeHash s3 ans) pcPost) :=
        SymState.regsPreserved hbtPresMergePost (writeHash s3 ans) pcPost
      have hmemPost : ∀ a, (hbtSymMergePost.res.st.toState (writeHash s3 ans) pcPost).getMem a = (writeHash s3 ans).getMem a :=
        SymState.memEq_of_nil hbtMemNilMergePost (writeHash s3 ans) pcPost
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [pcPost, SymState.toState_pc, hbtSymMergePost.res, E.eval]
        have := bv_reloc_sub base 186 53 (by decide) (by decide)
        simpa using this
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_ansNode]
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_ansNode]
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeHiBit_eq_and1]
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval,
          writeHash_getReg, hregsMP .x24 (by decide), hs2_24]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      · rw [hregsPost .x25 (by decide), writeHash_getReg, hs3_25]
      · exact ((((hregsNA0.mono (by simp)).trans (hregsNA1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsMP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s3 ans) (fun _ h => h) (fun _ h => h)).trans
          (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1040) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a, writeHash_getMem_ne s3 ans a
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemMP a (fun r hr => by simp at hr; rw [hr]; exact ha1), hmemNA1 a])).conseq (m₂ := 45) (by omega) ?_
  rintro t ans c ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, h16, h24, h25, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, h24, h25, hr, hm,
    by simp [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]⟩
#print axioms merge
end ShrincsGolfCandidate.Bgs4.Machine.WidthBuild
