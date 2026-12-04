import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftMirror
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Scheme Rv Base Images
open private rcBlk0 rcBlk0_spec rcBlkPostHash rcBlkPostHash_spec rcBlkPreHash rcBlkPreHash_spec rcBlkSetup rcBlkSetup_spec from ShrincsGolfCandidate.Bgs4.Machine.Base
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
private theorem runChain_iter {image : Image} [WidthLift.Mirror image] {base : Word} [WidthLift.Gate image (base+92#64)]
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 curStep rem' : Nat) (curNd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32)
    (hcs : curStep + (rem' + 1) ≤ 128)
    (u : MachineState) (hupc : u.pc = base + 0x34#64)
    (hu6 : u.getReg .x6 = ADDR_HBUF) (hu7 : u.getReg .x7 = ADDR_HOUT)
    (hu11 : u.getReg .x11 = 64#64)
    (hu28 : u.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (hu29 : u.getReg .x29 = BitVec.ofNat 64 curStep)
    (hu30 : u.getReg .x30 = BitVec.ofNat 64 (rem' + 1))
    (hu14 : u.getReg .x14 = nodeLo0 curNd) (hu15 : u.getReg .x15 = nodeLo1 curNd)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit curNd))
    (hm8 : u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : u.getMem (ADDR_HBUF + 32#64) = 0#64)
    (hm40 : u.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : u.getMem (ADDR_HBUF + 48#64) = 0#64)
    (hm56 : u.getMem (ADDR_HBUF + 56#64) = 0#64) :
    WidthLift.Run (WidthLift.physical image) u (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd])) 18
      (fun uNext a cost =>
        uNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) ∧
        uNext.getReg .x6 = ADDR_HBUF ∧
        uNext.getReg .x7 = ADDR_HOUT ∧
        uNext.getReg .x11 = 64#64 ∧
        uNext.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 ∧
        uNext.getReg .x29 = BitVec.ofNat 64 (curStep + 1) ∧
        uNext.getReg .x30 = BitVec.ofNat 64 rem' ∧
        uNext.getReg .x14 = nodeLo0 (ansNode a) ∧
        uNext.getReg .x15 = nodeLo1 (ansNode a) ∧
        uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode a)) ∧
        uNext.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        uNext.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainClob u uNext ∧
        MemEqOutside runChainMem u uNext ∧
        cost = ⟨18, 147, 1, 1⟩) := by
  obtain ⟨uPre, hstPre, huPre_pc, huPre_x5, huPre_x10, huPre_x12, hregsPre,
    huPre_mem0, huPre_mem16, huPre_mem24, huPre_mem_ne⟩ :=
    rcBlkPreHash_spec hsubPre u hupc hu6 hu7
  have huPre_x11 : uPre.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    rw [hregsPre .x11 (by decide), hu11]
  have hvalid : hashArgumentsValid uPre = true :=
    hashArgumentsValid_of uPre ADDR_HBUF ADDR_HOUT 1 huPre_x10 huPre_x11 huPre_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput uPre = wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd] := by
    rw [hashInput_eq_mkQuery uPre ADDR_HBUF 1 le_rfl huPre_x10 huPre_x11 (by decide) (by decide)]
    unfold wireCircuit
    apply mkQuery_congr
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = ADDR_HBUF by decide, huPre_mem0, hu28, hu29, hu16]
      exact packHdr0_step_hi_or kind layer idx1 idx2 curStep curNd hk hl hi1 hi2 (by omega)
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm8]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = ADDR_HBUF + 16#64 by decide, huPre_mem16, hu14]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = ADDR_HBUF + 24#64 by decide, huPre_mem24, hu15]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm32]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm40]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm48]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm56]; rfl
  have hPreHash := WidthLift.Mirror.steps_then hstPre (WidthLift.Gate.exec (old:=image) (pc:=base+92#64) uPre _ huPre_pc huPre_x5 hvalid hquery)
  rw [← bind_pure (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd]))]
  refine (WidthLift.Run.bind
    (ideal₂ := fun a => pure a)
    (m₂ := 7)
    (P₂ := fun _ a _ uNext a' c₂ =>
      a' = a ∧
      uNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) ∧
      uNext.getReg .x6 = ADDR_HBUF ∧
      uNext.getReg .x7 = ADDR_HOUT ∧
      uNext.getReg .x11 = 64#64 ∧
      uNext.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 ∧
      uNext.getReg .x29 = BitVec.ofNat 64 (curStep + 1) ∧
      uNext.getReg .x30 = BitVec.ofNat 64 rem' ∧
      uNext.getReg .x14 = nodeLo0 (ansNode a) ∧
      uNext.getReg .x15 = nodeLo1 (ansNode a) ∧
      uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode a)) ∧
      uNext.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
      uNext.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
      RegsPreserved runChainClob u uNext ∧
      MemEqOutside runChainMem u uNext ∧
      c₂ = ⟨7, 7, 0, 0⟩)
    hPreHash (fun uHash a c₁ ⟨_, ⟨huHash_eq, _⟩, _, _⟩ _ => by
      subst huHash_eq
      have hvpc : (writeHash uPre a).pc = base + 0x60#64 := by
        rw [writeHash_pc, huPre_pc, BitVec.add_assoc]; rfl
      have hv7 : (writeHash uPre a).getReg .x7 = ADDR_HOUT := by
        rw [writeHash_getReg, hregsPre .x7 (by decide), hu7]
      obtain ⟨vNext, hstPost, hvN_pc, hvN_14, hvN_15, hvN_16, hvN_29, hvN_30, hregsPost, hmemPost⟩ :=
        rcBlkPostHash_spec hsubPost (writeHash uPre a) hvpc hv7
      have hwWords := writeHash_getMem_words uPre a
      rw [huPre_x12] at hwWords
      have hrem_eq : (writeHash uPre a).getReg .x30 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := by
        rw [writeHash_getReg, hregsPre .x30 (by decide), hu30]
        exact bv_ofNat_add_neg1 (by omega)
      have hpc_eq : vNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) := by
        rw [hvN_pc, hrem_eq]
        cases rem' with
        | zero => simp
        | succ rem'' =>
          have hne : BitVec.ofNat 64 (rem'' + 1) ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at this; simp at this
          simp [hne]
      have hHbuf_keep : ∀ off : Word, off ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
          vNext.getMem (ADDR_HBUF + off) = u.getMem (ADDR_HBUF + off) := by
        intro off hoff
        rw [hmemPost (ADDR_HBUF + off)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
          (rw [writeHash_getMem_ne uPre a _ (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)
             (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)]
           exact huPre_mem_ne _ (by decide) (by decide) (by decide))
      refine (WidthLift.Mirror.of_steps_val a hstPost).conseq le_rfl ?_
      rintro t _ c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', hpc_eq,
        by rw [hregsPost .x6 (by decide), writeHash_getReg, hregsPre .x6 (by decide), hu6],
        by rw [hregsPost .x7 (by decide), hv7],
        by rw [hregsPost .x11 (by decide), writeHash_getReg, hregsPre .x11 (by decide), hu11],
        by rw [hregsPost .x28 (by decide), writeHash_getReg, hregsPre .x28 (by decide), hu28],
        by rw [hvN_29, writeHash_getReg, hregsPre .x29 (by decide), hu29]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat],
        by rw [hvN_30, hrem_eq],
        by rw [hvN_14, hwWords.1, nodeLo0_ansNode],
        by rw [hvN_15, hwWords.2.1, nodeLo1_ansNode],
        by rw [hvN_16, hwWords.2.2.1, nodeHiBit_eq_and1],
        by rw [hHbuf_keep 8#64 (by simp), hm8],
        by rw [hHbuf_keep 32#64 (by simp), hm32],
        by rw [hHbuf_keep 40#64 (by simp), hm40],
        by rw [hHbuf_keep 48#64 (by simp), hm48],
        by rw [hHbuf_keep 56#64 (by simp), hm56],
        (hregsPre.trans (writeHash_regsPreserved [] uPre a) (fun _ h => h) (by simp)).trans
          hregsPost (by decide) (by decide),
        ?_, rfl⟩
      intro addr haddr
      have h1 := haddr (0x1000, 0x1040) (by simp [runChainMem])
      have h2 := haddr (0x1200, 0x1220) (by simp [runChainMem])
      rw [hmemPost addr, writeHash_getMem_ne uPre a addr
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)]
      exact huPre_mem_ne addr
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1))).conseq (m₂ := 18) (by omega) ?_
  rintro uNext a cost ⟨uHash, a0, c₁, c₂, ⟨cHash, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16, hm8', hm32', hm40', hm48', hm56', hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16, hm8', hm32', hm40', hm48', hm56', hregs, hmem,
    by simp [ExecCost.add, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem runChain_loop {image : Image} [WidthLift.Mirror image] {base : Word} [WidthLift.Gate image (base+92#64)]
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 : Nat)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) :
    ∀ (rem : Nat) (curStep : Nat) (curNd : Node) (u : MachineState),
      1 ≤ rem → curStep + rem ≤ 128 →
      u.pc = base + 0x34#64 →
      u.getReg .x6 = ADDR_HBUF →
      u.getReg .x7 = ADDR_HOUT →
      u.getReg .x11 = 64#64 →
      u.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 →
      u.getReg .x29 = BitVec.ofNat 64 curStep →
      u.getReg .x30 = BitVec.ofNat 64 rem →
      u.getReg .x14 = nodeLo0 curNd →
      u.getReg .x15 = nodeLo1 curNd →
      u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit curNd) →
      u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
      u.getMem (ADDR_HBUF + 32#64) = 0#64 →
      u.getMem (ADDR_HBUF + 40#64) = 0#64 →
      u.getMem (ADDR_HBUF + 48#64) = 0#64 →
      u.getMem (ADDR_HBUF + 56#64) = 0#64 →
      WidthLift.Run (WidthLift.physical image) u (chainWireM kind layer word1 idx1 idx2 curStep rem curNd) (18 * rem)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob u t ∧
          MemEqOutside runChainMem u t ∧
          cost = ⟨18 * rem, 147 * rem, rem, rem⟩) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro curStep curNd u _ hcs hupc hu6 hu7 hu11 hu28 hu29 hu30 hu14 hu15 hu16
      hm8 hm32 hm40 hm48 hm56
    have hiter := runChain_iter hcode hsubPre hsubPost hecall_code kind layer word1 idx1 idx2
      curStep rem' curNd hk hl hi1 hi2 hcs u hupc hu6 hu7 hu11 hu28 hu29 hu30 hu14 hu15 hu16
      hm8 hm32 hm40 hm48 hm56
    unfold chainWireM
    cases rem' with
    | zero =>
      simp only [chainWireM]
      refine (WidthLift.Run.bind
        (ideal₂ := fun a => pure (ansNode a))
        (m₂ := 0)
        (P₂ := fun uNext a _ t res c₂ => t = uNext ∧ res = ansNode a ∧ c₂ = ⟨0, 0, 0, 0⟩)
        hiter (fun uNext a _ _ _ => WidthLift.Mirror.of_steps_val (old:=image) (ansNode a) (Steps.refl uNext))).conseq
        (m₂ := 18 * 1) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨hpcN, _, _, _, _, _, _, h14, h15, h16, _, _, _, _, _, hregs, hmem, rfl⟩,
        _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨by simpa using hpcN, h14, h15, h16, hregs, hmem, rfl⟩
    | succ rem'' =>
      have hcomb := WidthLift.Run.bind
        (ideal₂ := fun a => chainWireM kind layer word1 idx1 idx2 (curStep + 1) (rem'' + 1) (ansNode a))
        (m₂ := 18 * (rem'' + 1))
        (P₂ := fun uNext _ _ t res c₂ =>
          t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob uNext t ∧
          MemEqOutside runChainMem uNext t ∧
          c₂ = ⟨18 * (rem'' + 1), 147 * (rem'' + 1), rem'' + 1, rem'' + 1⟩)
        hiter (fun uNext a _ hpost _ => by
          rcases hpost with ⟨hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16,
            hm8', hm32', hm40', hm48', hm56', _, _, _⟩
          have hpc' : uNext.pc = base + 0x34#64 := by simpa using hpcN
          exact ih (curStep + 1) (ansNode a) uNext (by omega) (by omega) hpc'
            h6 h7 h11 h28 h29 h30 h14 h15 h16 hm8' hm32' hm40' hm48' hm56')
      refine hcomb.conseq (m₂ := 18 * (rem'' + 1 + 1)) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hregs1, hmem1, rfl⟩,
        _, ⟨htpc, h14, h15, h16, hregs2, hmem2, rfl⟩, _, rfl⟩ _
      refine ⟨htpc, h14, h15, h16, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_⟩
      simp only [ExecCost.add]; congr 1 <;> omega

theorem runChain_spec {image : Image} [WidthLift.Mirror image] {base : Word} [WidthLift.Gate image (base+92#64)]
    (hcode : CodeAt image base runChainCode)
    (kind layer word1 idx1 idx2 start n : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32)
    (hsteps : start + n ≤ 128)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 n)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    WidthLift.Run (WidthLift.physical image) s (chainWireM kind layer word1 idx1 idx2 start n nd) (14 + 18 * n)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res ∧
        t.getReg .x15 = nodeLo1 res ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside runChainMem s t ∧
        cost = if n = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 18 * n, 14 + 147 * n, n, n⟩) := by
  have hret_code : runChainCode[31]? = some 0x00008067#32 := rfl
  have hecall_code : runChainCode[23]? = some 0x00000073#32 := rfl
  have hsub0 : CodeAt image base rcBlk0 := by
    have := CodeAt.sub hcode 0 1 (by decide)
    simpa [rcBlk0] using this
  have hsubSetup : CodeAt image (base + 4#64) rcBlkSetup := CodeAt.sub hcode 1 12 (by decide)
  have hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash := CodeAt.sub hcode 13 10 (by decide)
  have hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash := CodeAt.sub hcode 24 7 (by decide)
  obtain ⟨s1, hst0, hpc1, hregs0, hmem0⟩ := rcBlk0_spec hsub0 s hpc
  cases n with
  | zero =>
    simp only [chainWireM]
    have hpc0 : s1.pc = base + BitVec.ofNat 64 (4 * 31) := by simpa [ha3] using hpc1
    have hstRet := Steps.of_ret hcode 31 hret_code s1 hpc0
    have htot : Steps image s 2 2 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      Steps.of_eq (hst0.trans hstRet) (by rfl) (by rfl)
    refine (WidthLift.Mirror.of_steps_val nd htot).conseq (m₂ := 14 + 18 * 0) (by omega) ?_
    rintro t _ cost ⟨rfl, rfl, rfl⟩ _
    have hregs_fin : RegsPreserved [] s (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (fun _ h => h)
    refine ⟨?_, ?_, ?_, ?_, hregs_fin.mono (by simp), ?_, rfl⟩
    · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by simp)]
    · rw [hregs_fin .x14 (by simp), ha4]
    · rw [hregs_fin .x15 (by simp), ha5]
    · rw [hregs_fin .x16 (by simp), ha6]
    · intro a _; rw [MachineState.getMem_setPC, hmem0 a]
  | succ m =>
    have hm1_ne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)] at this
      simp at this
    have hpc0 : s1.pc = base + 4#64 := by simpa [ha3, hm1_ne] using hpc1
    obtain ⟨sLoop, hstSetup, hpcLoop, h6, h7, h11, h28, h29, h30, h14, h15, h16,
      hm8, hm32, hm40, hm48, hm56, hregsSetup, hmemSetup⟩ := rcBlkSetup_spec hsubSetup s1 hpc0
    have hInitSteps : Steps image s 13 13 sLoop :=
      Steps.of_eq (hst0.trans hstSetup) (by rfl) (by rfl)
    have hregs_init : RegsPreserved runChainClob s sLoop :=
      hregs0.trans hregsSetup (by simp) (fun _ h => h)
    have hmem_init : MemEqOutside runChainMem s sLoop :=
      fun addr haddr => (hmemSetup addr haddr).trans (hmem0 addr)
    have hloop_call := runChain_loop hcode hsubPre hsubPost hecall_code kind layer word1 idx1 idx2
      hk hl hi1 hi2 (m + 1) start nd sLoop (by omega) hsteps hpcLoop
      h6 h7 h11
      (by rw [h28, hregs0 .x10 (by simp), ha0])
      (by rw [h29, hregs0 .x12 (by simp), ha2])
      (by rw [h30, hregs0 .x13 (by simp), ha3])
      (by rw [h14, hregs0 .x14 (by simp), ha4])
      (by rw [h15, hregs0 .x15 (by simp), ha5])
      (by rw [h16, hregs0 .x16 (by simp), ha6])
      (by rw [hm8, hregs0 .x11 (by simp), ha1])
      hm32 hm40 hm48 hm56
    have hInitLoop := WidthLift.Mirror.steps_then hInitSteps hloop_call
    have hFinal := WidthLift.Mirror.then_steps hInitLoop (fun t res cost ⟨c', ⟨htpc, _⟩, _, _⟩ _ =>
      Steps.of_ret hcode 31 hret_code t htpc)
    refine hFinal.conseq (m₂ := 14 + 18 * (m + 1)) (by omega) ?_
    rintro u res cost ⟨t, c₁, ⟨c', ⟨htpc, h14', h15', h16', hregs_l, hmem_l, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hra : t.getReg .x1 = s.getReg .x1 := (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) .x1 (by decide)
    refine ⟨by rw [hra]; rfl, by simpa using h14', by simpa using h15', by simpa using h16', ?_, ?_, ?_⟩
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) r hr
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact (hmem_init.trans hmem_l) a ha
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, ExecCost.add]
      congr 1 <;> omega


#print axioms runChain_spec
end ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
