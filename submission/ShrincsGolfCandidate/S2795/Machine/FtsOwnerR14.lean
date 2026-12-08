import ShrincsGolfCandidate.S2795.Machine.FtsOwnerChain

/-! # `bgs_build_owner`: leaves of the last round (two PRF calls, then four guard chains) -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### PRF calls -/

bbo_block gA 33 18
bbo_block gB 52 4
bbo_block gC 57 1

/-- PRF packet number `k` in the hash buffer. -/
structure PrfBuf (s : MachineState) (w k : Nat) (seed : BitVec 128) : Prop where
  w0 : s.getMem 0x1000#64 = packHdr0 TAG_PRF 1 14 k 0 0 0
  w1 : s.getMem 0x1008#64 = BitVec.ofNat 64 w
  w2 : s.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : s.getMem 0x1018#64 = seed.extractLsb' 64 64
  z : s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

theorem prf_hash {i k pos ow : Nat} {seed : BitVec 128} {D : BitVec 64} (hpc : s.pc = pcO i) (hi : CODE_bgs_build_owner[i]? = some 0x00000073#32)
    (hb : PrfBuf s (bgsWord1 pos 0 ow) k seed) (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64) (h11 : s.getReg .x11 = 64#64)
    (h12 : s.getReg .x12 = D) (hD : D.toNat % 8 = 0 ∧ D.toNat + 32 ≤ MEMORY_BYTES) :
    Run s (hQuery (wireBgsPrf pos 14 ow k seed)) 1 1 fun t a => t = writeHash s a := by
  have hf : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner i _ hi s hpc, decode_ecall]
  have hq : hashInput s = wireBgsPrf pos 14 ow k seed := by
    apply hashInput_eq_mkQuery s 0x1000#64 1 le_rfl _ h10 h11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hb.w0, hb.w1, hb.w2, hb.w3, hb.z.1, hb.z.2.1, hb.z.2.2.1, hb.z.2.2.2]
  refine (SimRun.of_hash hf h5 (hashArgumentsValid_of s 0x1000#64 D 1 h10 h11 h12 le_rfl (by decide) (by decide) hD.1 hD.2) hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hbl : (wireBgsPrf pos 14 ow k seed).blocks = 1 := mkQuery_blocks 1 le_rfl _
  exact ⟨rfl, by simp only [hbl]; omega, by simp only [hbl]; exact le_rfl⟩

/-- Chain starts in memory. -/
def Seeds (s : MachineState) (sd : List (BitVec 128)) : Prop :=
  ∀ x < 4, s.getMem (BitVec.ofNat 64 (0x4500 + 16 * x)) = nodeLo0 (seedNode (sd.getD x 0)) ∧ s.getMem (BitVec.ofNat 64 (0x4508 + 16 * x)) = nodeLo1 (seedNode (sd.getD x 0))

abbrev prfR : Nat × Nat := (0x4500, 0x4540)

theorem hash_frame (a : BitVec 256) {D : Nat} (h12 : s.getReg .x12 = BitVec.ofNat 64 D) (hD : D + 32 < 2 ^ 64) : Fr [] [(D, D + 32)] s (writeHash s a) :=
  ⟨writeHash_regsPreserved _ _ _, fun x hx => by
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 32 → x ≠ BitVec.ofNat 64 (D + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    exact writeHash_getMem_ne s a x (by rw [h12]; exact hn 0 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 8 (by decide))
      (by rw [h12, bv_ofNat_add]; exact hn 16 (by decide)) (by rw [h12, bv_ofNat_add]; exact hn 24 (by decide))⟩

theorem prf_run {o : Own} {seed : BitVec 128} {β : Type} {k : List (BitVec 128) → OracleComp HashSpec β} {K B : Nat} {Q : MachineState → β → Prop}
    (hpc : s.pc = pcO 33) (c : Ctx o s) (hseed : SkSeedInMem s seed)
    (h : ∀ t sd, t.pc = pcO 58 → Fr (.x24 :: callerClob) [hbR, prfR] s t → t.getReg .x24 = BitVec.ofNat 64 0 → Seeds t sd → Run t (k sd) K B Q) :
    Run s (do
      let a0 ← hQuery (wireBgsPrf o.pos 14 o.ow 0 seed)
      let a1 ← hQuery (wireBgsPrf o.pos 14 o.ow 1 seed)
      k [a0.extractLsb' 0 128, a0.extractLsb' 128 128, a1.extractLsb' 0 128, a1.extractLsb' 128 128]) (25 + K) (2 + B) Q := by
  have s1 := blk gA (by decide) hpc trivial
  have m1 : ∀ x, (gA.res.toState s).getMem x = memEval s gA.res.st.mem x := fun _ => rfl
  have b1 : PrfBuf (gA.res.toState s) (bgsWord1 o.pos 0 o.ow) 0 seed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [m1] <;> simp [gA.res, memEval, Addr.eval, E.eval, c.x20, hseed.1, hseed.2]
    decide
  have f1 : Fr (.x24 :: callerClob) [hbR, prfR] s (gA.res.toState s) := by
    refine ⟨SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
    have h0 := ha hbR (by simp)
    simp only [gA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval]; rintro rfl; revert h0; decide)
  have p1 : (gA.res.toState s).pc = pcO 51 := rfl
  have r5 : (gA.res.toState s).getReg .x5 = 0#64 := rfl
  have r6 : (gA.res.toState s).getReg .x6 = 57601#64 := rfl
  have r10 : (gA.res.toState s).getReg .x10 = 0x1000#64 := rfl
  have r11 : (gA.res.toState s).getReg .x11 = 64#64 := rfl
  have r12 : (gA.res.toState s).getReg .x12 = 0x4500#64 := rfl
  refine (Run.steps s1 (by decide) (K := 1 + (4 + (1 + (1 + K)))) ?_).mono (by simp only [gA.res]; omega) le_rfl fun _ _ h => h
  generalize gA.res.toState s = t1 at *
  refine (Run.bind (prf_hash p1 rfl b1 r5 r10 r11 r12 (by decide)) (K' := 4 + (1 + (1 + K))) (B' := 1 + B) fun t2 a0 h2 => ?_).mono le_rfl (by omega) fun _ _ h => h
  have f2 : Fr [] [(0x4500, 0x4500 + 32)] t1 t2 := h2 ▸ hash_frame a0 r12 (by decide)
  have w2 := writeHash_getMem_words t1 a0
  rw [← h2, r12] at w2
  have p2 : t2.pc = pcO 52 := by rw [h2, writeHash_pc, p1]; rfl
  clear h2
  -- second packet
  have q6 : t2.getReg .x6 = 57601#64 := (f2.1 _ (by decide)).trans r6
  have q10 : t2.getReg .x10 = 0x1000#64 := (f2.1 _ (by decide)).trans r10
  have q12 : t2.getReg .x12 = 0x4500#64 := (f2.1 _ (by decide)).trans r12
  have s3 := blk gB (by decide) p2 (by ev [gB.res, q10]; decide)
  have m3 : ∀ x, (gB.res.toState t2).getMem x = if x = 0x1000#64 then packHdr0 TAG_PRF 1 14 1 0 0 0 else t2.getMem x := fun x => by
    rw [Result.toState_getMem]; simp only [gB.res, memEval, Addr.eval, E.eval, BinOp.eval, q10, q6]; rfl
  have hz : ∀ x : BitVec 64, x ≠ 0x1000#64 → (x.toNat < 0x4500) → (gB.res.toState t2).getMem x = t1.getMem x := fun x hx h => by
    rw [m3, if_neg hx]; exact f2.2 _ (by simp; left; exact h)
  have b3 : PrfBuf (gB.res.toState t2) (bgsWord1 o.pos 0 o.ow) 1 seed :=
    ⟨by rw [m3, if_pos rfl], (hz _ (by decide) (by decide)).trans b1.w1, (hz _ (by decide) (by decide)).trans b1.w2, (hz _ (by decide) (by decide)).trans b1.w3,
      (hz _ (by decide) (by decide)).trans b1.z.1, (hz _ (by decide) (by decide)).trans b1.z.2.1, (hz _ (by decide) (by decide)).trans b1.z.2.2.1,
      (hz _ (by decide) (by decide)).trans b1.z.2.2.2⟩
  have f3 : Fr (.x24 :: callerClob) [hbR, prfR] t2 (gB.res.toState t2) := ⟨SymState.regsPreserved rfl t2 _, fun x hx => by
    rw [m3, if_neg]; rintro rfl; have := hx hbR (by simp); revert this; decide⟩
  have u12 : (gB.res.toState t2).getReg .x12 = 0x4520#64 := by ev [gB.res, q12]; decide
  have u5 : (gB.res.toState t2).getReg .x5 = 0#64 := (f2.1 _ (by decide)).trans r5
  have u10 : (gB.res.toState t2).getReg .x10 = 0x1000#64 := q10
  have u11 : (gB.res.toState t2).getReg .x11 = 64#64 := (f2.1 _ (by decide)).trans r11
  have p3 : (gB.res.toState t2).pc = pcO 56 := rfl
  have w3 : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → (gB.res.toState t2).getMem x = t2.getMem x := fun x hx => by
    rw [m3, if_neg]; rintro rfl; revert hx; decide
  refine Run.steps s3 (by decide) ?_
  generalize gB.res.toState t2 = t3 at *
  refine Run.bind (prf_hash p3 rfl b3 u5 u10 u11 u12 (by decide)) fun t4 a1 h4 => ?_
  have f4 : Fr [] [(0x4520, 0x4520 + 32)] t3 t4 := h4 ▸ hash_frame a1 u12 (by decide)
  have w4 := writeHash_getMem_words t3 a1
  rw [← h4, u12] at w4
  have p4 : t4.pc = pcO 57 := by rw [h4, writeHash_pc, p3]; rfl
  clear h4
  refine Run.steps (blk gC (by decide) p4 trivial) (by decide) (h _ _ rfl ?_ rfl ?_)
  · refine (((f1.trans (f2.weaken (by simp) ?_)).trans f3).trans (f4.weaken (by simp) ?_)).trans (frR rfl rfl _) <;> simp [Sub]
  · have hlow : ∀ x : BitVec 64, 0x4500 ≤ x.toNat → x.toNat < 0x4520 → t4.getMem x = t2.getMem x := fun x h1 h2 =>
      (f4.2 _ (by simp; left; exact h2)).trans (w3 x h1)
    have l0 := seedNode_extract256_lo a0; have l1 := seedNode_extract256_hi a0
    have l2 := seedNode_extract256_lo a1; have l3 := seedNode_extract256_hi a1
    intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.1.trans l0.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.1.trans l0.2.1.symm)⟩
    · exact ⟨(hlow _ (by decide) (by decide)).trans (w2.2.2.1.trans l1.1.symm), (hlow _ (by decide) (by decide)).trans (w2.2.2.2.trans l1.2.1.symm)⟩
    · exact ⟨w4.1.trans l2.1.symm, w4.2.1.trans l2.2.1.symm⟩
    · exact ⟨w4.2.2.1.trans l3.1.symm, w4.2.2.2.trans l3.2.1.symm⟩

/-! ### Guard chains -/

bbo_block gD 58 12
bbo_block gE 70 11
bbo_block gF 81 10
bbo_block gG 91 1
bbo_block gH 92 6
bbo_block gI 98 10
bbo_block gJ 108 2

theorem seed_hi (x : BitVec 128) : BitVec.ofNat 64 (nodeHiBit (seedNode x)) = 0#64 := by rw [(seedNode_parts x).2.2]

theorem gD_run {j : Nat} {sd : List (BitVec 128)} (hpc : s.pc = pcO 58) (hj : j < 4) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s sd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x19 then pcO 70 else pcO 92) ∧ NodeRegs t .x10 .x11 .x12 (seedNode (sd.getD j 0)) ∧
      t.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 ∧ Fr (.x25 :: callerClob) [] s t := by
  have hh : ∀ j < 4, 536929024#64 ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 := by decide
  refine ⟨gD.res.toState s, blk gD (by decide) hpc ?_, ?_, ⟨?_, ?_, (seed_hi _).symm⟩, ?_, frR rfl rfl _⟩
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gD.res, h24]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x19 <;> simp [h] <;> rfl
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]; rw [← (hs j hj).1]; congr 2; omega
  · ev [gD.res, h24, shl_nat, bv_ofNat_add]; rw [← (hs j hj).2]; congr 2; omega
  · ev [gD.res, h24]; exact hh j hj

theorem gE_run {o : Own} {e : Nat} {h0 : BitVec 64} (hpc : s.pc = pcO 70) (c : Ctx o s) (he : e ≤ 19) (hd : s.getMem 0x1250#64 = BitVec.ofNat 64 e) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 81 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (19 - e) ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x26 = BitVec.ofNat 64 e ∧
      t.getReg .x27 = BitVec.ofNat 64 (19 - e) ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] [] s t := by
  have hsub : 19#64 - BitVec.ofNat 64 e = BitVec.ofNat 64 (19 - e) := bv_ofNat_sub he (by omega)
  exact ⟨gE.res.toState s, blk gE (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, by ev [gE.res, hd, hsub], rfl, hd, by ev [gE.res, hd, hsub], frR rfl rfl _⟩

theorem gF_run {o : Own} {a b : Nat} {h0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 81) (c : Ctx o s) (h25 : s.getReg .x25 = h0) (h26 : s.getReg .x26 = BitVec.ofNat 64 a)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 b) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 91 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 a ∧ t.getReg .x17 = 1#64 ∧ Nd t 0x2000 nd ∧
      Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s t := by
  have hm := store3 (s := s) (t := gF.res.toState s) (a := 0x2000) (nd := nd) (fun _ => rfl) (by decide) rfl rfl rfl h.1 h.2.1 h.2.2
  exact ⟨gF.res.toState s, blk gF (by decide) hpc trivial, rfl, rfl, h25, c.x20, h27, h26, rfl, hm.1, SymState.regsPreserved rfl s _, hm.2⟩

theorem gH_run {o : Own} {h0 : BitVec 64} (hpc : s.pc = pcO 92) (c : Ctx o s) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 98 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 19 ∧ t.getReg .x17 = 1#64 ∧ Fr [.x1, .x13, .x14, .x15, .x16, .x17] [] s t :=
  ⟨gH.res.toState s, blk gH (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, rfl, rfl, frR rfl rfl _⟩

theorem gI_run {j : Nat} {nd : Node} (hpc : s.pc = pcO 98) (hj : j < 4) (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = (if j + 1 < 4 then pcO 58 else pcO 108) ∧ t.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x24 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have hm := store3 (s := s) (t := gI.res.toState s) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨gI.res.toState s, blk gI (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [gI.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gI.res, h24, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [gI.res, h24, bv_ofNat_add]

/-- Registers of the guard loop, and what one guard chain may write besides its end. -/
def gClob : List Reg := callerClob ++ [.x24, .x25, .x26, .x27]
def guR (o : Own) : List (Nat × Nat) := [hbR, if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guard_one {o : Own} (ok : o.Ok) (hr : o.r = 14) {j : Nat} {sd : List (BitVec 128)} (hpc : s.pc = pcO 58) (c : Ctx o s) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s sd) :
    Run s (ftsChainSaveM o.pos 14 o.ow 2 j (o.ds.getD 2 0) (seedNode (sd.getD j 0))) (485 + 1) 19 fun t b =>
      t.pc = pcO 98 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ t.getReg .x24 = BitVec.ofNat 64 j ∧ Fr gClob (if o.act ∧ j = o.lf then guR o else [hbR]) s t ∧
        (o.act → j = o.lf → Nd t 0x2000 b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := gD_run hpc hj h24 hs
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have he : o.ds.getD 2 0 ≤ 19 := by have h := ok.ds 2; rwa [hr] at h
  have hiff : BitVec.ofNat 64 j = s.getReg .x19 ↔ o.act = true ∧ j = o.lf := by
    rw [c.x19]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  have a24 := (f1.1 .x24 (by decide)).trans h24
  by_cases hopen : o.act = true ∧ j = o.lf
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hdig : t1.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) := c1.dig 2 (by rw [hr]; decide)
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, x26, x27, f2⟩ := gE_run p1 c1 he hdig a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (seedNode (sd.getD j 0)) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub])
    rw [if_pos hopen]
    unfold ftsChainSaveM
    rw [show cap 14 2 = 19 from rfl]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainCall p2 (R := pcO 81) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 _ _ (by omega) n2 x13 x14 x15 x16 x17)
      (K' := 10 + (26 + 21 * o.ds.getD 2 0 + (1 + 0))) (B' := o.ds.getD 2 0 + 0) fun t3 mid h3 => ?_))).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    obtain ⟨t4, s4, p4, ra4, y13, y14, y15, y16, y17, N4, f4⟩ := gF_run (h0 := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0) p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a1)
      ((f3.1 _ (by decide)).trans x26) ((f3.1 _ (by decide)).trans x27) n3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainCall p4 (R := pcO 91) (by rw [ra4]; decide) o.pos 14 o.ow 2 j _ _ mid (by omega) n4 y13 y14 y15 y16 y17) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have hb : Sub [hbR] (guR o) := by simp [Sub, guR]
    have hcl : ∀ r ∈ callerClob, r ∈ gClob := by decide
    refine Run.steps (blk gG (by decide) p5 trivial) (by decide) (Run.ret ⟨rfl, n5, ?_, ((((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
      (f3.weaken hcl hb)).trans (f4.weaken (by decide) (by simp [Sub, guR, hopen.1]))).trans ((f5.weaken hcl hb).trans (frR rfl rfl _)), fun _ _ => ?_⟩)
    · change t5.getReg .x24 = _
      rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
    · exact (N4.frame f5.2 (by decide) (by simp)).frame (frR rfl rfl [] : Fr callerClob [] t5 (gG.res.toState t5)).2 (by decide) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, f2⟩ := gH_run p1 c1 a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (seedNode (sd.getD j 0)) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full he (chainCall p2 (R := pcO 98) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 19 _ (by omega) n2
      x13 x14 x15 x16 x17)))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact a24,
      ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (h3.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩

/-- What the last round writes before the climb. -/
def g14R (o : Own) : List (Nat × Nat) := [hbR, (0x5c200, 0x5c400), if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guards_run {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : List (BitVec 128)} (hpc : s.pc = pcO 58) (c : Ctx o s) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (hs : Seeds s sd) :
    Run s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0) (4 * 496) (4 * 19) fun t as =>
      as.length = 4 ∧ t.pc = pcO 108 ∧ Fr gClob (g14R o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧ (o.act → Nd t 0x2000 (as.getD o.lf 0).2) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have hF0 := ok.F0
  have hsub : Sub (g14R o) (cWr o) := by
    cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have hsub1 : ∀ j, Sub (if o.act ∧ j = o.lf then guR o else [hbR]) (g14R o) := fun j => by split <;> simp [Sub, g14R, guR]
  refine (Run.seq (fun i as u => u.pc = (if i < 4 then pcO 58 else pcO 108) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧ Fr gClob (g14R o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hs' : Seeds u sd := fun x hx => by
      have key : ∀ a, 0x4500 ≤ a → a < 0x4540 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => mem_nat hf.2 (by omega) (by
        cases h : o.act <;> simp [g14R, h] <;> omega)
      exact ⟨(key _ (by omega) (by omega)).trans (hs x hx).1, (key _ (by omega) (by omega)).trans (hs x hx).2⟩
    refine (Run.andThen (c := 10) (guard_one ok hr hupc (c.frame ok hf (by decide) hsub) hi hu24 hs') ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, q1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := gI_run p1 hi n1 q1
    refine ⟨t2, 10, le_rfl, s2, p2, q2, hf.trans ((f1.weaken (fun _ h => h) (hsub1 i)).trans (f2.weaken (by decide) ?_)), ?_, fun ha hs => ?_⟩
    · simp [Sub, g14R]; omega
    · have harr1 : Arr t1 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        cases h : o.act
        · simp
        · by_cases h' : i = o.lf <;> simp [guR, h, h'])
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hlf⟩

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
