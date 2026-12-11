import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Generic field helpers for specialized layer-3 keygen (`poly_at`, `prf`, `lwu`/`sw` `div`) -/

namespace ShrincsGolfCandidate.S2769.Machine.KgField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.FieldRun

set_option maxRecDepth 8000

abbrev paInitC : List (BitVec 32) := (CODE_KG_poly_at.drop 2).take 6
abbrev paLoadC : List (BitVec 32) := (CODE_KG_poly_at.drop 8).take 3
abbrev paStepC : List (BitVec 32) := (CODE_KG_poly_at.drop 12).take 2
abbrev prfLoopC : List (BitVec 32) := (CODE_KG_coefs.drop 27).take 7
abbrev divInitC : List (BitVec 32) := (CODE_KG_coefs.drop 34).take 8
abbrev divL1C : List (BitVec 32) := (CODE_KG_coefs.drop 42).take 1
abbrev divL2C : List (BitVec 32) := (CODE_KG_coefs.drop 44).take 2
abbrev divL3C : List (BitVec 32) := (CODE_KG_coefs.drop 47).take 3
abbrev divStoreC : List (BitVec 32) := (CODE_KG_coefs.drop 50).take 5

private def paA : List (BitVec 32) := paInitC
private def paB : List (BitVec 32) := paLoadC
private def paC : List (BitVec 32) := paStepC
shrincs_block paSymA := symRun {} paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
private theorem paIndA : allPcIndep paA = true := rfl
private theorem paIndB : allPcIndep paB = true := rfl
private theorem paIndC : allPcIndep paC = true := rfl

/-- One turn of the loop (generic over KG and SG). -/
theorem pa_step_gen {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hi : i < 9) (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 6))
    (h8 : s.getReg .x8 = a + BitVec.ofNat 64 (32 * i)) (h9 : s.getReg .x9 = a) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc) (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, Steps image s 56 80 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ (∀ j, i = j + 1 → t.getReg .x8 = a + BitVec.ofNat 64 (32 * j)) ∧ t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := add_nat (by omega)
  rw [nodeAt_nat hcP] at hn
  have s1 := symRun_reloc paSymB paIndB hB s hpc (by
    simp only [Result.obligs, paSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h8]
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;> simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat] <;> omega)
  have r1 : RegsPreserved [.x14, .x15, .x16] s (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymB.res.st) rfl s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have v1 : NatRegs (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, paSymB.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off p _ _ _ (by simp [paSymB.res, E.eval])
  generalize paSymB.res.st.toState s (paSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t1 at *
  obtain ⟨wJ, offJ, hcJ, hdJ, htJ⟩ := hJ
  have hf : fetch image t1 = some (.base (.JAL .x1 offJ)) := by
    rw [CodeAt.fetch_at hcJ 0 wJ rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ]
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall hm hf (by rw [p1]; exact htJ)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hp4 10) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13) v1
  rw [p1, BitVec.add_assoc] at p2
  have s3 := symRun_reloc paSymC paIndC hC t2 p2 (by simp [Result.obligs, paSymC.res, Oblig.all])
  have r12 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (by decide)
  have e8 := (r12 .x8 (by decide)).trans h8
  have e9 := (r12 .x9 (by decide)).trans h9
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, paSymC.res, E.eval, BinOp.eval, CmpOp.eval, e8, e9, bv_uge_eq, eg, decide_eq_true_eq]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r12.trans (SymState.regsPreserved (clob := [.x8]) rfl t2 _) (by decide) (by decide)
  · intro m
    rw [SymState.memEq_of_nil (st := paSymC.res.st) rfl t2 _ m, m2, m1]
  · rintro j rfl
    simp only [SymState.toState_getReg, paSymC.res, RegFile.get, E.eval, BinOp.eval, e8]
    apply BitVec.eq_of_toNat_eq
    rw [eg, add_nat (by omega)]; omega
  · exact ((r2 .x13 (by decide)).trans (r1 .x13 (by decide))).trans h13
  · exact v2

/-- The loop, entered with the coefficients above `i` done (generic over KG and SG). -/
theorem pa_loop_gen {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 296 ≤ MEMORY_BYTES)
    (hlen : cs.length ≤ 9) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 6) → s.getReg .x8 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x9 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, Steps image s (56 * (i + 1)) (80 * (i + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved (.x8 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step_gen hm hB hJ hC hp4 x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step_gen hm hB hJ hC hp4 x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

/-- Generic body of `poly_at` (words `0..11` after the 2-word prologue): clobbers `x8, x9 :: callerClob`, leaves memory untouched. -/
theorem pa_body_gen {image : Image} {b p : Word} (hm : CodeAt image b mulmodC)
    (hA : CodeAt image p paInitC)
    (hB : CodeAt image (p + BitVec.ofNat 64 (4 * 6)) paLoadC)
    (hJ : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b)
    (hC : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) paStepC)
    (hp4 : p.toNat % 4 = 0)
    (s : MachineState) (hpc : s.pc = p)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t, Steps image s (6 + 56 * cs.length) (6 + 80 * cs.length) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 12) ∧
      RegsPreserved (.x8 :: .x9 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hAA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 296 < 0x200000 ∧ a.toNat + 296 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  have hpos := hcs.pos
  have hlen := hcs.len
  have s1 := symRun_reloc paSymA paIndA hA s hpc (by
    simp only [Result.obligs, paSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ha1]; lane_acc)
  have v1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x8 = s.getMem (a + 288#64) ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x9 = a ∧
      (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, paSymA.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, Nat.zero_div, and_self]
  have r1 : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] s (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := paSymA.res.st) rfl s (paSymA.res.pc.eval s + (p - 0x1000#64))
  have p1 : (paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64))).pc = p + BitVec.ofNat 64 (4 * 6) := bv_reloc_eq p _ _ rfl
  generalize paSymA.res.st.toState s (paSymA.res.pc.eval s + (p - 0x1000#64)) = t1 at *
  have hN : ∀ j < cs.length, NodeAt t1 (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
    have h := hcs.mem j hj; simpa only [NodeAt, m1] using h
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop_gen hm hB hJ hC hp4 x a cs hx hAA.1 hAA.2.1 hAA.2.2.2 hlen hcs.lt (cs.length - 1) (by omega) t1 p1 (v1.1.trans hcs.last) v1.2.1 v1.2.2.1
    (by rw [List.drop_eq_nil_of_le (by omega)]; exact v1.2.2.2) hN
  refine ⟨t2, (s1.trans s2).of_eq (by simp only [paSymA.res]; omega) (by simp only [paSymA.res]; omega), p2,
    r1.trans r2 (by decide) (by decide), fun m => (m2 m).trans (m1 m), v2⟩


/-! ### PRF loop using `x3 = 0x1000` -/

private def cfP1 : List (BitVec 32) := prfLoopC.take 1
private def cfP2 : List (BitVec 32) := (prfLoopC.drop 2).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
private theorem cfIndP1 : allPcIndep cfP1 = true := rfl
private theorem cfIndP2 : allPcIndep cfP2 = true := rfl

/-- Registers that stay fixed in the loop (`x3 = 0x1000`). -/
def KgPrfRegs (s : MachineState) : Prop := s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64 ∧ s.getReg .x3 = 0x1000#64

theorem kg_cf_turn {image : Image} {p : Word} (hc : CodeAt image p prfLoopC) (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 5)
    (s : MachineState) (hpc : s.pc = p) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : KgPrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    SimRun image s (hQuery (wirePrfHt l tree g c seed)) 7 (fun t a k =>
      t.pc = p + BitVec.ofNat 64 (4 * if r = 0 then 7 else 0) ∧ RegsPreserved prfClob s t ∧ t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧ (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have s1 := symRun_reloc cfSymP1 cfIndP1 (by have h := CodeAt.sub hc 0 1 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligs, cfSymP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3]; decide)
  generalize hq1 : cfSymP1.res.pc.eval s + (p - 0x1000#64) = q1 at *
  have r1 : ∀ r, (cfSymP1.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : (cfSymP1.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    have := read_reg cfSymP1.res.st s q1 .x3 0#64 (v := .reg .x6) rfl
    rw [h3] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (cfSymP1.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymP1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : (cfSymP1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 1) := hq1.symm.trans (bv_reloc_eq p _ _ (by simp [cfSymP1.res, E.eval]))
  generalize cfSymP1.res.st.toState s q1 = t1 at *
  have hf : fetch image t1 = some (.base .ECALL) := (CodeAt.fetch_at hc 1 0x00000073#32 rfl t1 p1).trans decode_ecall
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1 ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hq : hashInput t1 = wirePrfHt l tree g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact (m1 _ (by decide)).trans b1
    · exact (m1 _ (by decide)).trans b2
    · exact (m1 _ (by decide)).trans b3
    · exact (m1 _ (by decide)).trans b4
    · exact (m1 _ (by decide)).trans b5
    · exact (m1 _ (by decide)).trans b6
    · exact (m1 _ (by decide)).trans b7
  refine ((SimRun.steps_then s1 (SimRun.of_hash hf (by rw [r1, h5]) hva hq)).then_steps_var (M := 5) ?_).conseq (by simp [cfSymP1.res]) (fun _ _ _ h _ => h)
  rintro t a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = p + BitVec.ofNat 64 (4 * 2) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_reloc cfSymP2 cfIndP2 (CodeAt.sub hc 2 5 (by decide)) z pz (by simp [Result.obligs, cfSymP2.res, Oblig.all])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := cfSymP2.res.st) rfl z (cfSymP2.res.pc.eval z + (p + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  refine ⟨_, _, _, by simp [cfSymP2.res], s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymP2.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]
      exact bv_reloc_off p _ _ _ (by decide)
  · intro r hr
    rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
    exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 32
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 24
  · intro r' hr'
    simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
    exact g2 r' hr'
  · intro i hi
    rw [m3, ← bv_ofNat_add]
    interval_cases i
    · exact (congrArg z.getMem (BitVec.add_zero _)).trans hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hk : ∀ k < 32, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 k := by
      rintro k hk rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [m3, hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), m1]
    rintro rfl
    exact absurd h1 (by decide)
  · simp [ExecCost.add, cfSymP1.res, cfSymP2.res]; omega

/-! ### All calls -/

theorem kg_cf_prf {image : Image} {p : Word} (hc : CodeAt image p prfLoopC) (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 5 → ∀ s : MachineState, s.pc = p → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → KgPrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      SimRun image s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (7 * (r + 1)) (fun t as k =>
        t.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved prfClob s t ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (kg_cf_turn hc seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, rfl⟩, rfl⟩ -
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by simp⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (kg_cf_turn hc seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) (m₂ := 7 * (r + 1))
      (P₂ := fun t a k1 u bs k => ∃ as, (u.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved prfClob t u ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧
        as.length = r + 1 ∧ (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) ∧ bs = a :: as)
      (by
        rintro t a k ⟨pt, rt, e6, e12, -, e13, wt, mt, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11, h3⟩ := hR
        exact (ih (c + 1) (by omega) t (pt.trans (BitVec.add_zero p)) e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11,
          (rt _ (by decide)).trans h3⟩ e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, rfl⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, rfl⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, ExecCost.mk.injEq]; refine ⟨by omega, by ring, by omega, by omega⟩


/-! ### Long-division loop using `lwu`/`sw` -/

private def cfL1 : List (BitVec 32) := divL1C
private def cfL2 : List (BitVec 32) := divL2C
private def cfL3 : List (BitVec 32) := divL3C
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 10
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 10
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 10
private theorem cfInd1 : allPcIndep cfL1 = true := rfl
private theorem cfInd2 : allPcIndep cfL2 = true := rfl
private theorem cfInd3 : allPcIndep cfL3 = true := rfl

/-- Registers changed by one limb (`x22` and `x23` are no longer touched). -/
def kgLimbClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x28, .x29, .x30, .x31]

theorem lwu4_ofNat {w : Nat} (hw : w < 2 ^ 64) : (UnOp.ld .wu 4).eval (BitVec.ofNat 64 w) = BitVec.ofNat 64 (w / 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mask32_tb : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide

theorem lwu0_replace_hi {w q : Nat} :
    (UnOp.ld .wu 0).eval (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q).truncate 32)) = BitVec.ofNat 64 (w % 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32 replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [Nat.testBit_mod_two_pow]; simp [h32, hi]
  · rw [Nat.testBit_mod_two_pow]; simp [h32]

theorem replace_lo_hi {w q1 q0 : Nat} (hq0 : q0 < 2 ^ 32) :
    replaceWord32 (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q1).truncate 32)) 0 ((BitVec.ofNat 64 q0).truncate 32) =
      BitVec.ofNat 64 (q1 * 2 ^ 32 + q0) := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.zero_mul, Nat.sub_zero,
    Nat.not_lt_zero, decide_false, Bool.not_false]
  rw [mask32_tb i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    simp [show ¬ (32 ≤ i) by omega]
  · have hge : 32 ≤ i := by omega
    have hlt : i - 32 < 64 := by omega
    have hlt32 : i - 32 < 32 := by omega
    rw [mask32_tb (i - 32) hlt]
    simp only [h32, hlt32, hlt, decide_false, decide_true, Bool.false_and, Bool.or_false, Bool.not_false,
      Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq0 (Nat.pow_le_pow_right (by decide) hge))]
    simp [hge]

/-- Code of the long-division loop at `p_div` (`21` words: `divInitC`, `divL1C`, `jal1`, `divL2C`, `jal2`, `divL3C`, `divStoreC`). -/
structure KgDivAt (image : Image) (b p : Word) : Prop where
  hp4 : p.toNat % 4 = 0
  init : CodeAt image p divInitC
  l1 : CodeAt image (p + BitVec.ofNat 64 (4 * 8)) divL1C
  c1 : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b
  l2 : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) divL2C
  c2 : CallAt image (p + BitVec.ofNat 64 (4 * 12)) b
  l3 : CodeAt image (p + BitVec.ofNat 64 (4 * 13)) divL3C
  st : CodeAt image (p + BitVec.ofNat 64 (4 * 16)) divStoreC

theorem kg_cf_limb {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : KgDivAt image b p)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 20) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps image s 108 156 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 16 else 8) ∧ RegsPreserved kgLimbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAl : (BitVec.ofNat 64 (0x4000 + 8 * j)).toNat % 8 = 0 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hAv0 : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 4 = true := accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hAv4 : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j) + 4#64) 4 = true := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < P_F := by norm_num [P_F]
  -- high half: lwu x14, 4(x21)
  have s1 := symRun_reloc cfSymL1 cfInd1 hc.l1 s hpc (by
    simp only [Result.obligs, cfSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero]; exact ⟨hAl, hAv4⟩)
  generalize hq1 : cfSymL1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x14] s (cfSymL1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymL1.res.st) rfl s q1
  have v1 : (cfSymL1.res.st.toState s q1).getReg .x14 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL1.res, RegFile.get, E.eval, h21, hn, BitVec.add_zero]
    exact lwu4_ofNat hw
  have p1 : (cfSymL1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 9) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL1.res, E.eval]))
  generalize cfSymL1.res.st.toState s q1 = t1 at *
  obtain ⟨wJ1, offJ1, hcJ1, hdJ1, htJ1⟩ := hc.c1
  have hf1 : fetch image t1 = some (.base (.JAL .x1 offJ1)) := by
    rw [CodeAt.fetch_at hcJ1 0 wJ1 rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ1]
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall hm hf1 (by rw [p1]; exact htJ1)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.hp4 10) r (2 ^ 32) (w / 2 ^ 32) hr le_rfl (small_lt hhi) (fun _ => hhi)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13)
    (small_regs hhi v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  rw [p1, BitVec.add_assoc] at p2
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have t2_mem : t2.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w := (m2 _).trans ((m1 _).trans hn)
  -- sw x17, 4(x21); lwu x14, 0(x21)
  have s3 := symRun_reloc cfSymL2 cfInd2 hc.l2 t2 p2 (by
    simp only [Result.obligs, cfSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2_21, BitVec.add_zero]
    exact ⟨hAv0, hAl, hAv4⟩)
  generalize hq3 : cfSymL2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64) = q3 at *
  have r3 : RegsPreserved [.x14] t2 (cfSymL2.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have v3 : (cfSymL2.res.st.toState t2 q3).getReg .x14 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL2.res, RegFile.get, E.eval, t2_21, t2_mem, u2]
    exact lwu0_replace_hi
  have m3_eq : (cfSymL2.res.st.toState t2 q3).getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F)).truncate 32) := by
    simp only [SymState.toState_getMem, cfSymL2.res, memEval, Addr.eval, E.eval, t2_21, t2_mem, u2, BitVec.add_zero, if_true]; rfl
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → (cfSymL2.res.st.toState t2 q3).getMem m = t2.getMem m := fun m hm => by
    simp only [SymState.toState_getMem, cfSymL2.res, memEval, Addr.eval, E.eval, t2_21, BitVec.add_zero, if_neg hm]
  have p3 : (cfSymL2.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 12) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL2.res, E.eval]))
  generalize cfSymL2.res.st.toState t2 q3 = t3 at *
  obtain ⟨wJ2, offJ2, hcJ2, hdJ2, htJ2⟩ := hc.c2
  have hf2 : fetch image t3 = some (.base (.JAL .x1 offJ2)) := by
    rw [CodeAt.fetch_at hcJ2 0 wJ2 rfl t3 (p3.trans (BitVec.add_zero _).symm), hdJ2]
  have r13 : RegsPreserved kgLimbClob s t3 := (r1.trans r2 (c := kgLimbClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, r4, m4, v4, u4⟩ := mmCall hm hf2 (by rw [p3]; exact htJ2)
    (by rw [p3, BitVec.add_assoc]; exact ret_align hc.hp4 13) _ (2 ^ 32) (w % 2 ^ 32) (Nat.mod_lt _ hP) le_rfl (small_lt hlo) (fun _ => hlo)
    ⟨(r3 _ (by decide)).trans v2.1, (r3 _ (by decide)).trans v2.2.1, (r3 _ (by decide)).trans v2.2.2⟩ ((r13 _ (by decide)).trans h13)
    (small_regs hlo v3 ((r13 _ (by decide)).trans h15) ((r13 _ (by decide)).trans h16))
  rw [p3, BitVec.add_assoc] at p4
  have r14 : RegsPreserved kgLimbClob s t4 := r13.trans r4 (fun _ h => h) (by decide)
  have e21 : t4.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := by rw [r4 _ (by decide), r3 _ (by decide), t2_21]
  have e18 := (r14 .x18 (by decide)).trans h18
  rw [← (half_math r w).1] at v4
  -- sw x17, 0(x21); addi x21, -8; bgeu x21, x18
  have s5 := symRun_reloc cfSymL3 cfInd3 hc.l3 t4 p4 (by
    simp only [Result.obligs, cfSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e21, BitVec.add_zero]; exact ⟨hAl, hAv0⟩)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j) + 18446744073709551608#64).toNat = 0x4000 + 8 * j - 8 := by
    simp only [wadd, wof]; omega
  refine ⟨_, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymL3.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r14.trans (SymState.regsPreserved (clob := [.x21]) rfl t4 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getMem, cfSymL3.res, memEval, Addr.eval, E.eval, e21, u4, BitVec.add_zero, if_true]
    rw [m4, m3_eq, (half_math r w).2]
    exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo)
  · intro m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne, m4, m3_ne m hm, m2, m1]
    intro kv hkv
    simp only [cfSymL3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, e21, BitVec.add_zero] using hm
  · rintro i rfl
    simp only [SymState.toState_getReg, cfSymL3.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq
    rw [eg, wof]; omega
  · exact v4

/-! ### One digit -/

/-- The low `n` limbs of `X` at `0x4000`. -/
theorem kg_cf_limbs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : KgDivAt image b p)
    (n X : Nat) (hn : n ≤ 20) : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s (108 * (j + 1)) (156 * (j + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 16) ∧ RegsPreserved kgLimbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  -- one turn, with its meaning for `X`
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s 108 156 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 16 else 8) ∧ RegsPreserved kgLimbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA
    rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := kg_cf_limb hm hc _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)
    rw [(limb_math Y).1] at vt
    rw [(limb_math Y).2] at l1
    exact ⟨t, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h21 h18 h13 h15 h16 hA hL
    refine ⟨t, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl
      have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨u, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h
        rw [mu, l1]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

private def cfD1 : List (BitVec 32) := divInitC
private def cfD2 : List (BitVec 32) := divStoreC
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
private theorem cfIndD1 : allPcIndep cfD1 = true := rfl
private theorem cfIndD2 : allPcIndep cfD2 = true := rfl

/-- Registers changed by the digit loop. -/
def kgDigClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: kgLimbClob

/-- One digit. -/
theorem kg_cf_dig {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : KgDivAt image b p)
    (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) (hk : k < N)
    (s : MachineState) (hpc : s.pc = p) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    ∃ t, Steps image s (108 * n + 13) (156 * n + 13) t ∧ t.pc = p + BitVec.ofNat 64 (4 * if k + 1 = N then 21 else 0) ∧ RegsPreserved kgDigClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_reloc cfSymD1 cfIndD1 hc.init s hpc (by simp [Result.obligs, cfSymD1.res, Oblig.all])
  generalize hq1 : cfSymD1.res.pc.eval s + (p - 0x1000#64) = q1 at *
  have r1 : RegsPreserved kgDigClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 8) := hq1.symm.trans (bv_reloc_eq p _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := kg_cf_limbs hm hc n X hn (n - 1) (by omega) t1 p1 (v1.1.trans h9) ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_reloc cfSymD2 cfIndD2 hc.st t2 p2 (by
    simp only [Result.obligs, cfSymD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (cfSymD2.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp only [cfSymD1.res, cfSymD2.res]; omega) (by simp only [cfSymD1.res, cfSymD2.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 16) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega

/-! ### All digits -/

theorem kg_cf_digs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : KgDivAt image b p)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = p → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      ∃ t, Steps image s ((108 * n + 13) * (d + 1)) ((156 * n + 13) * (d + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved kgDigClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * N)] s t := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := kg_cf_dig hm hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using nt
    · rw [show N = k + 1 by omega]; exact mt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := kg_cf_dig hm hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_neg (by omega), show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
      ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [bv_ofNat_toNat_of_lt (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        refine ⟨(hf 0 (by omega)).trans n0, ?_, ?_⟩
        · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1
        · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h
        exact h
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega


end ShrincsGolfCandidate.S2769.Machine.KgField
