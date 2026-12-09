import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

private def cfA1 : List (BitVec 32) := (CODE_coefs.drop 2).take 4
private def cfA2 : List (BitVec 32) := (CODE_coefs.drop 6).take 1
private def cfA3 : List (BitVec 32) := (CODE_coefs.drop 7).take 25
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
private theorem cfIndA1 : allPcIndep cfA1 = true := rfl
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl
private theorem cfIndA3 : allPcIndep cfA3 = true := rfl

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved below its stack pointer. -/
def Saved (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧ t.getMem (s.getReg .x2 + 18446744073709551544#64) = s.getReg .x8 ∧
  t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧ t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧ t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧ t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23

/-- Saves the registers and computes the number of leaves of the group. -/
theorem cf_save {image : Image} {b p sv : Word} (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (hsv : CodeAt image sv CODE_save) (hsv_eq : sv = b - 0x5d8#64)
    (s : MachineState) (hpc : s.pc = p) (g H : Nat) (hg : 4 * g < H) (hH : H ≤ 1024)
    (hsp : StackOK s 80) (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved [.x2, .x5, .x13, .x29] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved s t ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 80 := ⟨(s.getReg .x2).toNat - 80, by omega⟩
  have hF8 : F % 8 = 0 := by omega
  have hFhi : F + 72 ≤ MEMORY_BYTES := by omega
  have hsp_eq : s.getReg .x2 = BitVec.ofNat 64 (F + 80) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : s.getReg .x2 + signExtend12 0xfb0#12 = BitVec.ofNat 64 F :=
    SgSave.sp_sub 80 0xfb0#12 hsp_eq (by decide) (by decide) (by omega)
  have htgt : p + BitVec.ofNat 64 (4 * 1) + signExtend21 0x1ff96c#21 = sv + BitVec.ofNat 64 (4 * 4) := by
    rw [hp, hsv_eq, BitVec.sub_eq_add_neg]; simp only [BitVec.add_assoc]; congr 1; try decide
  obtain ⟨t0, s0, p0, sp0, r0, sl0, m0⟩ := SgSave.pro_spec_at hsv hc 4 (by decide) 0xfb0#12 0x1ff96c#21
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ htgt s hpc F hsub hF8 hFhi
  have e2_t0 : t0.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 := by
    rw [sp0, ← hsub]; rfl
  have r0_12 : t0.getReg .x12 = BitVec.ofNat 64 g := (r0 .x12 (by decide) (by decide)).trans h12
  have r0_13 : t0.getReg .x13 = BitVec.ofNat 64 H := (r0 .x13 (by decide) (by decide)).trans h13
  have m0_out : MemEqOutside [stk s 80] s t0 := fun a ha => by
    apply m0 a
    intro i hi1 hi2 heq
    have hstk := ha _ (List.mem_singleton_self _)
    simp only [stk, hF] at hstk
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have w0 : Saved s t0 := by
    have hslot : ∀ (k : Nat) (i : Nat), 4 ≤ i → i < 13 → k = 96 - 8 * i →
        t0.getMem (s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 80 + k)) = s.getReg (SgSave.saveReg i) := fun k i hi1 hi2 hk => by
      have ha : s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 80 + k) = BitVec.ofNat 64 (F + (96 - 8 * i)) := by
        rw [hsp_eq, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      rw [ha]; exact sl0 i hi1 hi2
    exact ⟨hslot 0 12 (by decide) (by decide) rfl, hslot 8 11 (by decide) (by decide) rfl,
      hslot 16 10 (by decide) (by decide) rfl, hslot 24 9 (by decide) (by decide) rfl,
      hslot 32 8 (by decide) (by decide) rfl, hslot 40 7 (by decide) (by decide) rfl,
      hslot 48 6 (by decide) (by decide) rfl, hslot 56 5 (by decide) (by decide) rfl,
      hslot 64 4 (by decide) (by decide) rfl⟩
  have s1 := symRun_reloc cfSymA1 cfIndA1 (CodeAt.sub hc 2 4 (by decide)) t0 p0 (by simp [Result.obligs, cfSymA1.res, Oblig.all])
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g <<< 2 = BitVec.ofNat 64 (H - 4 * g) := by
    rw [bv_shl_ofNat_eq g 2 (by decide) (by omega), bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA1.res.pc.eval t0 + (p + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x5, .x13] t0 (cfSymA1.res.st.toState t0 q1) := SymState.regsPreserved rfl t0 _
  have m1 := SymState.memEq_of_nil (st := cfSymA1.res.st) rfl t0 q1
  have v1 : (cfSymA1.res.st.toState t0 q1).getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      (cfSymA1.res.st.toState t0 q1).getReg .x13 = BitVec.ofNat 64 (H - 4 * g) ∧
      (cfSymA1.res.st.toState t0 q1).getReg .x5 = 4#64 := by
    simp only [SymState.toState_getReg, cfSymA1.res, RegFile.get, E.eval, BinOp.eval, r0_12, r0_13]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd]; exact ⟨(r1 .x2 (by decide)).trans e2_t0, rfl, trivial⟩
  have p1 : (cfSymA1.res.st.toState t0 q1).pc = p + BitVec.ofNat 64 (4 * if H - 4 * g < 4 then 7 else 6) := by
    have e : (BitVec.ofNat 64 (H - 4 * g)).ult 4#64 = decide (H - 4 * g < 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    rw [SymState.toState_pc, ← hq1]
    simp only [cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, r0_12, r0_13]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd, e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ rfl
  have rr1 : RegsPreserved [.x2, .x5, .x13, .x29] s (cfSymA1.res.st.toState t0 q1) := fun r hr => by
    have h1 : r ≠ .x5 := by intro e; subst e; exact hr (by decide)
    have h2 : r ≠ .x13 := by intro e; subst e; exact hr (by decide)
    have h3 : r ≠ .x2 := by intro e; subst e; exact hr (by decide)
    have h4 : r ≠ .x29 := by intro e; subst e; exact hr (by decide)
    rw [r1 r (by simp [h1, h2]), r0 r h3 h4]
  generalize cfSymA1.res.st.toState t0 q1 = t1 at *
  have w1 : Saved s t1 := by simpa only [Saved, m1] using w0
  have mo1 : MemEqOutside [stk s 80] s t1 := fun a ha => (m1 a).trans (m0_out a ha)
  by_cases h4 : H - 4 * g < 4
  · rw [if_pos h4] at p1
    exact ⟨t1, 16, by omega, s0.trans s1, p1, rr1, v1.1, by rw [min_eq_right (by omega)]; exact v1.2.1, w1, mo1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub hc 6 1 (by decide)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e2 : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = p + BitVec.ofNat 64 (4 * 7) := hq2.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 17, le_rfl, (s0.trans s1).trans s2, p2, rr1.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans (mo1 m hm)⟩
    · rw [min_eq_left (by omega), e2, v1.2.2]
    · simpa only [Saved, m2] using w1

/-- Writes the hash input block and the address of the last coefficient. -/
theorem cf_init {image : Image} {p : Word} (hc : CodeAt image p CODE_coefs) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 7)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps image s 25 25 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 32) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_reloc cfSymA3 cfIndA3 (CodeAt.sub hc 7 25 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), by lane_acc⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 7) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymA3.res, E.eval])), SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero,
      BitVec.or_comm, BitVec.or_assoc]
  · simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · refine ⟨(read_abs _ s _ _ (v := .reg .x11) rfl).trans h11, (read_abs _ s _ _ (v := .ld (.c 16#64)) rfl).trans hseed.1,
      (read_abs _ s _ _ (v := .ld (.c 24#64)) rfl).trans hseed.2, read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl,
      read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl⟩
  · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 288#64⟩) (ws := cfSymA3.res.st.mem) rfl s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, h14] <;> exact (hA _ (by decide)).symm)
    simp only [Addr.eval, E.eval, BinOp.eval, h13, h14] at h
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6] at h
    rw [SymState.toState_getMem]; exact h
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [cfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h14] <;> lane_ne

/-- Restores the registers and returns. -/
theorem cf_exit {image : Image} {b p rs : Word} (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (hrs : CodeAt image rs CODE_restore) (hrs_eq : rs = b + 0x210#64)
    (s0 s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 63)) (hsp : StackOK s0 80)
    (h2 : s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64) (hS : Saved s0 s) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w23⟩ := hS
  obtain ⟨F, hF⟩ : ∃ F, (s0.getReg .x2).toNat = F + 80 := ⟨(s0.getReg .x2).toNat - 80, by omega⟩
  have hF8 : F % 8 = 0 := by omega
  have hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 80) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsp : s.getReg .x2 = BitVec.ofNat 64 F := by
    rw [h2, hsp0]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hnew : s.getReg .x2 + signExtend12 0x50#12 = BitVec.ofNat 64 (F + 80) := by
    rw [hsp, show signExtend12 0x50#12 = 80#64 from rfl, bv_ofNat_add]
  have htgt : (p + BitVec.ofNat 64 (4 * 63)) + BitVec.ofNat 64 (4 * 1) + signExtend21 0x58#21 = rs + BitVec.ofNat 64 (4 * 4) := by
    rw [hp, hrs_eq]; simp only [BitVec.add_assoc]; congr 1; try decide
  obtain ⟨t, st, tpc, tsp, tr, tsl, tm⟩ := SgSave.epi_spec_at hrs (CodeAt.sub hc 63 2 (by decide)) 4 (by decide) 0x50#12 0x58#21
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ htgt s hpc F (F + 80) hsp hnew hF8 (by omega)
  have sl' : ∀ (i : Nat) (k : Nat), 4 ≤ i → i < 13 → k = 96 - 8 * i →
      t.getReg (SgSave.saveReg i) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 (18446744073709551536 + k)) := fun i k hi1 hi2 hk => by
    rw [tsl i hi1 hi2, hsp0]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have gx1 : t.getReg .x1 = s0.getReg .x1 := (sl' 12 0 (by decide) (by decide) rfl).trans w1
  have gx8 : t.getReg .x8 = s0.getReg .x8 := (sl' 11 8 (by decide) (by decide) rfl).trans w8
  have gx9 : t.getReg .x9 = s0.getReg .x9 := (sl' 10 16 (by decide) (by decide) rfl).trans w9
  have gx18 : t.getReg .x18 = s0.getReg .x18 := (sl' 9 24 (by decide) (by decide) rfl).trans w18
  have gx19 : t.getReg .x19 = s0.getReg .x19 := (sl' 8 32 (by decide) (by decide) rfl).trans w19
  have gx20 : t.getReg .x20 = s0.getReg .x20 := (sl' 7 40 (by decide) (by decide) rfl).trans w20
  have gx21 : t.getReg .x21 = s0.getReg .x21 := (sl' 6 48 (by decide) (by decide) rfl).trans w21
  have gx22 : t.getReg .x22 = s0.getReg .x22 := (sl' 5 56 (by decide) (by decide) rfl).trans w22
  have gx23 : t.getReg .x23 = s0.getReg .x23 := (sl' 4 64 (by decide) (by decide) rfl).trans w23
  refine ⟨t, st, ?_, ?_, ?_, tm⟩
  · rw [tpc, show BitVec.ofNat 64 F = s0.getReg .x2 + 18446744073709551536#64 from by rw [hsp0]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega, w1]
  · intro r hr
    apply tr r (by intro e; subst e; exact hr (by decide)) (by intro e; subst e; exact hr (by decide))
    intro i hi1 hi2 e
    interval_cases i <;> simp [SgSave.saveReg] at e <;> subst e <;> exact hr (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [gx1, tsp.trans hsp0.symm, gx8, gx9, gx18, gx19, gx20, gx21, gx22, gx23]

theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (hsp : StackOK s0 80) (h : Saved s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have key : ∀ k : Nat, 18446744073709551536 ≤ k → k < 18446744073709551616 → t.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hm _ fun r hr' => by have := hr r hr'; simp only [wadd, wof]; omega
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w23⟩ := h
  exact ⟨(key _ (by decide) (by decide)).trans w1, (key _ (by decide) (by decide)).trans w8, (key _ (by decide) (by decide)).trans w9, (key _ (by decide) (by decide)).trans w18,
    (key _ (by decide) (by decide)).trans w19, (key _ (by decide) (by decide)).trans w20, (key _ (by decide) (by decide)).trans w21,
    (key _ (by decide) (by decide)).trans w22, (key _ (by decide) (by decide)).trans w23⟩

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h

theorem coefs_run {image : Image} {b p sv rs : Word} (hM : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (hsv : CodeAt image sv CODE_save) (hrs : CodeAt image rs CODE_restore) (hsv_eq : sv = b - 0x5d8#64) (hrs_eq : rs = b + 0x210#64)
    (s : MachineState) (hpc : s.pc = p) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hsp : StackOK s 80) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun image s (coefsM seed l tree g) 32000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 32000 5) := by
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x40a0 ≤ dst.toNat ∧ dst.toNat + 296 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 4 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 4 := by unfold grpLeaves; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save hc hp hsv hsv_eq s hpc g (htN l) hg4 hH hsp ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init hc t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved s t2 := w1.frame hsp m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR := ((cf_prf hc seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
    (M := 30000) (Q := fun t cs c => Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 31000 ∧ c.blocks ≤ 5) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, g9, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h
      rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs hM hc hp (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 p3 (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved s t4 := (w2.frame hsp m3' (by simp)).frame hsp m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit hc hp hrs hrs_eq s t4 p4 hsp (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · interval_cases m <;> decide
    · intro r hr
      by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact v5 r h
      · have h5' : r ∉ [Reg.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] := by revert hr h; cases r <;> decide
        rw [r5 r h5', r4 r, r3 r, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      simp only at h1 h2 h3
      rw [m5, m4 a, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rw [hr]; exact h4
      all_goals rcases hr with rfl | rfl <;> simp only <;> omega
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD (2 * m + 1) _ i hi, Nat.zero_add, ← bv_ofNat_add, hA'] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4, m3', fL]
        · rfl
        all_goals
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, add_nat (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add]; interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] <;> omega
    · simp only [ExecCost.add]; omega)
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  refine hR2.conseq (by omega) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun
