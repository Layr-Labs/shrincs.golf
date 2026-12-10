import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2769.Machine.GpRun

set_option maxRecDepth 8000

private def cfA1 : List (BitVec 32) := coefsBodyC.take 4
private def cfA2 : List (BitVec 32) := (coefsBodyC.drop 4).take 1
private def cfA3 : List (BitVec 32) := (coefsBodyC.drop 5).take 24
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRunGP3 { noAlias := true } GP3 cfA3 0x1000#64 30
private theorem cfIndA1 : allPcIndep cfA1 = true := rfl
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl
private theorem cfIndA3 : allPcIndep cfA3 = true := rfl

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved at frame base `F`. -/
def Saved (hasX8 : Bool) (s t : MachineState) (F : Nat) : Prop :=
  ∀ q ∈ cSave hasX8, t.getMem (BitVec.ofNat 64 (F + q.2)) = s.getReg q.1

/-- Saves the registers and computes the number of leaves of the group. -/
theorem cf_save (hasX8 : Bool) {image : Image} {p pB : Word} (hPro : CoefsPro image hasX8 p pB) (hc : CodeAt image pB (coefsBodyC.take 45))
    (s : MachineState) (hpc : s.pc = p) (g H F : Nat) (hg : 4 * g < H) (hH : H ≤ 1024)
    (hF : F = (s.getReg .x2).toNat - 80) (hsp : StackOK s 80)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = pB + BitVec.ofNat 64 (4 * 5) ∧ RegsPreserved [.x2, .x5, .x13, .x29] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved hasX8 s t F ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 80) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hstkF : stk s 80 = (F, F + 80) := by simp only [stk]; rw [← hF]; congr 1; omega
  obtain ⟨t0, k0, hk0, s0, p0, sp0, r0, m0, w0⟩ := hPro s F hpc hspF (by omega) (by omega)
  have m0' : MemEqOutside [stk s 80] s t0 := by rwa [hstkF]
  have e12 : t0.getReg .x12 = BitVec.ofNat 64 g := (r0 .x12 (by decide) (by decide)).trans h12
  have e13 : t0.getReg .x13 = BitVec.ofNat 64 H := (r0 .x13 (by decide) (by decide)).trans h13
  have hcA1 : CodeAt image pB cfA1 := by
    have h := CodeAt.sub hc 0 4 (by decide)
    rw [show (pB + BitVec.ofNat 64 (4 * 0) : Word) = pB from BitVec.add_zero _] at h
    exact h
  have s1 := symRun_reloc cfSymA1 cfIndA1 hcA1 t0 p0 (by
    simp only [Result.obligs, cfSymA1.res, Oblig.all])
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g <<< 2 = BitVec.ofNat 64 (H - 4 * g) := by
    rw [bv_shl_ofNat_eq g 2 (by decide) (by omega), bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA1.res.pc.eval t0 + (pB - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x5, .x13] t0 (cfSymA1.res.st.toState t0 q1) := SymState.regsPreserved rfl t0 _
  have m1 := SymState.memEq_of_nil (st := cfSymA1.res.st) rfl t0 q1
  have v1 : (cfSymA1.res.st.toState t0 q1).getReg .x2 = BitVec.ofNat 64 F ∧
      (cfSymA1.res.st.toState t0 q1).getReg .x13 = BitVec.ofNat 64 (H - 4 * g) ∧
      (cfSymA1.res.st.toState t0 q1).getReg .x5 = 4#64 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← sp0]; exact r1 .x2 (by decide)
    · simp only [SymState.toState_getReg, cfSymA1.res, RegFile.get, E.eval, BinOp.eval, e12, e13]
      rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd]
    · simp only [SymState.toState_getReg, cfSymA1.res, RegFile.get, E.eval]
  have p1 : (cfSymA1.res.st.toState t0 q1).pc = pB + BitVec.ofNat 64 (4 * if H - 4 * g < 4 then 5 else 4) := by
    have e : (BitVec.ofNat 64 (H - 4 * g)).ult 4#64 = decide (H - 4 * g < 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    change q1 = _
    rw [← hq1]
    simp only [cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, e12, e13]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd, e]
    simp only [decide_eq_true_eq]
    have hb : pB - 0x1000#64 = (pB + 0#64) - 0x1000#64 := by rw [BitVec.add_zero]
    split_ifs <;> rw [hb] <;> exact bv_reloc_off pB 0#64 _ _ (by decide)
  generalize cfSymA1.res.st.toState t0 q1 = t1 at *
  have r01 : RegsPreserved [.x2, .x5, .x13, .x29] s t1 := fun r hr => by
    have hr1 : r ≠ .x5 ∧ r ≠ .x13 := by revert hr; cases r <;> decide
    have hr0 : r ≠ .x2 ∧ r ≠ .x29 := by revert hr; cases r <;> decide
    rw [r1 r (by revert hr1; cases r <;> decide), r0 r hr0.1 hr0.2]
  have w1 : Saved hasX8 s t1 F := fun q hq => by rw [m1]; exact w0 q hq
  have mo1 : MemEqOutside [stk s 80] s t1 := fun a ha => (m1 a).trans (m0' a ha)
  by_cases h4 : H - 4 * g < 4
  · rw [if_pos h4] at p1
    exact ⟨t1, k0 + 4, by omega, s0.trans s1, p1, r01, v1.1, by rw [min_eq_right (by omega)]; exact v1.2.1, w1, mo1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub hc 4 1 (by decide)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (pB + BitVec.ofNat 64 (4 * 4) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e2 : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = pB + BitVec.ofNat 64 (4 * 5) := hq2.symm.trans (bv_reloc_off pB _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, k0 + 5, by omega, (s0.trans s1).trans s2, p2, r01.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans (mo1 m hm)⟩
    · rw [min_eq_left (by omega), e2, v1.2.2]
    · intro q hq; rw [m2]; exact w1 q hq

/-- Writes the hash input block and the address of the last coefficient. -/
theorem cf_init {image : Image} {pB : Word} (hc : CodeAt image pB (coefsBodyC.take 45)) (s : MachineState) (hgp : Gp3Ok GP3 s) (hpc : s.pc = pB + BitVec.ofNat 64 (4 * 5)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps image s 24 24 t ∧ t.pc = pB + BitVec.ofNat 64 (4 * 29) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRunGP3_reloc cfSymA3 cfIndA3 (CodeAt.sub hc 5 24 (by decide)) s hpc hgp (by
    simp only [Result.obligs, cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), by lane_acc⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3.res.pc.eval s + (pB + BitVec.ofNat 64 (4 * 5) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off pB _ _ _ (by simp [cfSymA3.res, E.eval])), SymState.regsPreservedGP3 rfl s _ hgp, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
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

theorem Saved.frame {hasX8 : Bool} {s0 s t : MachineState} {rs : List (Nat × Nat)} {F : Nat} (hF : F + 80 ≤ MEMORY_BYTES)
    (h : Saved hasX8 s0 s F) (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ F ∨ F + 72 ≤ r.1) : Saved hasX8 s0 t F := by
  intro q hq
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hq' : q.2 ≤ 64 := by
    cases hasX8
    · simp only [cSave, coefsSave, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [cSave, coefsSave, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hm _ fun r hr' => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    rcases hr r hr' with h1 | h2
    · right; omega
    · left; omega]
  exact h q hq

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h

theorem coefs_run (hasX8 : Bool) {image : Image} {b pB : Word} (hM : CodeAt image b mulmodC) (hc : CoefsCodeAt image b pB)
    (hPro : CoefsPro image hasX8 (b + FIELD_coefs) pB) (hEpi : CoefsEpi image hasX8 pB)
    (s : MachineState) (hgp : Gp3Ok GP3 s) (hpc : s.pc = b + FIELD_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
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
  generalize hF : (s.getReg .x2).toNat - 80 = F
  have hsp1 := hsp.1
  have hsp2 := hsp.2.1
  have hsp3 := hsp.2.2
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 80) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have := (by decide : MEMORY_BYTES < 2 ^ 64); omega; have := (by decide : MEMORY_BYTES < 2 ^ 64); omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save hasX8 hPro hc.s0 s hpc g (htN l) F hg4 hH hF.symm hsp ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init hc.s0 t1 ((r1 _ (by decide)).trans hgp) p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved hasX8 s t2 F := w1.frame (by omega) m2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> left <;> simp only <;> omega)
  have hgp2 : Gp3Ok GP3 t2 := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans hgp)
  have hR := ((cf_prf hc.s0 seed l tree g m 0 (by omega) t2 hgp2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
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
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs hM hc (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 p3 (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved hasX8 s t4 F := (w2.frame (by omega) m3' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> left <;> simp only <;> omega)).frame (by omega) m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> left <;> simp only <;> omega)
    have e2' : t4.getReg .x2 = BitVec.ofNat 64 F := by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]
    obtain ⟨t5, kE, hkE, s5, p5, r5, sp5, v5, m5⟩ := hEpi t4 F p4 e2' (by omega) (by omega)
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨?_, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · interval_cases m <;> omega
    · rw [p5]; exact congrArg (· &&& ~~~1#64) (w4 (.x1, 0) (by cases hasX8 <;> decide))
    · intro r hr
      by_cases h : r ∈ (cSave hasX8).map Prod.fst
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        exact (v5 q hq).trans (w4 q hq)
      · by_cases h2 : r = .x2
        · subst h2; exact sp5.trans hspF.symm
        · have hr5 : r ∉ coefsClob hasX8 := by cases hasX8 <;> revert hr h h2 <;> cases r <;> decide
          have hr4 : r ∉ digClob := by cases hasX8 <;> revert hr h <;> cases r <;> decide
          have hr3 : r ∉ prfClob := by cases hasX8 <;> revert hr h <;> cases r <;> decide
          have hr2 : r ∉ [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] := by cases hasX8 <;> revert hr h <;> cases r <;> decide
          have hr1 : r ∉ [Reg.x2, .x5, .x13, .x29] := by revert hr h2; cases r <;> decide
          rw [r5 r hr5, r4 r hr4, r3 r hr3, r2 r hr2, r1 r hr1]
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
  refine hR2.conseq (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hk1 (Nat.le_refl _))
    (Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.add_le_add_right hm4 1)) (Nat.le_refl _))) (by decide)) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun
