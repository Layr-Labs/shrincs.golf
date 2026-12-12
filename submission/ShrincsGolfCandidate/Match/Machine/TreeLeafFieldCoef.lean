import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! # Lane F, part 4: prologue, epilogue, hybrid long-division, and the whole of `coefs` (cold VM) -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def cfA1 : List (BitVec 32) := (coefsC.drop 2).take 4
private def cfA2 : List (BitVec 32) := (coefsC.drop 6).take 1
private def cfA3 : List (BitVec 32) := (coefsC.drop 7).take 24
private def cfE : List (BitVec 32) := (coefsC.drop 56).take 2
private def cfR : List (BitVec 32) := (CODE_restore.drop 6).take 8
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
shrincs_block cfSymE := symRun {} cfE 0x1000#64 10
shrincs_block cfSymR := symRun {} cfR 0x1000#64 20
private theorem cfIndA1 : allPcIndep cfA1 = true := rfl
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl
private theorem cfIndA3 : allPcIndep cfA3 = true := rfl
private theorem cfIndR : allPcIndep cfR = true := rfl

/-- Helper for calling a pure (zero-oracle) native function from cold VM. -/
theorem hyb_of_native_steps {s : MachineState} {k_nat cyc_nat : Nat}
    {P : MachineState → Unit → ExecCost → Prop}
    (hnat : s.pc.toNat < SG_PC_COLD_BASE.toNat)
    (hrun : ∀ (h_nat : MachineState),
      h_nat.pc = s.pc →
      h_nat.getReg .x1 = PC_SG_VM_NATIVE_RET →
      h_nat.getReg .x2 = s.getReg .x2 →
      h_nat.getReg .x3 = s.getReg .x3 →
      h_nat.getReg .x4 = s.getReg .x4 →
      (∀ r ∈ nativeInRegs, h_nat.getReg r = s.getReg r) →
      (∀ a : Word, SafeWord a → h_nat.getMem a = s.getMem a) →
      ∃ t_nat k cyc, k ≤ k_nat ∧ cyc ≤ cyc_nat ∧ Steps hybridSignImage h_nat k cyc t_nat ∧
        t_nat.pc = PC_SG_VM_NATIVE_RET ∧
        RegsPreserved callerClob h_nat t_nat ∧
        (∀ a : Word, ¬SafeWord a → t_nat.getMem a = h_nat.getMem a) ∧
        P (guestAfterNative s t_nat) () ⟨k + 24, cyc + 24, 0, 0⟩) :
    HybridSimRun s (pure ()) (k_nat + 24) P := by
  refine HybridSimRun.of_native hnat fun h_nat hpc h1 h2 h3 h4 hin hmem => ?_
  obtain ⟨t_nat, k, cyc, hk, hcyc, hst, hp, hreg, hvm, hP⟩ := hrun h_nat hpc h1 h2 h3 h4 hin hmem
  exact (SimRun.of_steps hst).conseq hk fun _ _ _ ⟨ht, hc⟩ _ => by
    subst ht; subst hc; exact ⟨hp, hreg, hvm, hP⟩

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved at `[F, F + 56)`. -/
def Saved (F : Nat) (s t : MachineState) : Prop :=
  t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x8 ∧
  t.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x9 ∧ t.getMem (BitVec.ofNat 64 (F + 24)) = s.getReg .x18 ∧
  t.getMem (BitVec.ofNat 64 (F + 32)) = s.getReg .x19 ∧ t.getMem (BitVec.ofNat 64 (F + 40)) = s.getReg .x20 ∧
  t.getMem (BitVec.ofNat 64 (F + 48)) = s.getReg .x21

/-- Saves the registers via cold `SgSave` and computes the number of leaves of the group. -/
theorem cf_save (s : MachineState) (hpc : s.pc = SG_PC_coefs) (F g H : Nat) (hg : 4 * g < H) (hH : H ≤ 1024)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 15 ∧ SafeSteps coldSignImage s k k t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved [.x2, .x5, .x13, .x29] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved F s t ∧ MemEqOutside [(F, F + 64)] s t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t0, s0, p0, e2, r0, sl0, ou0⟩ := SgSave.pro_spec_safe_at (codeAt_cold codeAt_SG_C_save)
    (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 0 2 (by decide +kernel)) 6 (by decide)
    0xfc0#12 0x10a8#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 64 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
    (fun k hk => by dsimp only [SafeWord, VM_LO, VM_HI] at hFlo ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have m0 : MemEqOutside [(F, F + 64)] s t0 := SgSave.save_out (F := F) (j := 6) (by omega) ou0 64 (by decide)
  have w0 : Saved F s t0 :=
    ⟨by have h := SgSave.slot_at sl0 12 0 (by decide) (by decide) rfl; rw [Nat.add_zero] at h; exact h,
     SgSave.slot_at sl0 11 8 (by decide) (by decide) rfl,
     SgSave.slot_at sl0 10 16 (by decide) (by decide) rfl,
     SgSave.slot_at sl0 9 24 (by decide) (by decide) rfl,
     SgSave.slot_at sl0 8 32 (by decide) (by decide) rfl,
     SgSave.slot_at sl0 7 40 (by decide) (by decide) rfl,
     SgSave.slot_at sl0 6 48 (by decide) (by decide) rfl⟩
  have t0_12 : t0.getReg .x12 = BitVec.ofNat 64 g := (r0 .x12 (by decide) (by decide)).trans h12
  have t0_13 : t0.getReg .x13 = BitVec.ofNat 64 H := (r0 .x13 (by decide) (by decide)).trans h13
  have s1 := symRun_safe_reloc cfSymA1 cfIndA1 (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 2 4 (by decide +kernel)) t0 (p0.trans (by decide))
    (by simp [Result.obligsSafe, cfSymA1.res, Oblig.allSafe])
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g <<< 2 = BitVec.ofNat 64 (H - 4 * g) := by
    rw [bv_shl_ofNat_eq g 2 (by decide) (by omega), bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA1.res.pc.eval t0 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x5, .x13] t0 (cfSymA1.res.st.toState t0 q1) := SymState.regsPreserved rfl t0 _
  have m1 := SymState.memEq_of_nil (st := cfSymA1.res.st) rfl t0 q1
  have v1 : (cfSymA1.res.st.toState t0 q1).getReg .x13 = BitVec.ofNat 64 (H - 4 * g) ∧
      (cfSymA1.res.st.toState t0 q1).getReg .x5 = 4#64 := by
    rw [← hd, ← t0_12, ← t0_13]; exact ⟨rfl, rfl⟩
  have p1 : (cfSymA1.res.st.toState t0 q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if H - 4 * g < 4 then 7 else 6) := by
    have e : (BitVec.ofNat 64 (H - 4 * g)).ult 4#64 = decide (H - 4 * g < 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    rw [SymState.toState_pc, ← hq1]
    simp only [cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, t0_12, t0_13]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd, e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
  generalize cfSymA1.res.st.toState t0 q1 = t1 at *
  have w1 : Saved F s t1 := by simpa only [Saved, m1] using w0
  have r01 : RegsPreserved [.x2, .x5, .x13, .x29] s t1 := fun r hr => by
    rw [r1 r (by revert hr; cases r <;> decide), r0 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)]
  by_cases h4 : H - 4 * g < 4
  · rw [if_pos h4] at p1
    exact ⟨t1, 10 + 4, by omega, s0.trans s1, p1, r01, (r1 .x2 (by decide)).trans e2, by rw [min_eq_right (by omega)]; exact v1.1, w1, fun a ha => (m1 a).trans (m0 a ha)⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_safe_reloc cfSymA2 cfIndA2 (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 6 1 (by decide +kernel)) t1 p1
      (by simp [Result.obligsSafe, cfSymA2.res, Oblig.allSafe])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e13' : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) := hq2.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 10 + 4 + 1, le_rfl, (s0.trans s1).trans s2, p2, r01.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans ((r1 .x2 (by decide)).trans e2), ?_, ?_, fun m hm => (m2 m).trans ((m1 m).trans (m0 m hm))⟩
    · rw [min_eq_left (by omega), e13', v1.2]
    · simpa only [Saved, m2] using w1

/-- Writes the hash input block (via `x3 = 0x1000`) and the address of the last coefficient (cold VM). -/
theorem cf_init (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, SafeSteps coldSignImage s 24 24 t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hVL : 0x200000 ≤ VM_LO := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_safe_reloc cfSymA3 cfIndA3 (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 7 24 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, cfSymA3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp, h14]
    repeat (first | refine ⟨?_, ?_⟩ | decide | exact hA _ (by decide) |
      (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof]; omega))))
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 7) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA3.res, E.eval])), SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, hgp, rfl, hgp⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero,
      BitVec.or_comm, BitVec.or_assoc]
  · simp only [SymState.toState_getReg, cfSymA3.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · have rd3 : ∀ (off : Word) (v : E), readMem { noAlias := true } ⟨some (.reg .x3), off⟩ cfSymA3.res.st.mem = some (v, []) →
        (cfSymA3.res.st.toState s q1).getMem (0x1000#64 + off) = v.eval s := fun off v hr => by
      rw [← hgp, SymState.toState_getMem]; exact readMem_sound hr s (by simp)
    exact ⟨(rd3 8#64 (.reg .x11) rfl).trans h11, (rd3 16#64 (.ld (.c 16#64)) rfl).trans hseed.1,
      (rd3 24#64 (.ld (.c 24#64)) rfl).trans hseed.2, rd3 32#64 (.c 0#64) rfl, rd3 40#64 (.c 0#64) rfl,
      rd3 48#64 (.c 0#64) rfl, rd3 56#64 (.c 0#64) rfl⟩
  · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 288#64⟩) (ws := cfSymA3.res.st.mem) rfl s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, hgp, h14] <;> exact (hA _ (by decide)).symm)
    simp only [Addr.eval, E.eval, BinOp.eval, h13, h14] at h
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6] at h
    rw [SymState.toState_getMem]; exact h
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [cfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp, h14] <;> lane_ne

/-- Restores the registers via cold `restore + 24` and returns. -/
theorem cf_exit (F : Nat) (s0 s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 56))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hS : Saved F s0 s) :
    ∃ t, SafeSteps coldSignImage s 11 11 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨w1, w8, w9, w18, w19, w20, w21⟩ := hS
  have s1 := symRun_safe_reloc cfSymE rfl (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 56 2 (by decide +kernel)) s hpc (by trivial)
  set u := cfSymE.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans h2
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 64) := by
    rw [hu, SymState.toState_getReg]; dsimp only [cfSymE.res, RegFile.get, E.eval, BinOp.eval]; rw [h2]; exact bv_ofNat_add F 64
  have up : u.pc = SG_PC_C_restore + BitVec.ofNat 64 (4 * 6) := by rw [hu, SymState.toState_pc]; dsimp only [cfSymE.res, E.eval]; rfl
  have s2 := symRun_safe_reloc cfSymR cfIndR (CodeAt.sub (codeAt_cold codeAt_SG_C_restore) 6 8 (by decide)) u up (by
    simp only [Result.obligsSafe, cfSymR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2]
    oblwSafe)
  set v := cfSymR.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] u v := SymState.regsPreserved rfl u _
  have vm : ∀ m, v.getMem m = u.getMem m := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_C_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [cfSymR.res, E.eval])
  have s3 := SafeSteps.of_ret (codeAt_cold codeAt_SG_C_restore) 14 rfl v vp
  have v1 : ∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], v.getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hv, SymState.toState_getReg, cfSymR.res, RegFile.get, E.eval, BinOp.eval, u2, u5, um, bv_ofNat_add, hsp0, w1, w8, w9, w18, w19, w20, w21]
  clear_value v u
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, fun r hr => ?_, fun r hr => MachineState.getReg_setPC.trans (v1 r hr), fun m => (vm m).trans (um m)⟩
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [v1 _ (by simp)]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]

theorem Saved.frame {F : Nat} {s0 s t : MachineState} {rs : List (Nat × Nat)} (hFlo : 0x200000 ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (h : Saved F s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved F s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have key : ∀ k : Nat, k < 64 → t.getMem (BitVec.ofNat 64 (F + k)) = s.getMem (BitVec.ofNat 64 (F + k)) :=
    fun k hk => hm _ fun r hr' => by have := hr r hr'; simp only [wof]; omega
  obtain ⟨w1, w8, w9, w18, w19, w20, w21⟩ := h
  exact ⟨(key 0 (by decide)).trans w1, (key 8 (by decide)).trans w8, (key 16 (by decide)).trans w9, (key 24 (by decide)).trans w18,
    (key 32 (by decide)).trans w19, (key 40 (by decide)).trans w20, (key 48 (by decide)).trans w21⟩

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h

theorem divAt_SG : DivAt coldSignImage SG_PC_mulmod (SG_PC_coefs + BitVec.ofNat 64 (4 * 38)) :=
  ⟨by decide,
   CodeAt.sub (codeAt_cold codeAt_SG_coefs) 38 8 (by decide +kernel),
   by have h := CodeAt.sub (codeAt_cold codeAt_SG_coefs) 46 1 (by decide +kernel); exact h,
   ⟨0x995ff0ef#32, _, by have h := CodeAt.sub (codeAt_cold codeAt_SG_coefs) 47 1 (by decide +kernel); exact h, rfl, by decide⟩,
   by have h := CodeAt.sub (codeAt_cold codeAt_SG_coefs) 48 3 (by decide +kernel); exact h,
   by have h := CodeAt.sub (codeAt_cold codeAt_SG_coefs) 51 5 (by decide +kernel); exact h⟩

/-! ### Hybrid long-division (`coldSignImage` calling native `mulmod`) -/

theorem mmCall_hyb {p : Word} (hc : CallAt coldSignImage p SG_PC_mulmod)
    (s : MachineState) (hpc : s.pc = p) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    HybridSimRun s (pure ()) 102 (fun t _ cost =>
      t.pc = p + 4#64 ∧ RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      cost = ⟨102, 126, 0, 0⟩) := by
  obtain ⟨u, hu, upc, ura, ur, um⟩ := safeCall_step hc s hpc
  have k : ∀ r ≠ Reg.x1, u.getReg r = s.getReg r := fun r hr => ur r (by simpa using hr)
  refine HybridSimRun.steps_run hu (m := 50 + 24) (hyb_of_native_steps (k_nat := 50) (cyc_nat := 74)
    (upc ▸ (by decide : SG_PC_mulmod.toNat < SG_PC_COLD_BASE.toNat)) fun h_nat hp_n h1_n _ _ _ hin_n hmem_n => ?_) (by omega)
  obtain ⟨t_nat, hst, ⟨hp_t, hr_t, hm_t⟩, hnr, h17⟩ := mulmod_spec codeAt_HYB_mulmod h_nat (hp_n.trans upc) acc x c hacc hx hcP hcx
    ⟨(hin_n .x10 (by decide)).trans ((k .x10 (by decide)).trans ha.1),
     (hin_n .x11 (by decide)).trans ((k .x11 (by decide)).trans ha.2.1),
     (hin_n .x12 (by decide)).trans ((k .x12 (by decide)).trans ha.2.2)⟩
    ((hin_n .x13 (by decide)).trans ((k .x13 (by decide)).trans h13))
    ⟨(hin_n .x14 (by decide)).trans ((k .x14 (by decide)).trans hcr.1),
     (hin_n .x15 (by decide)).trans ((k .x15 (by decide)).trans hcr.2.1),
     (hin_n .x16 (by decide)).trans ((k .x16 (by decide)).trans hcr.2.2)⟩
  have hret_pc : t_nat.pc = PC_SG_VM_NATIVE_RET := by
    rw [hp_t, h1_n]; decide
  refine ⟨t_nat, 50, 74, le_rfl, le_rfl, hst, hret_pc, hr_t.mono (by decide), fun a _ => hm_t a (by simp),
    ura, ur.trans (guestAfterNative_regsPreserved u t_nat mulmodClob (by decide)) (by decide) (by decide),
    fun a => (guestAfterNative_memEqOutside u h_nat t_nat [] hmem_n hm_t a (by simp)).trans (um a),
    ⟨(guestAfterNative_getReg_out u t_nat (by decide)).trans hnr.1,
     (guestAfterNative_getReg_out u t_nat (by decide)).trans hnr.2.1,
     (guestAfterNative_getReg_out u t_nat (by decide)).trans hnr.2.2⟩,
    (guestAfterNative_getReg_out u t_nat (by decide)).trans h17, rfl⟩

/-- One 32-bit half-limb turn in hybrid cold VM (`214` host steps, `238` host cycles). -/
private theorem cf_half_hyb {p : Word} (hc : DivBody coldSignImage SG_PC_mulmod p)
    (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 20) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    HybridSimRun s (pure ()) 214 (fun t _ cost =>
      t.pc = p + BitVec.ofNat 64 (4 * if j = 0 ∧ hi = 0 then 13 else 8) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F) ∧
      cost = ⟨214, 238, 0, 0⟩) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : safeAccessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    safeAccessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo j hj
    · simpa using alignToDword_hi j hj
  -- 1. lwu x14, 0(x21)
  have hfL : fetch coldSignImage s = some (.base (.LWU .x14 .x21 0#12)) := by
    rw [CodeAt.fetch_at hc.l1 0 0x000ae703#32 rfl s (hpc.trans (BitVec.add_zero _).symm), decode_lwu_x14_x21]
  have s1 := step_lwu_x14_safe hfL (by rw [h21]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = p + BitVec.ofNat 64 (4 * 9) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h21]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 2. jal x1, mulmod (native escape)
  have hcall := mmCall_hyb hc.c1 t1 p1 r (2 ^ 32) c hr le_rfl (small_lt hc32) (fun _ => hc32)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13)
    (small_regs hc32 v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  refine HybridSimRun.steps_run s1 (m := 102 + 28 * 3) (hcall.then_steps_var (M := 3) ?_) (by omega)
  rintro t2 _ c2 ⟨p2, r2, m2, v2, u2, rfl⟩ -
  have r12 : RegsPreserved limbClob s t2 := r1.trans r2 (by decide) (by decide)
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * 10) := by rw [p2, BitVec.add_assoc]; rfl
  -- 3. sw x17, 0(x21)
  have hfS : fetch coldSignImage t2 = some (.base (.SW .x21 .x17 0#12)) := by
    rw [CodeAt.fetch_at hc.l2 0 0x011aa023#32 rfl t2 (p2'.trans (BitVec.add_zero _).symm), decode_sw_x21_x17]
  have s3 := step_sw_x17_safe hfS (by rw [t2_21]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x21) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = p + BitVec.ofNat 64 (4 * 11) := by change t2.pc + 4#64 = _; rw [p2', BitVec.add_assoc]; rfl
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => by rw [ht3, MachineState.getReg_setPC, getReg_setWord32]
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2, m1]
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2, m1]
  -- 4. addi x21, x21, -4; bgeu x21, x18, -16
  have hDecBr : CodeAt coldSignImage (p + BitVec.ofNat 64 (4 * 11)) cfDecBr := by
    have h := CodeAt.sub hc.l2 1 2 (by decide)
    rw [BitVec.add_assoc] at h
    exact h
  have s4 := symRun_safe_reloc cfSymDecBr cfIndDecBr hDecBr t3 p3 (by simp [Result.obligsSafe, cfSymDecBr.res, Oblig.allSafe])
  have e21 : t3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x21).trans t2_21
  have e18 : t3.getReg .x18 = 0x4000#64 := (r3 .x18).trans ((r12 .x18 (by decide)).trans h18)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨3, 3, _, le_rfl, (s3.trans s4).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [SymState.toState_pc, cfSymDecBr.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · exact (r12.trans (show RegsPreserved [] t2 t3 from fun r _ => r3 r) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x21]) rfl t3 _) (fun _ h => h) (by decide)
  · rw [SymState.memEq_of_nil rfl t3 _]; exact m3_eq
  · intro m hm; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_ne m hm
  · intro h1; subst h1
    simp only [SymState.toState_getReg, cfSymDecBr.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · intro i h0 hji; subst h0; subst hji
    simp only [SymState.toState_getReg, cfSymDecBr.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [SymState.toState_getReg, cfSymDecBr.res, RegFile.get, E.eval, r3]
    · exact v2.1
    · exact v2.2.1
    · exact v2.2.2

theorem cf_limb_hyb {p : Word} (hc : DivBody coldSignImage SG_PC_mulmod p)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 20) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    HybridSimRun s (pure ()) 428 (fun t _ cost =>
      t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 13 else 8) ∧ RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) ∧
      cost = ⟨428, 476, 0, 0⟩) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hAl1 := alignToDword_hi j hj
  have hval1 : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 1 = 0x4000 + 8 * j + 4 by omega, MachineState.getWord32, hAl1.1, hAl1.2, hn]
    exact lwu4_ofNat hw
  have h1 := cf_half_hyb hc r (w / 2 ^ 32) j 1 hr hhi hj (by omega) s hpc h21 h18 h13 h15 h16 hA hval1
  rw [show (pure () : OracleComp HashSpec Unit) = pure () >>= fun _ => pure () from (pure_bind () _).symm]
  refine h1.bind_flat (m₂ := 214) fun u _ c1 h1' _ => ?_
  obtain ⟨pu, ru, mu_eq, mu_ne, u21, -, vu, rfl⟩ := h1'
  rw [if_neg (by omega)] at pu
  have hAl0 := alignToDword_lo j hj
  have hval0 : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 0 = 0x4000 + 8 * j by omega, MachineState.getWord32, hAl0.1, hAl0.2, mu_eq, hn]
    exact lwu0_replace_hi
  refine (cf_half_hyb hc _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by omega) u pu
    (by simpa using u21 rfl) ((ru .x18 (by decide)).trans h18) ((ru .x13 (by decide)).trans h13)
    ((ru .x15 (by decide)).trans h15) ((ru .x16 (by decide)).trans h16) vu hval0).conseq le_rfl ?_
  rintro t _ c2 ⟨pt, rt, mt_eq, mt_ne, -, t21, vt, rfl⟩ _
  rw [← (half_math r w).1] at vt
  refine ⟨by simpa using pt, ru.trans rt (fun _ h => h) (fun _ h => h), ?_, fun m hm => (mt_ne m hm).trans (mu_ne m hm),
    fun i hi => t21 i rfl hi, vt, rfl⟩
  rw [mt_eq, mu_eq, hn, (half_math r w).2]
  exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo)

theorem cf_limbs_hyb {p : Word} (hc : DivBody coldSignImage SG_PC_mulmod p)
    (n X : Nat) (hn : n ≤ 20) : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      HybridSimRun s (pure ()) (428 * (j + 1)) (fun t _ cost =>
        t.pc = p + BitVec.ofNat 64 (4 * 13) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) ∧
        cost = ⟨428 * (j + 1), 476 * (j + 1), 0, 0⟩) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      HybridSimRun s (pure ()) 428 (fun t _ cost =>
        t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 13 else 8) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) ∧ cost = ⟨428, 476, 0, 0⟩) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA; rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    refine (cf_limb_hyb hc _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)).conseq le_rfl ?_
    rintro t _ c ⟨pt, rt, l1, l2, e, vt, rfl⟩ _
    rw [(limb_math Y).1] at vt; rw [(limb_math Y).2] at l1
    exact ⟨pt, rt, l1, l2, e, vt, rfl⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    refine (key 0 hj s hpc h21 h18 h13 h15 h16 hA hL).conseq (by omega) ?_
    rintro t _ c ⟨pt, rt, l1, l2, -, vt, rfl⟩ _
    refine ⟨pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt, rfl⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl; have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    have h1 := key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL
    rw [show (pure () : OracleComp HashSpec Unit) = pure () >>= fun _ => pure () from (pure_bind () _).symm]
    refine (h1.bind_flat (m₂ := 428 * (j + 1)) fun t _ c1 h1' _ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨pt, rt, l1, l2, e, vt, rfl⟩ := h1'
    refine (ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))).conseq le_rfl ?_
    rintro u _ c2 ⟨pu, ru, lu, mu, vu, rfl⟩ _
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu, ?_⟩
    · by_cases h : i = j + 1
      · subst h; rw [mu, l1]; intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega
    · simp only [ExecCost.add, ExecCost.mk.injEq]; exact ⟨by ring, by ring, trivial, trivial⟩

theorem cf_dig_hyb {p : Word} (hc : DivAt coldSignImage SG_PC_mulmod p)
    (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) (hk : k < N)
    (s : MachineState) (hpc : s.pc = p) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    HybridSimRun s (pure ()) (428 * n + 364) (fun t _ cost =>
      t.pc = p + BitVec.ofNat 64 (4 * if k + 1 = N then 18 else 0) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * (k + 1))] s t ∧
      cost = ⟨428 * n + 364, 476 * n + 364, 0, 0⟩) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_safe_reloc cfSymD1 cfIndD1 hc.init s hpc (by simp [Result.obligsSafe, cfSymD1.res, Oblig.allSafe])
  generalize hq1 : cfSymD1.res.pc.eval s + (p - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 + 4#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 8) := hq1.symm.trans (bv_reloc_eq p _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  have t1_21 : t1.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4) := by
    rw [v1.1, h9, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have h2 := cf_limbs_hyb hc.toBody n X hn (n - 1) (by omega) t1 p1 t1_21 ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at h2
  refine HybridSimRun.steps_run s1 (m := 428 * n + 28 * 5) (h2.then_steps_var (M := 5) ?_) (by simp [cfSymD1.res]; omega)
  rintro t2 _ c2 ⟨p2, r2, l2, m2, v2, rfl⟩ -
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_safe_reloc cfSymD2 cfIndD2 hc.st t2 p2 (by
    simp only [Result.obligsSafe, cfSymD2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega)))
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
  refine ⟨5, 5, _, le_rfl, s3.of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj; rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 13) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2' := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2'
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2'; omega
  · simp only [ExecCost.add, ExecCost.mk.injEq, cfSymD1.res]; exact ⟨by omega, by omega, trivial, trivial⟩

theorem cf_digs_hyb {p : Word} (hc : DivAt coldSignImage SG_PC_mulmod p)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = p → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      HybridSimRun s (pure ()) ((428 * n + 364) * (d + 1)) (fun t _ cost =>
        t.pc = p + BitVec.ofNat 64 (4 * 18) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * N)] s t ∧
        cost = ⟨(428 * n + 364) * (d + 1), (476 * n + 364) * (d + 1), 0, 0⟩) := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    refine (cf_dig_hyb hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL).conseq (by omega) ?_
    rintro t _ c ⟨pt, rt, -, -, nt, mt, rfl⟩ _
    rw [if_pos (by omega)] at pt
    refine ⟨pt, rt, fun i hi => ?_, by rw [show N = k + 1 by omega]; exact mt, by simp⟩
    obtain rfl : i = 0 := by omega
    simpa using nt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    have h1 := cf_dig_hyb hc n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [show (pure () : OracleComp HashSpec Unit) = pure () >>= fun _ => pure () from (pure_bind () _).symm]
    refine (h1.bind_flat (m₂ := (428 * n + 364) * (d + 1)) fun t _ c1 h1' _ => ?_).conseq (Nat.le_of_eq (by ring)) (fun _ _ _ h _ => h)
    obtain ⟨pt, rt, et, lt, nt, mt, rfl⟩ := h1'
    rw [if_neg (by omega), show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at pt
    refine (ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
      ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt).conseq le_rfl ?_
    rintro u _ c2 ⟨pu, ru, nu, mu, rfl⟩ _
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, ?_⟩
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
    · have h1' := hm _ (List.mem_cons_self ..)
      have h2' := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1' h2'
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, ExecCost.mk.injEq]; exact ⟨by ring, by ring, trivial, trivial⟩

theorem coefs_run {image : Image} {b : Word} (hF : FieldAt image b)
    (s : MachineState) (hpc : s.pc = b + FIELD_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hsp : StackOK s 80) (hsp_vm : VM_HI + 80 ≤ (s.getReg .x2).toNat) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    HybridSimRun s (coefsM seed l tree g) 87000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 96000 5) := by
  obtain ⟨rfl, rfl⟩ := hF.isSG
  have hH : htN l ≤ 1024 := (by decide : ∀ l < 4, htN l ≤ 1024) l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x40a0 ≤ dst.toNat ∧ dst.toNat + 296 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 4 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 4 := by unfold grpLeaves; omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 64 := ⟨(s.getReg .x2).toNat - 64, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 64) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hFlo_vm : VM_HI ≤ F := by omega
  have hFlo_20 : 0x200000 ≤ F := by dsimp only [VM_HI] at hFlo_vm; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save s (hpc.trans (by decide)) F g (htN l) hg4 hH (by omega) hFlo_vm (by omega) hspF ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2
    ((r1 .x3 (by decide)).trans hgp) hseed1 ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved F s t2 := w1.frame hFlo_20 (by omega) m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hprf := HybridSimRun.of_safeSimRun (cf_prf_safe (CodeAt.sub (codeAt_cold codeAt_SG_coefs) 31 7 (by decide +kernel)) seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB)
  have hbody : HybridSimRun t2 ((fun as => coefsOf (2 * m + 1) (joinAns as)) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (m + 1) 0)
      (28 * (7 * (m + 1)) + ((428 * (4 * (m + 1)) + 364) * (2 * m + 1) + 28 * 11))
      (fun t cs c =>
        Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
        CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧
        c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 94800 ∧ c.blocks ≤ 5) := by
    rw [map_eq_bind_pure_comp]
    refine hprf.bind_flat (m₂ := (428 * (4 * (m + 1)) + 364) * (2 * m + 1) + 28 * 11) ?_
    rintro t3 as c3 ⟨c3', ⟨p3, r3, g9, hlen, hw, m3, rfl⟩, -, hc3_st, hc3_cy, hc3_bl, -⟩ -
    have hL : Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h; rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    have hdigs := cf_digs_hyb divAt_SG (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 (p3.trans (by decide)) (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have hfin := hdigs.map (fun _ => coefsOf (2 * m + 1) (joinAns as))
    simp only [map_pure] at hfin
    refine hfin.then_steps_var (M := 11) ?_
    rintro t4 cs c4 ⟨_, ⟨p4, r4, n4, m4, rfl⟩, rfl⟩ -
    have w4 : Saved F s t4 := (w2.frame hFlo_20 (by omega) m3' (by simp)).frame hFlo_20 (by omega) m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit F s t4 (p4.trans (by decide)) (by omega) hFlo_vm (by omega) hspF (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    refine ⟨11, 11, t5, le_rfl, s5, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · intro r hr
      by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21]
      · exact v5 r h
      · rw [r5 r (by revert hr h; cases r <;> decide), r4 r (by revert hr h; cases r <;> decide), r3 r (by revert hr h; cases r <;> decide),
            r2 r (by revert hr h; cases r <;> decide), r1 r (by revert hr h; cases r <;> decide)]
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      simp only [stk] at h1 h2 h3 h4
      rw [m5, m4 a, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rw [hr]; simp only; omega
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
    · dsimp only at hc3_cy hc3_bl
      simp only [ExecCost.add] at hc3_cy ⊢
      interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] at hc3_cy ⊢ <;> omega
    · dsimp only at hc3_bl
      simp only [ExecCost.add]; omega
  rw [map_eq_bind_pure_comp] at hbody
  refine HybridSimRun.steps_run (s1.trans s2) (hbody.conseq le_rfl ?_) (by interval_cases m <;> omega)
  rintro t cs c ⟨h1, h2, h3, h4, h5⟩ _
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun
