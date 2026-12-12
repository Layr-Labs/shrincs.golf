import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.SgNatWrap

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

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

/-- Saves the registers via `SgSave` and computes the number of leaves of the group. -/
theorem cf_save (s : MachineState) (hpc : s.pc = SG_PC_coefs) (F g H : Nat) (hg : 4 * g < H) (hH : H ≤ 1024)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 15 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved [.x2, .x5, .x13, .x29] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved F s t ∧ MemEqOutside [(F, F + 64)] s t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t0, s0, p0, e2, r0, sl0, ou0⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_coefs 0 2 (by decide +kernel)) 6 (by decide)
    0xfc0#12 0x17dc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 64 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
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
  have s1 := symRun_reloc cfSymA1 cfIndA1 (CodeAt.sub codeAt_SG_coefs 2 4 (by decide +kernel)) t0 (p0.trans (by decide))
    (by simp [Result.obligs, cfSymA1.res, Oblig.all])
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
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub codeAt_SG_coefs 6 1 (by decide +kernel)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e13' : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) := hq2.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 10 + 4 + 1, le_rfl, (s0.trans s1).trans s2, p2, r01.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans ((r1 .x2 (by decide)).trans e2), ?_, ?_, fun m hm => (m2 m).trans ((m1 m).trans (m0 m hm))⟩
    · rw [min_eq_left (by omega), e13', v1.2]
    · simpa only [Saved, m2] using w1

/-- Writes the hash input block (via `x3 = 0x1000`) and the address of the last coefficient. -/
theorem cf_init (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps signImage s 24 24 t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_reloc cfSymA3 cfIndA3 (CodeAt.sub codeAt_SG_coefs 7 24 (by decide +kernel)) s hpc (by
    simp only [Result.obligs, cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, h14]
    repeat (first | refine ⟨?_, ?_⟩ | decide | exact hA _ (by decide) | lane_acc))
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

/-- Restores the registers via `restore + 24` and returns. -/
theorem cf_exit (F : Nat) (s0 s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 56))
    (hF8 : F % 8 = 0) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hS : Saved F s0 s) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨w1, w8, w9, w18, w19, w20, w21⟩ := hS
  have s1 := symRun_reloc cfSymE rfl (CodeAt.sub codeAt_SG_coefs 56 2 (by decide +kernel)) s hpc (by trivial)
  set u := cfSymE.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans h2
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 64) := by
    rw [hu, SymState.toState_getReg]; dsimp only [cfSymE.res, RegFile.get, E.eval, BinOp.eval]; rw [h2]; exact bv_ofNat_add F 64
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 6) := by rw [hu, SymState.toState_pc]; dsimp only [cfSymE.res, E.eval]; rfl
  have s2 := symRun_reloc cfSymR cfIndR (CodeAt.sub codeAt_SG_restore 6 8 (by decide)) u up (by
    simp only [Result.obligs, cfSymR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lane_acc)
  set v := cfSymR.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] u v := SymState.regsPreserved rfl u _
  have vm : ∀ m, v.getMem m = u.getMem m := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [cfSymR.res, E.eval])
  have s3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have v1 : ∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], v.getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hv, SymState.toState_getReg, cfSymR.res, RegFile.get, E.eval, BinOp.eval, u2, u5, um, bv_ofNat_add, hsp0, w1, w8, w9, w18, w19, w20, w21]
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

theorem divAt_SG : DivAt signImage SG_PC_mulmod (SG_PC_coefs + BitVec.ofNat 64 (4 * 38)) :=
  ⟨by decide,
   CodeAt.sub codeAt_SG_coefs 38 8 (by decide +kernel),
   by have h := CodeAt.sub codeAt_SG_coefs 46 1 (by decide +kernel); exact h,
   ⟨0xe7dff0ef#32, _, by have h := CodeAt.sub codeAt_SG_coefs 47 1 (by decide +kernel); exact h, rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_SG_coefs 48 3 (by decide +kernel); exact h,
   by have h := CodeAt.sub codeAt_SG_coefs 51 5 (by decide +kernel); exact h⟩

theorem coefs_run {image : Image} {b : Word} (hF : FieldAt image b)
    (s : MachineState) (hpc : s.pc = b + FIELD_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hsp : StackOK s 80) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun image s (coefsM seed l tree g) 32000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 32000 5) := by
  obtain ⟨rfl, rfl⟩ := hF.isSG
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x40a0 ≤ dst.toNat ∧ dst.toNat + 296 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 4 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 4 := by unfold grpLeaves; omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 64 := ⟨(s.getReg .x2).toNat - 64, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 64) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save s (hpc.trans (by decide)) F g (htN l) hg4 hH (by omega) (by omega) (by omega) hspF ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2
    ((r1 .x3 (by decide)).trans hgp) hseed1 ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved F s t2 := w1.frame (by omega) (by omega) m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR := ((cf_prf (CodeAt.sub codeAt_SG_coefs 31 7 (by decide +kernel)) seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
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
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs codeAt_SG_mulmod divAt_SG (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 (p3.trans (by decide)) (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved F s t4 := (w2.frame (by omega) (by omega) m3' (by simp)).frame (by omega) (by omega) m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit F s t4 (p4.trans (by decide)) (by omega) (by omega) hspF (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · interval_cases m <;> decide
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
    · simp only [ExecCost.add]; interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] <;> omega
    · simp only [ExecCost.add]; omega)
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  have hst_bd : k1 + 24 + (7 * (m + 1) + 30000) ≤ 32000 := by clear * - hk1 hm4; omega
  refine hR2.conseq hst_bd ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega


/-! ### Hybrid VM (`HybRun` / `ColdSteps`) version of `coefs` -/

section HybCoefs

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap

private theorem coefs_cold : ∀ k < 58, ColdPC (SG_PC_coefs + BitVec.ofNat 64 (4 * k)) :=
  coldRangeBool_spec (by decide +kernel)
private theorem restore_cold : ∀ k < 15, ColdPC (SG_PC_restore + BitVec.ofNat 64 (4 * k)) :=
  coldRangeBool_spec (by decide +kernel)

private theorem cf_save_cold (s : MachineState) (hpc : s.pc = SG_PC_coefs) (F g H : Nat) (hg : 4 * g < H) (hH : H ≤ 1024)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 15 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved [.x2, .x5, .x13, .x29] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved F s t ∧ MemEqOutside [(F, F + 64)] s t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hvhi : (0x200000 : Nat) ≤ VM_HI := by decide
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hvm : VM_HI = 0xe10000 := rfl
  obtain ⟨t0, s0, p0, e2, r0, sl0, ou0⟩ := pro_spec_cold (CodeAt.sub codeAt_SG_coefs 0 2 (by decide +kernel))
    (coefs_cold 0 (by decide)) (coefs_cold 1 (by decide)) 6 (by decide)
    0xfc0#12 0x17dc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 64 _ hsp (by decide) (by decide) (by omega)) hF8 (by omega)
    (fun i _ hi => Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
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
  have s1 := symRun_cold_reloc cfSymA1 cfIndA1 (CodeAt.sub codeAt_SG_coefs 2 4 (by decide +kernel)) t0 (p0.trans (by decide))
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
    have s2 := symRun_cold_reloc cfSymA2 cfIndA2 (CodeAt.sub codeAt_SG_coefs 6 1 (by decide +kernel)) t1 p1 (by simp [Result.obligsSafe, cfSymA2.res, Oblig.allSafe])
    generalize hq2 : cfSymA2.res.pc.eval t1 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 6) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2.res.st) rfl t1 q2
    have e13' : (cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2.res.st.toState t1 q2).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7) := hq2.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA2.res, E.eval]))
    generalize cfSymA2.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 10 + 4 + 1, le_rfl, (s0.trans s1).trans s2, p2, r01.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans ((r1 .x2 (by decide)).trans e2), ?_, ?_, fun m hm => (m2 m).trans ((m1 m).trans (m0 m hm))⟩
    · rw [min_eq_left (by omega), e13', v1.2]
    · simpa only [Saved, m2] using w1

private theorem cf_init_cold (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 7)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, ColdSteps s 24 24 t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 31) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hVL : (0x200000 : Nat) ≤ VM_LO := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have hdst_av : safeAccessValid (dst + 288#64) 8 = true :=
    safeAccessValid_of_nat _ 8 (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (Or.inl (by simp only [wadd, wof]; omega))
  have s1 := symRun_cold_reloc cfSymA3 cfIndA3 (CodeAt.sub codeAt_SG_coefs 7 24 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, cfSymA3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp, h14]
    repeat (first | refine ⟨?_, ?_⟩ | decide | exact hA _ (by decide) | exact hdst_av))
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

private theorem cf_exit_cold (F : Nat) (s0 s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 56))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 64 ≤ MEMORY_BYTES) (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 64))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hS : Saved F s0 s) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨w1, w8, w9, w18, w19, w20, w21⟩ := hS
  have s1 := symRun_cold_reloc cfSymE rfl (CodeAt.sub codeAt_SG_coefs 56 2 (by decide +kernel)) s hpc (by simp [Result.obligsSafe, cfSymE.res, Oblig.allSafe])
  set u := cfSymE.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := (ur .x2 (by decide)).trans h2
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (F + 64) := by
    rw [hu, SymState.toState_getReg]; dsimp only [cfSymE.res, RegFile.get, E.eval, BinOp.eval]; rw [h2]; exact bv_ofNat_add F 64
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 6) := by rw [hu, SymState.toState_pc]; dsimp only [cfSymE.res, E.eval]; rfl
  have s2 := symRun_cold_reloc cfSymR cfIndR (CodeAt.sub codeAt_SG_restore 6 8 (by decide)) u up (by
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    simp only [Result.obligsSafe, cfSymR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact safeAccessValid_of_nat _ 8 (by simp only [wadd, wof]; omega) (by simp only [wadd, wof]; omega) (Or.inr (by simp only [wadd, wof]; omega)))
  set v := cfSymR.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] u v := SymState.regsPreserved rfl u _
  have vm : ∀ m, v.getMem m = u.getMem m := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [cfSymR.res, E.eval])
  have s3 := PSteps.of_ret (P := ColdPC) codeAt_SG_restore 14 rfl v vp (by rw [vp]; exact restore_cold 14 (by decide))
  have v1 : ∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21], v.getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hv, SymState.toState_getReg, cfSymR.res, RegFile.get, E.eval, BinOp.eval, u2, u5, um, bv_ofNat_add, hsp0, w1, w8, w9, w18, w19, w20, w21]
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, fun r hr => ?_, fun r hr => MachineState.getReg_setPC.trans (v1 r hr), fun m => (vm m).trans (um m)⟩
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [v1 _ (by simp)]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]

private theorem cf_turn_hyb (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 5)
    (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 31))
    (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : PrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    HybRun s (hQuery (wirePrfHt l tree g c seed)) 230 (fun t a k =>
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if r = 0 then 38 else 31) ∧ RegsPreserved prfClob s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧
      k.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 230 ∧ k.blocks = 1) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have hc : CodeAt signImage (SG_PC_coefs + BitVec.ofNat 64 (4 * 31)) prfLoopC := CodeAt.sub codeAt_SG_coefs 31 7 (by decide +kernel)
  have s1 := symRun_cold_reloc cfSymP1 rfl (CodeAt.sub hc 0 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cfSymP1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide)
  change ColdSteps s 1 1 (cfSymP1.res.st.toState s (cfSymP1.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 31) - 0x1000#64))) at s1
  generalize hq1 : cfSymP1.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 31) - 0x1000#64) = q1 at *
  have r1 : ∀ r, (cfSymP1.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s q1 r (by simp)
  have a1 : (cfSymP1.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    rw [SymState.toState_getMem, show (0x1000#64 : Word) = s.getReg .x3 + 0#64 by rw [h3]; rfl]
    exact (readMem_sound (cfg := {}) (k := ⟨some (.reg .x3), 0#64⟩) (ws := cfSymP1.res.st.mem) rfl s (by simp)).trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (cfSymP1.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [cfSymP1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : (cfSymP1.res.st.toState s q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 32) :=
    hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymP1.res, E.eval]))
  generalize cfSymP1.res.st.toState s q1 = t1 at *
  have hf : fetch signImage t1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_SG_coefs 32 0x00000073#32 (by decide +kernel) t1 p1).trans decode_ecall
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1
    ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12) le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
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
  have hhash := HybRun.of_hash hf (by rw [r1, h5]) hva
    ⟨Or.inl (by rw [r1, h10, r1, h11]; decide), Or.inl (by rw [r1, h12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)⟩
    (by rw [p1]; exact coefs_cold 32 (by decide)) hq
  refine ((HybRun.steps_then s1 hhash).then_steps_var (M := 5) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a k ⟨c0, c', _, hc0c, hc0b, _, ⟨rfl, hc's, hc'c, hc'b, _⟩, _, rfl⟩ _
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 33) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_cold_reloc cfSymP2 rfl (CodeAt.sub codeAt_SG_coefs 33 5 (by decide +kernel)) z pz (by simp [Result.obligsSafe, cfSymP2.res, Oblig.allSafe])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := cfSymP2.res.st) rfl z (cfSymP2.res.pc.eval z + (SG_PC_coefs + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
  refine ⟨5, 5, _, le_rfl, s3, fun _ hc_ _ hcb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [SymState.toState_pc, cfSymP2.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
  · intro r hr; rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]; exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]; exact bv_ofNat_add _ 32
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]; exact bv_ofNat_add _ 24
  · intro r' hr'; simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h13]; exact g2 r' hr'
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
      rintro k hk rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [m3, hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), m1]
    rintro rfl; exact absurd h1 (by decide)
  · simp only [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks] at *; omega
  · simp only [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks] at *; omega

private theorem cf_prf_hyb (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 5 → ∀ s : MachineState, s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 31) →
      s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      HybRun s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (230 * (r + 1)) (fun t as k =>
        t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 38) ∧ RegsPreserved prfClob s t ∧
        t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k.cycles ≤ (ORACLE_QUERY_RISCV_CYCLES + 230) * (r + 1) ∧ k.blocks = r + 1) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_hyb seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, hc, hb⟩, rfl⟩ -
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by simpa using hc, hb⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_hyb seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) (m₂ := 230 * (r + 1))
      (P₂ := fun t a _ u bs k => ∃ as, (u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 38) ∧ RegsPreserved prfClob t u ∧
        u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k.cycles ≤ (ORACLE_QUERY_RISCV_CYCLES + 230) * (r + 1) ∧ k.blocks = r + 1) ∧ bs = a :: as)
      (by
        rintro t a _ ⟨pt, rt, e6, e12, -, e13, wt, mt, -, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; exact h1; left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11, h3⟩ := hR
        exact (ih (c + 1) (by omega) t pt e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11,
          (rt _ (by decide)).trans h3⟩ e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, hc1, hb1⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, hc2, hb2⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi; rw [show c + 1 + j = c + (j + 1) by omega] at this; exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add]; rw [Nat.mul_add]; omega
    · simp only [ExecCost.add]; omega

private theorem alignToDword_lo_c (j : Nat) (hj : j < 20) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0 := by
  interval_cases j <;> decide

private theorem alignToDword_hi_c (j : Nat) (hj : j < 20) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1 := by
  interval_cases j <;> decide

private theorem step_lwu_x14_cold {s : MachineState} (hc : ColdPC s.pc)
    (hf : fetch signImage s = some (.base (.LWU .x14 .x21 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    ColdSteps s 1 1 ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.LWU .x14 .x21 0#12)) =
      some ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) hc (PSteps.refl _)

private theorem step_sw_x17_cold {s : MachineState} (hc : ColdPC s.pc)
    (hf : fetch signImage s = some (.base (.SW .x21 .x17 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    ColdSteps s 1 1 ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.SW .x21 .x17 0#12)) =
      some ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) hc (PSteps.refl _)

private theorem hyb_mulmod_mm (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRun g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 134 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u mulmodClob []) :=
  HybRun.of_nat_steps (idx := 789) (npc := ShrincsGolfCandidate.S2769.Machine.SgVm.NAT_PC_mulmod) (k := 50) (cyc := 74)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have ha_n : NatRegs h_nat .x10 .x11 .x12 acc :=
        ⟨(hregs .x10 (by decide)).trans ha.1, (hregs .x11 (by decide)).trans ha.2.1, (hregs .x12 (by decide)).trans ha.2.2⟩
      have hcr_n : NatRegs h_nat .x14 .x15 .x16 c :=
        ⟨(hregs .x14 (by decide)).trans hcr.1, (hregs .x15 (by decide)).trans hcr.2.1, (hregs .x16 (by decide)).trans hcr.2.2⟩
      obtain ⟨h_ret, st, hret, hn_r, hq17⟩ :=
        mulmod_spec ShrincsGolfCandidate.S2769.Machine.SgVm.codeAt_NAT_mulmod h_nat hnpc acc x c hacc hx hcP hcx ha_n ((hregs .x13 (by decide)).trans h13) hcr_n
      have hpc_ret : h_ret.pc = ShrincsGolfCandidate.S2769.Machine.SgVm.SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (by simp)
      refine ⟨h_ret, 50, 74, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨by simp [ExecCost.add]; omega, rfl, rfl,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hn_r.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.2⟩,
          (natPostGuest_getReg_clob (by decide)).trans hq17,
          natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2⟩⟩

private theorem cf_half_hyb (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 20) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    HybRun s (pure ()) 255 (fun t _ cst =>
      cst.cycles ≤ 284 ∧ cst.blocks = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if j = 0 ∧ hi = 0 then 51 else 46) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F)) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : safeAccessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    safeAccessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo_c j hj
    · simpa using alignToDword_hi_c j hj
  -- 1. lwu x14, 0(x21)
  have hfL : fetch signImage s = some (.base (.LWU .x14 .x21 0#12)) :=
    (CodeAt.fetch_at codeAt_SG_coefs 46 0x000ae703#32 (by decide +kernel) s hpc).trans rfl
  have s1 := step_lwu_x14_cold (by rw [hpc]; exact coefs_cold 46 (by decide)) hfL (by rw [h21]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 47) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h21]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 2. jal x1, mulmod (at offset 47)
  have hfJ : fetch signImage t1 = some (.base (.JAL .x1 (-388#21))) :=
    (CodeAt.fetch_at codeAt_SG_coefs 47 0xe7dff0ef#32 (by decide +kernel) t1 p1).trans rfl
  have sJ : ColdSteps t1 1 1 ((t1.setReg .x1 (t1.pc + 4#64)).setPC (t1.pc + signExtend21 (-388#21))) := by
    refine PSteps.step hfJ ?_ (by simp [SafeInstr, memAccess]) (by rw [p1]; exact coefs_cold 47 (by decide)) (PSteps.refl _)
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  set t1' := (t1.setReg .x1 (t1.pc + 4#64)).setPC (t1.pc + signExtend21 (-388#21)) with ht1'
  have p1' : t1'.pc = SG_PC_mulmod := by change t1.pc + signExtend21 (-388#21) = _; rw [p1]; decide
  have ret1' : t1'.getReg .x1 &&& ~~~1#64 = SG_PC_coefs + BitVec.ofNat 64 (4 * 48) := by
    rw [ht1', MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), p1]; decide
  have r1' : RegsPreserved [.x1] t1 t1' := fun r hr => by
    rw [ht1', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have m1' : ∀ m, t1'.getMem m = t1.getMem m := fun m => by rw [ht1', MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 3. native mulmod
  have hmm := hyb_mulmod_mm t1' p1' r (2 ^ 32) c hr le_rfl (small_lt hc32) (fun _ => hc32)
    ⟨(r1' _ (by decide)).trans ((r1 _ (by decide)).trans hA.1), (r1' _ (by decide)).trans ((r1 _ (by decide)).trans hA.2.1), (r1' _ (by decide)).trans ((r1 _ (by decide)).trans hA.2.2)⟩
    ((r1' _ (by decide)).trans ((r1 _ (by decide)).trans h13))
    (small_regs hc32 ((r1' _ (by decide)).trans v1) ((r1' _ (by decide)).trans ((r1 _ (by decide)).trans h15)) ((r1' _ (by decide)).trans ((r1 _ (by decide)).trans h16)))
  refine ((HybRun.steps_then (s1.trans sJ) hmm).then_steps_var (M := 3) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t2 _ c1 ⟨c0, c', _, hc0c, hc0b, _, ⟨hc'c, hc'b, _, v2, u2, ⟨p2, r2, m2⟩⟩, _, rfl⟩ _
  rw [ret1'] at p2
  have r12 : RegsPreserved limbClob s t2 :=
    (r1.trans r1' (c := limbClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  have m2' : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m (by simp)).trans ((m1' m).trans (m1 m))
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) :=
    (r2 .x21 (by decide)).trans ((r1' .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21))
  -- 4. sw x17, 0(x21)
  have hfS : fetch signImage t2 = some (.base (.SW .x21 .x17 0#12)) :=
    (CodeAt.fetch_at codeAt_SG_coefs 48 0x011aa023#32 (by decide +kernel) t2 p2).trans rfl
  have s3 := step_sw_x17_cold (by rw [p2]; exact coefs_cold 48 (by decide)) hfS (by rw [t2_21]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x21) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 49) := by change t2.pc + 4#64 = _; rw [p2, BitVec.add_assoc]; rfl
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => rfl
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2']
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2']
  -- 5. addi x21, x21, -4; bgeu x21, x18, -16
  have s4 := symRun_cold_reloc cfSymDecBr rfl (CodeAt.sub codeAt_SG_coefs 49 2 (by decide +kernel)) t3 p3 (by simp [Result.obligsSafe, cfSymDecBr.res, Oblig.allSafe])
  have e21 : t3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x21).trans t2_21
  have e18 : t3.getReg .x18 = 0x4000#64 := (r3 .x18).trans ((r12 .x18 (by decide)).trans h18)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨3, 3, _, le_rfl, (s3.trans s4).of_eq rfl rfl, fun _ hc_ _ hcb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [ExecCost.add] at *; omega
  · simp only [ExecCost.add] at *; omega
  · simp only [SymState.toState_pc, cfSymDecBr.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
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

private theorem cf_limb_hyb (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 20)
    (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4)) (h18 : s.getReg .x18 = 0x4000#64)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64)
    (hA : NatRegs s .x10 .x11 .x12 r) (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    HybRun s (pure ()) 510 (fun t _ cst =>
      cst.cycles ≤ 568 ∧ cst.blocks = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if j = 0 then 51 else 46) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F)) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hAl1 := alignToDword_hi_c j hj
  have hval1 : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 1 = 0x4000 + 8 * j + 4 by omega, MachineState.getWord32, hAl1.1, hAl1.2, hn]
    exact lwu4_ofNat hw
  have h1 := cf_half_hyb r (w / 2 ^ 32) j 1 hr hhi hj (by omega) s hpc h21 h18 h13 h15 h16 hA hval1
  rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
  have h1b := h1.bind (m₂ := 255) (P₂ := fun u _ c1 t _ c2 =>
      (c1.add c2).cycles ≤ 568 ∧ (c1.add c2).blocks = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if j = 0 then 51 else 46) ∧
      RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F)) (by
    rintro u _ c1 ⟨hc1, hb1, pu, ru, mu_eq, mu_ne, u21, -, vu⟩ _
    rw [if_neg (by omega)] at pu
    have hAl0 := alignToDword_lo_c j hj
    have hval0 : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
      rw [show 0x4000 + 8 * j + 4 * 0 = 0x4000 + 8 * j by omega, MachineState.getWord32, hAl0.1, hAl0.2, mu_eq, hn]
      exact lwu0_replace_hi
    have h2 := cf_half_hyb _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by omega) u pu
      (by simpa using u21 rfl) ((ru .x18 (by decide)).trans h18) ((ru .x13 (by decide)).trans h13)
      ((ru .x15 (by decide)).trans h15) ((ru .x16 (by decide)).trans h16) vu hval0
    refine h2.conseq le_rfl fun t _ c2 ⟨hc2, hb2, pt, rt, mt_eq, mt_ne, _, t21, vt⟩ _ => ?_
    rw [← (half_math r w).1] at vt
    refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, by simpa using pt,
      ru.trans rt (fun _ h => h) (fun _ h => h), ?_, fun m hm => (mt_ne m hm).trans (mu_ne m hm),
      fun i hi => t21 i rfl hi, vt⟩
    rw [mt_eq, mu_eq, hn, (half_math r w).2]
    exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo))
  exact h1b.conseq (by omega) (by rintro t _ c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

private theorem cf_limbs_hyb (n X : Nat) (hn : n ≤ 20) : ∀ j < n, ∀ s : MachineState,
    s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) →
    s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 →
    s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
    NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
    HybRun s (pure ()) (510 * (j + 1)) (fun t _ cst =>
      cst.cycles ≤ 568 * (j + 1) ∧ cst.blocks = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 51) ∧ RegsPreserved limbClob s t ∧
      Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧
      NatRegs t .x10 .x11 .x12 (X % P_F)) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 →
      s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      HybRun s (pure ()) 510 (fun t _ cst =>
        cst.cycles ≤ 568 ∧ cst.blocks = 0 ∧
        t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if j = 0 then 51 else 46) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
        (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F)) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA; rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    refine (cf_limb_hyb _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)).conseq le_rfl fun t _ cst h _ => ?_
    obtain ⟨hc, hb, pt, rt, l1, l2, e, vt⟩ := h
    rw [(limb_math Y).1] at vt; rw [(limb_math Y).2] at l1
    exact ⟨hc, hb, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    refine (key 0 hj s hpc h21 h18 h13 h15 h16 hA hL).conseq (by omega) fun t _ cst ⟨hc, hb, pt, rt, l1, l2, _, vt⟩ _ => ?_
    refine ⟨by omega, hb, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl; have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
    have hkb := (key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL).bind (m₂ := 510 * (j + 1))
      (P₂ := fun t _ c1 u _ c2 =>
        (c1.add c2).cycles ≤ 568 * (j + 1 + 1) ∧ (c1.add c2).blocks = 0 ∧
        u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 51) ∧ RegsPreserved limbClob s u ∧
        Lims u (j + 1 + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1 + 1))] s u ∧
        NatRegs u .x10 .x11 .x12 (X % P_F)) (by
      rintro t _ c1 ⟨hc1, hb1, pt, rt, l1, l2, e, vt⟩ _
      have hu := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
        ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
        (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
      refine hu.conseq le_rfl fun u _ c2 ⟨hc2, hb2, pu, ru, lu, mu, vu⟩ _ => ?_
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, pu,
        rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
      · by_cases h : i = j + 1
        · subst h; rw [mu, l1]
          intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
        · exact lu i (by omega)
      · have h0 := hm _ (List.mem_singleton_self _)
        rw [mu, l2]
        · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
        · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega)
    exact hkb.conseq (by omega) (by rintro u _ c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

private theorem cf_dig_hyb (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000)
    (hN : N ≤ 9) (hk : k < N) (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 38))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N))
    (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    HybRun s (pure ()) (510 * n + 377) (fun t _ cst =>
      cst.cycles ≤ 568 * n + 390 ∧ cst.blocks = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if k + 1 = N then 56 else 38) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * (k + 1))] s t) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_cold_reloc cfSymD1 rfl (CodeAt.sub codeAt_SG_coefs 38 8 (by decide +kernel)) s hpc (by simp [Result.obligsSafe, cfSymD1.res, Oblig.allSafe])
  generalize hq1 : cfSymD1.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 38) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 + 4#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) :=
    hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  have t1_21 : t1.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4) := by
    rw [v1.1, h9, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have h2 := cf_limbs_hyb n X hn (n - 1) (by omega) t1 p1 t1_21 ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at h2
  refine ((HybRun.steps_then s1 h2).then_steps_var (M := 5) ?_).conseq (by simp only [cfSymD1.res]; omega) (fun _ _ _ h _ => h)
  rintro t2 _ c1 ⟨c0, c', _, hc0c, hc0b, _, ⟨hc'c, hc'b, p2, r2, l2, m2, v2⟩, _, rfl⟩ _
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have hVL : (0x200000 : Nat) ≤ VM_LO := by decide
  have s3 := symRun_cold_reloc cfSymD2 rfl (CodeAt.sub codeAt_SG_coefs 51 5 (by decide +kernel)) t2 p2 (by
    simp only [Result.obligsSafe, cfSymD2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof]; omega)))
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (cfSymD2.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [cfSymD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨5, 5, _, le_rfl, s3, fun _ hc_ _ hcb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [ExecCost.add, cfSymD1.res] at *; omega
  · simp only [ExecCost.add] at *; omega
  · simp only [SymState.toState_pc, cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]; exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj; rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    have a1 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) .x19 8#64 (v := .reg .x11) rfl
    have a2 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) .x19 16#64 (v := .reg .x12) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, a1.trans v2.2.1, a2.trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem _ _ fun i hi h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at h2; omega, m2, m1]
    intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

private theorem cf_digs_hyb (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 20) (hA8 : A % 8 = 0) (hA1 : 0x40a0 ≤ A) (hA2 : A + 296 ≤ 0x200000) (hN : N ≤ 9) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 38) →
      s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) → s.getReg .x18 = 0x4000#64 →
      s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) →
      X < 2 ^ (64 * n) → Lims s n X →
      HybRun s (pure ()) ((510 * n + 377) * (d + 1)) (fun t _ cst =>
        cst.cycles ≤ (568 * n + 390) * (d + 1) ∧ cst.blocks = 0 ∧
        t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 56) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * N)] s t) := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    refine (cf_dig_hyb n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL).conseq (by omega) fun t _ cst ⟨hc, hb, pt, rt, _, _, nt, mt⟩ _ => ?_
    rw [if_pos (by omega)] at pt
    refine ⟨by omega, hb, pt, rt, fun i hi => ?_, by rw [show N = k + 1 by omega]; exact mt⟩
    obtain rfl : i = 0 := by omega
    simpa using nt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
    have hdb := (cf_dig_hyb n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL).bind
      (m₂ := (510 * n + 377) * (d + 1))
      (P₂ := fun t _ c1 u _ c2 =>
        (c1.add c2).cycles ≤ (568 * n + 390) * (d + 1 + 1) ∧ (c1.add c2).blocks = 0 ∧
        u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 56) ∧ RegsPreserved digClob s u ∧
        (∀ i < d + 1 + 1, NodeAt u (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x40a0), (A + 32 * k, A + 32 * N)] s u) (by
      rintro t _ c1 ⟨hc1, hb1, pt, rt, et, lt, nt, mt⟩ _
      rw [if_neg (by omega)] at pt
      have hu := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
        ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
      refine hu.conseq le_rfl fun u _ c2 ⟨hc2, hb2, pu, ru, nu, mu⟩ _ => ?_
      refine ⟨by simp only [ExecCost.add]; rw [Nat.mul_add, Nat.mul_one]; omega, by simp only [ExecCost.add]; omega,
        pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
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
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h; exact h
      · have h1 := hm _ (List.mem_cons_self ..)
        have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only at h1 h2
        rw [mu, mt] <;> · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega)
    exact hdb.conseq (by simp only [Nat.mul_add, Nat.mul_one]; omega) (by rintro u _ c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem coefs_run_hyb (s : MachineState) (hpc : s.pc = SG_PC_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word)
    (hl : l < 4) (hg : g < nGrps l) (hdst : CBuf dst) (hsp : StackMS s 80) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    HybRun s (coefsM seed l tree g) 108500 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 108500 5) := by
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x40a0 ≤ dst.toNat ∧ dst.toNat + 296 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 4 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 4 := by unfold grpLeaves; omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hvhi : (0x200000 : Nat) ≤ VM_HI := by decide
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hvm : VM_HI = 0xe10000 := rfl
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 64 := ⟨(s.getReg .x2).toNat - 64, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 64) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save_cold s hpc F g (htN l) hg4 hH (by omega) (by omega) (by omega) hspF ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init_cold t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2
    ((r1 .x3 (by decide)).trans hgp) hseed1 ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved F s t2 := w1.frame (by omega) (by omega) m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR0 := (cf_prf_hyb seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))
  have hR1 : HybRun t2 (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (m + 1) 0 >>= fun as => pure (coefsOf (2 * m + 1) (joinAns as)))
      (230 * (m + 1) + ((510 * (4 * (m + 1)) + 377) * (2 * m + 1) + 29 * 11))
      (fun t cs c => Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
        CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 107300 ∧ c.blocks ≤ 5) := by
    rw [show (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (m + 1) 0 >>= fun as => pure (coefsOf (2 * m + 1) (joinAns as))) =
        ((fun as => coefsOf (2 * m + 1) (joinAns as)) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (m + 1) 0 >>= fun cs => pure cs) by
      simp [map_eq_bind_pure_comp]]
    have hRb := hR0.bind (ideal₂ := fun cs => pure cs) (m₂ := (510 * (4 * (m + 1)) + 377) * (2 * m + 1) + 29 * 11)
      (P₂ := fun _ _ c1 t cs c2 =>
        Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x40a0), (dst.toNat, dst.toNat + 296), stk s 80] ∧
        CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ (c1.add c2).cycles ≤ ORACLE_QUERY_RISCV_CYCLES * (c1.add c2).blocks + 107300 ∧ (c1.add c2).blocks ≤ 5) (by
      rintro t3 cs c1 ⟨as, ⟨p3, r3, g9, hlen, hw, m3, hc3, hb3⟩, rfl⟩ -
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
      have hdg := (cf_digs_hyb (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega) t3 p3
        (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19, Nat.mul_zero, Nat.add_zero, hA']) ((r3 _ (by decide)).trans f20) hX hL).map
        (fun _ => coefsOf (2 * m + 1) (joinAns as))
      rw [show (pure (coefsOf (2 * m + 1) (joinAns as)) : OracleComp HashSpec (List Nat)) = (fun _ => coefsOf (2 * m + 1) (joinAns as)) <$> pure () by simp]
      refine (hdg.then_steps_var (M := 11) ?_).conseq (by clear * - hm1 hm4; interval_cases m <;> omega) (fun _ _ _ h _ => h)
      rintro t4 _ c4 ⟨_, ⟨hc4, hb4, p4, r4, n4, m4⟩, rfl⟩ _
      have w4 : Saved F s t4 := (w2.frame (by omega) (by omega) m3' (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)).frame
        (by omega) (by omega) m4 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
      obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit_cold F s t4 p4 (by omega) (by omega) (by omega) hspF (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
      refine ⟨11, 11, t5, le_rfl, s5, fun _ hc5 _ hcb5 => ⟨⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩⟩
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
      · clear * - hc3 hb3 hc4 hb4 hc5 hcb5 hm1 hm4
        simp only [ExecCost.add] at *; rw [hb3, hb4] at *
        interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] at * <;> omega
      · clear * - hb3 hb4 hcb5 hm4
        simp only [ExecCost.add] at *; omega)
    exact hRb.conseq (by omega) (by rintro t cs c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
  have hR2 := HybRun.steps_then (s1.trans s2) hR1
  have hst_bd : 29 * (k1 + 24) + (230 * (m + 1) + ((510 * (4 * (m + 1)) + 377) * (2 * m + 1) + 29 * 11)) ≤ 108500 := by
    clear * - hk1 hm4; interval_cases m <;> omega
  refine hR2.conseq hst_bd ?_
  rintro t cs c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, h5⟩, _, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · clear * - hc0c hc0b h4 hk1
    simp only [ExecCost.add] at *; rw [hc0b, Nat.zero_add] at *; omega
  · clear * - hc0b h5
    simp only [ExecCost.add] at *; omega

end HybCoefs

end ShrincsGolfCandidate.S2769.Machine.FieldRun
