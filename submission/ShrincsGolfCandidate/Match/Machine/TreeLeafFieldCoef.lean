import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf

/-! # Lane F, part 4: prologue, epilogue and the whole of `coefs` (via `SaveRestore`) -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

private def cfPre : List (BitVec 32) := [0xfb010113#32]
private def cfA1 : List (BitVec 32) := coefsBody.take 4
private def cfA2 : List (BitVec 32) := (coefsBody.drop 4).take 1
private def cfA3 : List (BitVec 32) := (coefsBody.drop 5).take 25
private def cfPost : List (BitVec 32) := [0x05010293#32]
shrincs_block cfSymPre := symRun {} cfPre 0x1000#64 4
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 12
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 6
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
shrincs_block cfSymPost := symRun {} cfPost 0x1000#64 4
private theorem cfIndPre : allPcIndep cfPre = true := rfl
private theorem cfIndA1 : allPcIndep cfA1 = true := rfl
private theorem cfIndA2 : allPcIndep cfA2 = true := rfl
private theorem cfIndA3 : allPcIndep cfA3 = true := rfl
private theorem cfIndPost : allPcIndep cfPost = true := rfl

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- The registers of `s` that `coefs` saved below its stack pointer (via `save4`). -/
def Saved (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧
  t.getMem (s.getReg .x2 + 18446744073709551544#64) = s.getReg .x8 ∧
  t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧
  t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧
  t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧
  t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23

/-- Saves the registers via `save4` and computes the number of leaves of the group. -/
theorem cf_save {image : Image} {b sv rs : Word} (hF : FieldAt image b sv rs) (s : MachineState) (hpc : s.pc = b + FIELD_coefs69)
    (g H : Nat) (hg : 4 * g < H) (hH : H ≤ 1024) (hsp : StackOK s 80) (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = (b + FIELD_coefs69 + 8#64) + BitVec.ofNat 64 (4 * 5) ∧ RegsPreserved [.x2, .x5, .x13] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧ t.getReg .x13 = BitVec.ofNat 64 (min 4 (H - 4 * g)) ∧ Saved s t ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g <<< 2 = BitVec.ofNat 64 (H - 4 * g) := by
    rw [bv_shl_ofNat_eq g 2 (by decide) (by omega), bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  have hHlt : H - 4 * g < 2 ^ 64 := by omega
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  set p := b + FIELD_coefs69 with hp_def
  set q := p + 8#64 with hq_def
  -- 1. `addi sp, sp, -80`
  have s0 := symRun_reloc cfSymPre cfIndPre hF.coefs_s0 s hpc (by simp [Result.obligs, cfSymPre.res, Oblig.all])
  set t0 := cfSymPre.res.st.toState s (cfSymPre.res.pc.eval s + (p - 0x1000#64)) with ht0
  have r0 : RegsPreserved [.x2] s t0 := SymState.regsPreserved rfl s _
  have m0 : ∀ m, t0.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have t0_2 : t0.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 := by
    rw [ht0, SymState.toState_getReg]; simp [cfSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have t0_2n : (t0.getReg .x2).toNat = (s.getReg .x2).toNat - 80 := by
    rw [t0_2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t0_pc : t0.pc = p + 4#64 := bv_reloc_eq p _ _ (by simp [cfSymPre.res, E.eval])
  -- 2. `jal t0, save + 16` + `save4_spec`
  have sSv0 := hF.coefs_sv.step t0 t0_pc
  set t0' := (t0.setReg .x5 (p + 4#64 + 4#64)).setPC (sv + 16#64) with ht0'
  obtain ⟨tSv, sSv1, pSv, rSv, mSv⟩ := SaveRestore.save4_spec hF.save t0' rfl
    (by change (t0.getReg .x2).toNat % 8 = 0; omega) (by change (t0.getReg .x2).toNat + 72 ≤ MEMORY_BYTES; omega)
  have hq_al : q &&& ~~~1#64 = q := by
    have h4 : q.toNat % 4 = 0 := hF.coefs_body.2.1
    exact bv_and_not_one_of_even (by omega)
  have pSv' : tSv.pc = q := by
    rw [pSv]; change (p + 4#64 + 4#64) &&& ~~~1#64 = q; rw [BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 from rfl, ← hq_def, hq_al]
  have rSv_s : RegsPreserved [.x2, .x5] s tSv := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by rw [h]; simp)
    have h2 : r ≠ .x2 := fun h => hr (by rw [h]; simp)
    rw [rSv r (by simp), ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5), r0 r (by simpa using h2)]
  have tSv_2 : tSv.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 := by
    rw [rSv .x2 (by simp), ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), t0_2]
  have mSv_s : ∀ m, tSv.getMem m =
      if m = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x1
      else if m = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x8
      else if m = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x9
      else if m = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x18
      else if m = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x19
      else if m = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x20
      else if m = s.getReg .x2 + 18446744073709551584#64 then s.getReg .x21
      else if m = s.getReg .x2 + 18446744073709551592#64 then s.getReg .x22
      else if m = s.getReg .x2 + 18446744073709551600#64 then s.getReg .x23
      else s.getMem m := by
    intro m; rw [mSv m]
    have e2' : t0'.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 := by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), t0_2]
    have er' : ∀ r, r ≠ .x2 → r ≠ .x5 → t0'.getReg r = s.getReg r := fun r h2 h5 => by
      rw [ht0', MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h5), r0 r (by simpa using h2)]
    have em' : t0'.getMem m = s.getMem m := by rw [ht0', MachineState.getMem_setPC, MachineState.getMem_setReg, m0]
    rw [e2', er' .x1 (by decide) (by decide), er' .x8 (by decide) (by decide), er' .x9 (by decide) (by decide),
      er' .x18 (by decide) (by decide), er' .x19 (by decide) (by decide), er' .x20 (by decide) (by decide),
      er' .x21 (by decide) (by decide), er' .x22 (by decide) (by decide), er' .x23 (by decide) (by decide), em']
    simp only [BitVec.add_assoc]; rfl
  have wSv : Saved s tSv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mSv_s, if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
    · rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_pos rfl]
  have mSv_out : MemEqOutside [stk s 80] s tSv := fun m hm => by
    have h0 := hm _ (List.mem_singleton_self _); simp only [stk] at h0
    rw [mSv_s, if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne),
      if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne), if_neg (by lane_ne)]
  -- 3. `cfA1` (words 0..3 of `coefsBody`) + optional `cfA2` (word 4)
  have h12' : tSv.getReg .x12 = BitVec.ofNat 64 g := (rSv_s .x12 (by decide)).trans h12
  have h13' : tSv.getReg .x13 = BitVec.ofNat 64 H := (rSv_s .x13 (by decide)).trans h13
  have s1 := symRun_reloc cfSymA1 cfIndA1 (by have h := CodeAt.sub hF.coefs_body 0 4 (by decide); rwa [Nat.mul_zero, BitVec.add_zero] at h) tSv pSv'
    (by simp [Result.obligs, cfSymA1.res, Oblig.all])
  set t1 := cfSymA1.res.st.toState tSv (cfSymA1.res.pc.eval tSv + (q - 0x1000#64)) with ht1
  have r1 : RegsPreserved [.x5, .x13] tSv t1 := SymState.regsPreserved rfl tSv _
  have m1 : ∀ m, t1.getMem m = tSv.getMem m := SymState.memEq_of_nil rfl tSv _
  have v1 : t1.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧ t1.getReg .x13 = BitVec.ofNat 64 (H - 4 * g) ∧ t1.getReg .x5 = 4#64 := by
    refine ⟨(r1 .x2 (by decide)).trans tSv_2, ?_, rfl⟩
    rw [ht1, SymState.toState_getReg]; simp only [cfSymA1.res, RegFile.get, E.eval, BinOp.eval, h12', h13']
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl]; exact hd
  have p1 : t1.pc = q + BitVec.ofNat 64 (4 * if H - 4 * g < 4 then 5 else 4) := by
    have e : (BitVec.ofNat 64 (H - 4 * g)).ult 4#64 = decide (H - 4 * g < 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hHlt]; rfl
    rw [ht1, SymState.toState_pc]; simp only [cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, h12', h13']
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, hd, e]; simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_eq q _ _ rfl
  have hst1 := ((s0.trans sSv0).trans sSv1).trans s1
  by_cases h4 : H - 4 * g < 4
  · rw [if_pos h4] at p1
    exact ⟨t1, _, by simp [cfSymPre.res, cfSymA1.res], hst1, p1, rSv_s.trans r1 (by decide) (by decide), v1.1,
      by rw [min_eq_right (by omega)]; exact v1.2.1, by simpa only [Saved, m1] using wSv, fun m hm => (m1 m).trans (mSv_out m hm)⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc cfSymA2 cfIndA2 (CodeAt.sub hF.coefs_body 4 1 (by decide)) t1 p1 (by simp [Result.obligs, cfSymA2.res, Oblig.all])
    set t2 := cfSymA2.res.st.toState t1 (cfSymA2.res.pc.eval t1 + (q + BitVec.ofNat 64 (4 * 4) - 0x1000#64)) with ht2
    have r2 : RegsPreserved [.x13] t1 t2 := SymState.regsPreserved rfl t1 _
    have m2 : ∀ m, t2.getMem m = t1.getMem m := SymState.memEq_of_nil rfl t1 _
    have p2 : t2.pc = q + BitVec.ofNat 64 (4 * 5) := bv_reloc_off q _ _ _ (by simp [cfSymA2.res, E.eval])
    refine ⟨t2, _, by simp [cfSymPre.res, cfSymA1.res, cfSymA2.res], hst1.trans s2, p2,
      (rSv_s.trans r1 (by decide) (by decide)).trans r2 (fun _ h => h) (by decide),
      (r2 .x2 (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans ((m1 m).trans (mSv_out m hm))⟩
    · rw [min_eq_left (by omega)]; exact v1.2.2
    · simpa only [Saved, m2, m1] using wSv

/-- Writes the hash input block and the address of the last coefficient. -/
theorem cf_init {image : Image} {q : Word} (hc : CodeAt image q coefsBody) (s : MachineState) (hpc : s.pc = q + BitVec.ofNat 64 (4 * 5)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 4) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x40a0 ≤ dst.toNat) (hd2 : dst.toNat + 296 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps image s 25 25 t ∧ t.pc = q + BitVec.ofNat 64 (4 * 30) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 288#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 288, dst.toNat + 296)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x40a0 → BitVec.ofNat 64 k ≠ dst + 288#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_reloc cfSymA3 cfIndA3 (CodeAt.sub hc 5 25 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), by lane_acc⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3.res.pc.eval s + (q + BitVec.ofNat 64 (4 * 5) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off q _ _ _ (by simp [cfSymA3.res, E.eval])), SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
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

/-- Restores the registers via `restore4` and returns. -/
theorem cf_exit {image : Image} {b sv rs : Word} (hF : FieldAt image b sv rs) (s0 s : MachineState)
    (hpc : s.pc = (b + FIELD_coefs69 + 8#64) + BitVec.ofNat 64 (4 * 61)) (hsp : StackOK s0 80)
    (h2 : s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64) (hS : Saved s0 s) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w23⟩ := hS
  set p := b + FIELD_coefs69 with hp_def
  have hpc' : s.pc = p + 252#64 := by rw [hpc, BitVec.add_assoc]; rfl
  have s1 := symRun_reloc cfSymPost cfIndPost hF.coefs_s1 s hpc' (by simp [Result.obligs, cfSymPost.res, Oblig.all])
  set t1 := cfSymPost.res.st.toState s (cfSymPost.res.pc.eval s + ((p + 252#64) - 0x1000#64)) with ht1
  have r1 : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = p + 256#64 := (bv_reloc_eq (p + 252#64) _ 4#64 (by simp [cfSymPost.res, E.eval])).trans (by rw [BitVec.add_assoc]; rfl)
  have e2 : t1.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64 := (r1 .x2 (by decide)).trans h2
  have e5 : t1.getReg .x5 = s0.getReg .x2 := by
    rw [ht1, SymState.toState_getReg]; simp only [cfSymPost.res, RegFile.get, E.eval, BinOp.eval, h2]; bv_omega
  have sJ := hF.coefs_rs.step t1 p1
  obtain ⟨t2, sRs, pRs, v1, v8, v9, v18, v19, v20, v21, v22, v23, v2, rRs, mRs⟩ := SaveRestore.restore4_spec hF.restore (t1.setPC (rs + 16#64)) rfl
    (by rw [MachineState.getReg_setPC, e2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by rw [MachineState.getReg_setPC, e2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hst : Steps image s 13 13 t2 := Steps.of_eq ((s1.trans sJ).trans sRs) (by simp [cfSymPost.res]) (by simp [cfSymPost.res])
  refine ⟨t2, hst, ?_, ?_, ?_, fun m => by rw [mRs m, MachineState.getMem_setPC]; exact m1 m⟩
  · rw [pRs, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, w1]
  · intro r hr
    rw [rRs r (by revert hr; cases r <;> decide), MachineState.getReg_setPC, r1 r (by revert hr; cases r <;> decide)]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [v1, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2]; exact w1
    · rw [v2, MachineState.getReg_setPC]; exact e5
    · rw [v8, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w8
    · rw [v9, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w9
    · rw [v18, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w18
    · rw [v19, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w19
    · rw [v20, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w20
    · rw [v21, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w21
    · rw [v22, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w22
    · rw [v23, MachineState.getMem_setPC, MachineState.getReg_setPC, m1, e2, BitVec.add_assoc]; exact w23

theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (hsp : StackOK s0 80) (h : Saved s0 s) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, r.2 ≤ 0x200000) : Saved s0 t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have key : ∀ k : Nat, 18446744073709551536 ≤ k → k < 18446744073709551616 → t.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) = s.getMem (s0.getReg .x2 + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hm _ fun r hr' => by have := hr r hr'; simp only [wadd, wof]; omega
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w23⟩ := h
  exact ⟨(key _ (by decide) (by decide)).trans w1, (key _ (by decide) (by decide)).trans w8, (key _ (by decide) (by decide)).trans w9,
    (key _ (by decide) (by decide)).trans w18, (key _ (by decide) (by decide)).trans w19, (key _ (by decide) (by decide)).trans w20,
    (key _ (by decide) (by decide)).trans w21, (key _ (by decide) (by decide)).trans w22, (key _ (by decide) (by decide)).trans w23⟩

theorem coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact coefsOf_lt n _ x h

theorem coefs_run {image : Image} {b sv rs : Word} (hF : FieldAt image b sv rs)
    (s : MachineState) (hpc : s.pc = b + FIELD_coefs69) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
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
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save hF s hpc g (htN l) hg4 hH hsp ha2 ha3
  rw [show min 4 (htN l - 4 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init hF.coefs_body t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved s t2 := w1.frame hsp m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR := ((cf_prf hF.coefs_body seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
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
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs hF.mulmod hF.coefs_body rfl (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 p3 (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved s t4 := (w2.frame hsp m3' (by simp)).frame hsp m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit hF s t4 p4 hsp (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · interval_cases m <;> decide
    · intro r hr
      by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact v5 r h
      · rw [r5 r (by revert hr h; cases r <;> decide), r4 r, r3 r, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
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
