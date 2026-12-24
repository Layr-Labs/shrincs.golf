import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.PairedDpGen
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Survive

open NttBoot (joinData)
open PairedDpGen (W dpCode dpDesc dpFrame copyLoop_run copySteps dpGen_run)

private theorem vfDpCode_eq : vfDpCode = dpCode := rfl
private theorem vfSgCode_eq : vfSgCode = RankBoot.sgCode := rfl
private theorem vfDpDesc_eq : vfDpDesc = dpDesc := rfl
private theorem vfSgCompact_eq : vfSgCompact = RankBoot.sgCompact := by decide +kernel

private theorem codeAt_vfDp : CodeAt verifyImage 0x34d4#64 dpCode := by
  rw [← vfDpCode_eq]
  have h := CodeAt.sub codeAt_vfBoot 0 195 (by rw [vfBootCode_length]; decide)
  rw [show (0x34d4#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x34d4#64 from BitVec.add_zero _] at h
  have eq : (vfBootCode.drop 0).take 195 = vfDpCode := rfl
  rwa [eq] at h

private theorem codeAt_vfRank : CodeAt verifyImage 0x37e0#64 RankBoot.sgCode := by
  rw [← vfSgCode_eq]
  have h := CodeAt.sub codeAt_vfBoot 195 117 (by rw [vfBootCode_length]; decide)
  have eq : (vfBootCode.drop 195).take 117 = vfSgCode := rfl
  rwa [eq] at h

private theorem codeAt_vfExit : CodeAt verifyImage 0x39b4#64 vfExit := by
  have h := CodeAt.sub codeAt_vfBoot 312 4 (by rw [vfBootCode_length])
  have eq : (vfBootCode.drop 312).take 4 = vfExit := rfl
  rwa [eq] at h

private theorem codeAt_vfGlue : CodeAt verifyImage 0x28d8#64 vfGlue := by
  have h := CodeAt.sub codeAt_startup 0 17 (by rw [handoff_length]; decide)
  rw [show (0x28d8#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x28d8#64 from BitVec.add_zero _] at h
  have eq : (handoff.drop 0).take 17 = vfGlue := rfl
  rwa [eq] at h

private def vfG0 : List (BitVec 32) := (vfGlue.drop 0).take 4
private def vfG1 : List (BitVec 32) := (vfGlue.drop 5).take 3
private def vfG2 : List (BitVec 32) := (vfGlue.drop 9).take 3
private def vfG3 : List (BitVec 32) := (vfGlue.drop 13).take 4

shrincs_block vfG0Block := symRun {} vfG0 0x28d8#64 4
shrincs_block vfG1Block := symRun {} vfG1 0x28ec#64 3
shrincs_block vfG2Block := symRun {} vfG2 0x28fc#64 3
shrincs_block vfG3Block := symRun {} vfG3 0x290c#64 4
shrincs_block vfExitBlock := symRun {} vfExit 0x39b4#64 4

private theorem keep_dataAt {bs : List Byte} {base : Nat} {s t : MachineState} {ws : List (Nat × Nat)}
    (hd : DataAt bs base s) (hfr : MemEqOutside ws s t) (hb : base + bs.length ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ ws, r.2 ≤ base ∨ base + bs.length ≤ r.1) :
    DataAt bs base t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro i hi
  refine (hfr _ ?_).trans (hd i hi)
  intro r hr; have := hdisj r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem copied_dataAt {bs : List Byte} {src dst n : Nat} {s t : MachineState}
    (hlen : bs.length = 8 * n) (hs : DataAt bs src s)
    (hcp : ∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) :
    DataAt bs dst t := by
  intro i hi
  rw [hlen] at hi
  exact (hcp i (by omega)).trans (hs i (by rw [hlen]; exact hi))

private theorem zero_dataAt {base n : Nat} {s : MachineState}
    (hb : base + 8 * n ≤ MEMORY_BYTES)
    (hz : ∀ a : Word, base ≤ a.toNat → a.toNat < base + 8 * n → s.getMem a = 0#64) :
    DataAt (List.replicate (8 * n) (0#8)) base s := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro i hi
  rw [List.length_replicate] at hi
  rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
  have hz' := hz (W (base + 8 * i))
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  exact hz'

private theorem step_jal_vf {idx : Nat} {w : BitVec 32} (hw : vfGlue[idx]? = some w)
    {off : BitVec 21} (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    {s : MachineState} {tgt : Word}
    (hpc : s.pc = 0x28d8#64 + W (4 * idx)) (htgt : 0x28d8#64 + W (4 * idx) + signExtend21 off = tgt) :
    Steps verifyImage s 1 1 ((s.setReg .x1 (0x28d8#64 + W (4 * idx + 4))).setPC tgt) := by
  have hf : fetch verifyImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at codeAt_vfGlue idx w hw s hpc, hdec]
  have h := Steps.of_jal_ra hf
  rw [hpc, BitVec.add_assoc, bv_ofNat_add, htgt] at h
  exact h

private theorem split_verifyDisk {s : MachineState} (h : DataAt verifyDisk packedBase s) :
    DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xffe3c0 s ∧
    DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xffebe0 s ∧
    DataAt DpBoot.folds 0xffec10 s ∧
    DataAt dpDesc 0xfff9c0 s ∧
    DataAt RankBoot.sgCompact 0xfffb20 s := by
  have h1 : (PairedDisk.dataBytes ++ PairedDisk.metadata).length = 2080 := by
    rw [List.length_append, PairedDisk.dataBytes_length, PairedDisk.metadata, wordsLE_length]; rfl
  have h2 : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := by
    rw [List.length_append, PairedDisk.literals, PairedDisk.constants, wordsLE_length, wordsLE_length]; rfl
  have h3 : DpBoot.folds.length = 3504 := DpBoot.folds_len
  change DataAt ((PairedDisk.dataBytes ++ PairedDisk.metadata) ++
    ((PairedDisk.literals ++ PairedDisk.constants) ++
      (DpBoot.folds ++ (vfDpDesc ++ (List.replicate 8 (0#8) ++ vfSgCompact))))) 0xffe3c0 s at h
  obtain ⟨d1, r1⟩ := DpBoot.split_data (b := 0xffebe0) h (by rw [h1]) (by rw [h1])
  obtain ⟨d2, r2⟩ := DpBoot.split_data (b := 0xffec10) r1 (by rw [h2]) (by rw [h2])
  obtain ⟨d3, r3⟩ := DpBoot.split_data (b := 0xfff9c0) r2 (by rw [h3]) (by rw [h3])
  obtain ⟨d4, r4⟩ := DpBoot.split_data (b := 0xfffb18) r3 (by rw [vfDpDesc_eq, PairedDpGen.dpDesc_length])
    (by rw [vfDpDesc_eq, PairedDpGen.dpDesc_length])
  obtain ⟨_, d5⟩ := DpBoot.split_data (b := 0xfffb20) r4 (by rw [List.length_replicate]) (by rw [List.length_replicate])
  rw [vfDpDesc_eq] at d4
  rw [vfSgCompact_eq] at d5
  exact ⟨d1, d2, d3, d4, d5⟩

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 103277 103277 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧ DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  set s0 := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨hpc0, hx20, hpk0, hmsg0, hsig0, hdisk0, hzero0⟩ := verify_init msg pk sig
  obtain ⟨hd_dm0, hd_lc0, hd_fl0, hd_dp0, hd_rk0⟩ := split_verifyDisk hdisk0
  -- Step 1: entry jump at 0x1000 -> 0x28d8 (1 step)
  let u0 := surviveEntry.res.toState s0
  have st0 : Steps verifyImage s0 1 1 u0 := symRun_sound surviveEntry codeAt_entry s0 hpc0 trivial
  have hu0_mem : ∀ a, u0.getMem a = s0.getMem a := SymState.memEq_of_nil rfl s0 _
  have hu0_x2 : u0.getReg .x2 = W 0xffe3c0 := hx20
  -- Step 2: vfG0 (4 steps) + jal x1, 0x34d4 (1 step) + copyLoop 260 (669 steps)
  have hcG0 : CodeAt verifyImage 0x28d8#64 vfG0 := by
    simpa [vfG0] using CodeAt.sub codeAt_vfGlue 0 4 (by decide)
  let u1 := vfG0Block.res.toState u0
  have st1 : Steps verifyImage u0 4 4 u1 := symRun_sound vfG0Block hcG0 u0 rfl trivial
  have hu1_mem : ∀ a, u1.getMem a = s0.getMem a := fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (hu0_mem a)
  have hu1_10 : u1.getReg .x10 = W 0xffe3c0 := hu0_x2
  have st1j := step_jal_vf (idx := 4) (w := 0x3ed000ef#32) rfl (off := 0xbec#21) rfl (s := u1) rfl (tgt := 0x34d4#64) rfl
  set u1' := (u1.setReg .x1 0x28ec#64).setPC 0x34d4#64
  have hu1'_reg (r : Reg) (hr : r ≠ .x1) : u1'.getReg r = u1.getReg r := by
    simp only [u1', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  obtain ⟨u2, st2, hu2_pc, hu2_10, _, _, hu2_fr, hu2_cp⟩ :=
    copyLoop_run codeAt_vfDp (s := u1') (src := 0xffe3c0) (dst := 0xfe9cc0) (n := 260) rfl
      ((hu1'_reg .x10 (by decide)).trans hu1_10) ((hu1'_reg .x11 (by decide)).trans rfl) ((hu1'_reg .x12 (by decide)).trans rfl)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hu2_pc' : u2.pc = 0x28ec#64 := by
    rw [hu2_pc, show u1'.getReg .x1 = 0x28ec#64 by simp only [u1', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)]
    decide
  -- Step 3: vfG1 (3 steps) + jal x1, 0x34d4 (1 step) + copyLoop 6 (41 steps)
  have hcG1 : CodeAt verifyImage 0x28ec#64 vfG1 := by
    have h := CodeAt.sub codeAt_vfGlue 5 3 (by decide)
    simpa [vfG1] using h
  let u3 := vfG1Block.res.toState u2
  have st3 : Steps verifyImage u2 3 3 u3 := symRun_sound vfG1Block hcG1 u2 hu2_pc' trivial
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3_10 : u3.getReg .x10 = W 0xffebe0 := by
    have h : RegsPreserved [.x11, .x12] u2 u3 := SymState.regsPreserved rfl u2 _
    exact (h .x10 (by decide)).trans hu2_10
  have st3j := step_jal_vf (idx := 8) (w := 0x3dd000ef#32) rfl (off := 0xbdc#21) rfl (s := u3) rfl (tgt := 0x34d4#64) rfl
  set u3' := (u3.setReg .x1 0x28fc#64).setPC 0x34d4#64
  have hu3'_reg (r : Reg) (hr : r ≠ .x1) : u3'.getReg r = u3.getReg r := by
    simp only [u3', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  obtain ⟨u4, st4, hu4_pc, hu4_10, _, _, hu4_fr, hu4_cp⟩ :=
    copyLoop_run codeAt_vfDp (s := u3') (src := 0xffebe0) (dst := 0xff2568) (n := 6) rfl
      ((hu3'_reg .x10 (by decide)).trans hu3_10) ((hu3'_reg .x11 (by decide)).trans rfl) ((hu3'_reg .x12 (by decide)).trans rfl)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hu4_pc' : u4.pc = 0x28fc#64 := by
    rw [hu4_pc, show u3'.getReg .x1 = 0x28fc#64 by simp only [u3', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)]
    decide
  -- Step 4: vfG2 (3 steps) + jal x1, 0x34d4 (1 step) + copyLoop 438 (1121 steps)
  have hcG2 : CodeAt verifyImage 0x28fc#64 vfG2 := by
    have h := CodeAt.sub codeAt_vfGlue 9 3 (by decide)
    simpa [vfG2] using h
  let u5 := vfG2Block.res.toState u4
  have st5 : Steps verifyImage u4 3 3 u5 := symRun_sound vfG2Block hcG2 u4 hu4_pc' trivial
  have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have hu5_10 : u5.getReg .x10 = W 0xffec10 := by
    have h : RegsPreserved [.x11, .x12] u4 u5 := SymState.regsPreserved rfl u4 _
    exact (h .x10 (by decide)).trans hu4_10
  have st5j := step_jal_vf (idx := 12) (w := 0x3cd000ef#32) rfl (off := 0xbcc#21) rfl (s := u5) rfl (tgt := 0x34d4#64) rfl
  set u5' := (u5.setReg .x1 0x290c#64).setPC 0x34d4#64
  have hu5'_reg (r : Reg) (hr : r ≠ .x1) : u5'.getReg r = u5.getReg r := by
    simp only [u5', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  obtain ⟨u6, st6, hu6_pc, hu6_10, _, _, hu6_fr, hu6_cp⟩ :=
    copyLoop_run codeAt_vfDp (s := u5') (src := 0xffec10) (dst := 0xff3c90) (n := 438) rfl
      ((hu5'_reg .x10 (by decide)).trans hu5_10) ((hu5'_reg .x11 (by decide)).trans rfl) ((hu5'_reg .x12 (by decide)).trans rfl)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  have hu6_pc' : u6.pc = 0x290c#64 := by
    rw [hu6_pc, show u5'.getReg .x1 = 0x290c#64 by simp only [u5', MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)]
    decide
  -- Step 5: vfG3 (4 steps) -> x20 = 0xfff9c0, x21 = 0x37e0, pc = 0x3688
  have hcG3 : CodeAt verifyImage 0x290c#64 vfG3 := by
    have h := CodeAt.sub codeAt_vfGlue 13 4 (by decide)
    simpa [vfG3] using h
  let u7 := vfG3Block.res.toState u6
  have st7 : Steps verifyImage u6 4 4 u7 := symRun_sound vfG3Block hcG3 u6 hu6_pc' trivial
  have hu7_mem : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
  have hu7_20 : u7.getReg .x20 = W 0xfff9c0 := hu6_10
  -- Combined frame before dpGen: only wrote [0xfe9cc0, 0xfea4e0), [0xff2568, 0xff2598), [0xff3c90, 0xff4a40)
  have hfr_pre : MemEqOutside [(0xfe9cc0, 0xfea4e0), (0xff2568, 0xff2598), (0xff3c90, 0xff4a40)] s0 u7 := by
    intro a ha
    have h1 := ha (0xfe9cc0, 0xfea4e0) (by simp)
    have h2 := ha (0xff2568, 0xff2598) (by simp)
    have h3 := ha (0xff3c90, 0xff4a40) (by simp)
    exact (hu7_mem a).trans ((hu6_fr a (by simp; exact h3)).trans ((hu5_mem a).trans
      ((hu4_fr a (by simp; exact h2)).trans ((hu3_mem a).trans ((hu2_fr a (by simp; exact h1)).trans (hu1_mem a))))))
  -- Step 6: dpGen_run (77,057 steps) -> pc = 0x37e0
  have hd_dp7 : DataAt dpDesc 0xfff9c0 u7 :=
    keep_dataAt hd_dp0 hfr_pre (by rw [PairedDpGen.dpDesc_length]; decide) (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  have hscr7 : ∀ a : Word, 0xfe0600 ≤ a.toNat → a.toNat < 0xfe9600 → u7.getMem a = 0#64 := fun a h1 h2 =>
    (hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)).trans
      (hzero0 a (by omega) (by unfold packedBase; omega))
  obtain ⟨u8, st8, hu8_pc, hd_pd8, hd_ro8, hu8_fr⟩ :=
    dpGen_run codeAt_vfDp (s := u7) (descAddr := 0xfff9c0) (retPC := 0x37e0#64)
      rfl hu7_20 rfl rfl (by decide) (by decide) (by decide) hd_dp7 hscr7
  -- Step 7: RankBoot.sg_install (24,367 steps) at 0x37e0 -> pc = 0x39b4
  have hd_rk8 : DataAt RankBoot.sgCompact 0xfffb20 u8 := by
    have hd_rk7 := keep_dataAt hd_rk0 hfr_pre (by rw [RankBoot.sgCompact_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
    exact keep_dataAt hd_rk7 hu8_fr (by rw [RankBoot.sgCompact_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> decide)
  obtain ⟨u9, st9, hu9_pc, hd_fix9, hu9_fr⟩ :=
    RankBoot.sg_install codeAt_vfRank hu8_pc hd_rk8
  -- Step 8: vfExit (4 steps) at 0x39b4 -> x1=0x1004, x2=0xfa0000, pc=VF_PC_unpack_sig
  let t := vfExitBlock.res.toState u9
  have st10 : Steps verifyImage u9 4 4 t := symRun_sound vfExitBlock codeAt_vfExit u9 hu9_pc trivial
  have ht_mem : ∀ a, t.getMem a = u9.getMem a := SymState.memEq_of_nil rfl u9 _
  -- Overall frame from s0 to t: only wrote [0xfe0600, 0x1000000)!
  have hfr_all : MemEqOutside [(0xfe0600, 0x1000000)] s0 t := by
    intro a ha
    have hout := ha (0xfe0600, 0x1000000) (List.mem_cons_self ..)
    exact (ht_mem a).trans ((hu9_fr a (by simp; omega)).trans ((hu8_fr a (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> omega)).trans
      (hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega))))
  -- Reconstruct PairedDisk.pool at 0xfe9cc0 and RodataAt (verifyData at 0xff3c90)!
  have hdm_len : (PairedDisk.dataBytes ++ PairedDisk.metadata).length = 2080 := by
    rw [List.length_append, PairedDisk.dataBytes_length, PairedDisk.metadata, wordsLE_length]; rfl
  have hlc_len : (PairedDisk.literals ++ PairedDisk.constants).length = 48 := by
    rw [List.length_append, PairedDisk.literals, PairedDisk.constants, wordsLE_length, wordsLE_length]; rfl
  have hd_dm2 : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 u2 :=
    copied_dataAt (by rw [hdm_len]) (fun i hi => (hu1_mem _).trans (hd_dm0 i hi)) hu2_cp
  have hd_dm7 : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 u7 := by
    have h4 : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 u4 :=
      keep_dataAt (fun i hi => (hu3_mem _).trans (hd_dm2 i hi)) hu4_fr (by rw [hdm_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    have h6 : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 u6 :=
      keep_dataAt (fun i hi => (hu5_mem _).trans (h4 i hi)) hu6_fr (by rw [hdm_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    exact fun i hi => (hu7_mem _).trans (h6 i hi)
  have hd_dm_t : DataAt (PairedDisk.dataBytes ++ PairedDisk.metadata) 0xfe9cc0 t := by
    have h8 := keep_dataAt hd_dm7 hu8_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [hdm_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [hdm_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hdm_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_blk_t : DataAt PairedDisk.block 0xfea4e0 t := by
    have h9 := keep_dataAt hd_pd8 hu9_fr (by rw [PairedDisk.block_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [PairedDisk.block_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_lc4 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 u4 := by
    have hs3 : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xffebe0 u3 := by
      have hs2 := keep_dataAt (fun i hi => (hu1_mem _).trans (hd_lc0 i hi)) hu2_fr (by rw [hlc_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
      exact fun i hi => (hu3_mem _).trans (hs2 i hi)
    exact copied_dataAt (by rw [hlc_len]) hs3 hu4_cp
  have hd_lc_t : DataAt (PairedDisk.literals ++ PairedDisk.constants) 0xff2568 t := by
    have h6 := keep_dataAt (fun i hi => (hu5_mem _).trans (hd_lc4 i hi)) hu6_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
    have h8 := keep_dataAt (fun i hi => (hu7_mem _).trans (h6 i hi)) hu8_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [hlc_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [hlc_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [hlc_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_z984_t : DataAt (List.replicate 984 (0#8)) 0xff2598 t := by
    have h := zero_dataAt (base := 0xff2598) (n := 123) (s := t) (by decide) fun a h1 h2 => by
      rw [ht_mem, hu9_fr a (by simp; omega),
        hu8_fr a (by intro r hr; simp [dpFrame] at hr; rcases hr with rfl | rfl | rfl <;> omega),
        hfr_pre a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)]
      exact hzero0 a (by omega) (by unfold packedBase; omega)
    exact h
  have hd_pool_t : DataAt PairedDisk.pool diskBase t := by
    have hpool_eq : PairedDisk.pool =
        (PairedDisk.dataBytes ++ PairedDisk.metadata) ++
        (PairedDisk.block ++ ((PairedDisk.literals ++ PairedDisk.constants) ++ List.replicate 984 (0#8))) := by
      simp [PairedDisk.pool, PairedDisk.tables, List.append_assoc]
    rw [hpool_eq]
    have htail1 := joinData hd_lc_t hd_z984_t (by rw [hlc_len]) (by rw [hlc_len])
    have htail2 := joinData hd_blk_t htail1 (by rw [PairedDisk.block_len]) (by rw [PairedDisk.block_len])
    exact joinData hd_dm_t htail2 (by rw [hdm_len]) (by rw [hdm_len])
  have hd_fl6 : DataAt DpBoot.folds 0xff3c90 u6 := by
    have hs5 : DataAt DpBoot.folds 0xffec10 u5 := by
      have hs2 := keep_dataAt (fun i hi => (hu1_mem _).trans (hd_fl0 i hi)) hu2_fr (by rw [DpBoot.folds_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.folds_len]; decide)
      have hs4 := keep_dataAt (fun i hi => (hu3_mem _).trans (hs2 i hi)) hu4_fr (by rw [DpBoot.folds_len]; decide)
        (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.folds_len]; decide)
      exact fun i hi => (hu5_mem _).trans (hs4 i hi)
    exact copied_dataAt (by rw [DpBoot.folds_len]) hs5 hu6_cp
  have hd_fl_t : DataAt DpBoot.folds 0xff3c90 t := by
    have h8 := keep_dataAt (fun i hi => (hu7_mem _).trans (hd_fl6 i hi)) hu8_fr (by rw [DpBoot.folds_len]; decide)
      (by intro r hr; simp [dpFrame] at hr; rw [DpBoot.folds_len]; rcases hr with rfl | rfl | rfl <;> decide)
    have h9 := keep_dataAt h8 hu9_fr (by rw [DpBoot.folds_len]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.folds_len]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_tab_t : DataAt DpBoot.tables 0xff4a40 t := by
    have h9 := keep_dataAt hd_ro8 hu9_fr (by rw [DpBoot.table_bytes]; decide)
      (by intro r hr; simp at hr; rcases hr with rfl; rw [DpBoot.table_bytes]; decide)
    exact fun i hi => (ht_mem _).trans (h9 i hi)
  have hd_fix_t : DataAt DpBoot.fixedTail 0xffcf70 t := fun i hi => (ht_mem _).trans (hd_fix9 i hi)
  have hro_t : RodataAt t := by
    change DataAt verifyData RO_FOLD_ODD t
    rw [DpBoot.original]
    have hft := joinData hd_fl_t hd_tab_t (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len])
    exact joinData hft hd_fix_t (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
      (by rw [List.length_append, DpBoot.folds_len, DpBoot.table_bytes])
  have htot : Steps verifyImage s0 103277 103277 t := by
    have hc0 : copySteps 260 = 669 := by decide
    have hc1 : copySteps 6 = 41 := by decide
    have hc2 : copySteps 438 = 1121 := by decide
    exact Steps.of_eq ((((((((((st0.trans st1).trans st1j).trans st2).trans st3).trans st3j).trans st4).trans st5).trans st5j).trans st6).trans st7 |>.trans st8 |>.trans st9 |>.trans st10)
      (by rw [hc0, hc1, hc2]) (by rw [hc0, hc1, hc2])
  have hpk_t : PkInMem t pk := by
    refine ⟨(hfr_all 32#64 (by decide)).trans hpk0.1, (hfr_all 40#64 (by decide)).trans hpk0.2⟩
  have hmsg_t : MsgInMem t msg := fun i hi =>
    (hfr_all _ (by simp; omega)).trans (hmsg0 i hi)
  have hsig_t : readBuffer t 80 2753 = sig := by
    refine Eq.trans ?_ hsig0
    unfold readBuffer
    apply congrArg (BitVec.ofNat (8 * 2753))
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfr_all.getByte (by decide)]
    intro rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    subst hrng
    have hj' := Finset.mem_range.mp hj
    rw [bv_ofNat_toNat_of_lt (by omega)]
    left; omega
  have hzero_t : ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := fun a lo hi =>
    (hfr_all a (by simp; omega)).trans (hzero0 a lo (by unfold packedBase; omega))
  exact ⟨t, htot, rfl, rfl, rfl, hpk_t, hmsg_t, hsig_t, hro_t, hd_pool_t, hzero_t⟩

end Survive
end ShrincsGolfCandidate.S2769.Machine
