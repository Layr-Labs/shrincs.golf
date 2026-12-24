-- Modified 2026-12-23. Compact verifier boot wave: copy pool + tables, decode FoldStream,
-- run RankBoot.sg_install, then jump to VF_PC_unpack_sig (71,712 steps/cycles).
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.Machine.DpWaveBoot
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

namespace Survive

open NttBoot (W)
open DpWaveBoot (copyHelper copyHelper_run
  verifyPreCall1 verifyPreCall2 verifyPreFold verifyPostBlock)

private theorem verifyBootCode_eq : verifyBootCode = DpWaveBoot.verifyBootCode := rfl

private theorem verifyTables_eq : verifyTables = DpBoot.tables := by
  have h0 : verifyData = FoldStream.dst ++ DpBoot.tables ++ DpBoot.fixedTail := DpBoot.original
  rw [verifyTables, h0, List.append_assoc,
    show 3504 = FoldStream.dst.length from FoldStream.dst_len.symm,
    List.drop_left,
    show 34096 = DpBoot.tables.length from DpBoot.table_bytes.symm,
    List.take_left]

private theorem verifySgCompact_eq : verifySgCompact = RankBoot.sgCompact := by
  have hm : (verifyData.drop 37600).take 16 = RankBoot.masks := by decide +kernel
  have hlim : (verifyData.drop 47904).take 8 = RankBoot.Tail.limit := by decide +kernel
  have hinfo : (verifyData.drop 48608).take 576 = RankBoot.Tail.infoBlock := by decide +kernel
  have hrounds : (verifyData.drop 49320).take 120 = RankBoot.Tail.rounds := by decide +kernel
  have hdivs : ((List.range 43).flatMap fun i => (verifyData.drop (47920 + 16 * i)).take 4) ++
      List.replicate 4 (0#8) = RankBoot.serial RankBoot.Tail.divCells := by decide +kernel
  simp only [verifySgCompact, RankBoot.sgCompact, RankBoot.CwGen.packet,
    RankBoot.Tail.packed, hm, hlim, hinfo, hrounds, ← hdivs, List.append_assoc]

private theorem verifyCompactDisk_eq : verifyCompactDisk = DpWaveBoot.verifyCompactDisk := by
  simp only [verifyCompactDisk, DpWaveBoot.verifyCompactDisk, verifyTables_eq, verifySgCompact_eq,
    FoldStream.src]

private theorem codeAt_vboot : CodeAt verifyImage 0x34d4#64 DpWaveBoot.verifyBootCode :=
  codeAt_verifyBoot

private theorem codeAt_copy : CodeAt verifyImage 0x34d4#64 copyHelper :=
  CodeAt.sub codeAt_vboot 0 6 (by decide)

private theorem codeAt_vpre1 : CodeAt verifyImage 0x34ec#64 (DpWaveBoot.verifyPre.take 6) :=
  CodeAt.sub codeAt_vboot 6 6 (by decide)

private theorem codeAt_vpre2 : CodeAt verifyImage 0x3504#64 ((DpWaveBoot.verifyPre.drop 6).take 5) :=
  CodeAt.sub codeAt_vboot 12 5 (by decide)

private theorem codeAt_vpreFold : CodeAt verifyImage 0x3518#64 (DpWaveBoot.verifyPre.drop 11) :=
  CodeAt.sub codeAt_vboot 17 3 (by decide)

private theorem codeAt_vfold : CodeAt verifyImage 0x3524#64 FoldStream.bodyCode :=
  CodeAt.sub codeAt_vboot 20 8 (by decide)

private theorem codeAt_vrank : CodeAt verifyImage 0x3544#64 RankBoot.sgCode :=
  CodeAt.sub codeAt_vboot 28 117 (by decide)

private theorem codeAt_vpost : CodeAt verifyImage 0x3718#64 DpWaveBoot.verifyPost :=
  CodeAt.sub codeAt_vboot 145 4 (by decide)

private theorem copy_data_words {s t : MachineState} {src dst n : Nat} {data : List Byte}
    (hlen : data.length = 8 * n) (hsrc : DataAt data src s)
    (hw : ∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) :
    DataAt data dst t := by
  intro i hi
  rw [hlen] at hi
  exact (hw i (by omega)).trans (hsrc i (by rw [hlen]; exact hi))

/-- Execute the compact verifier boot wave:
    `jal 0x34ec` (1) + `copy pool` (6+22511) + `copy tables` (5+21311) +
    `FoldStream.run` (3+3504) + `RankBoot.sg_install` (24367) + `verifyPost` (4) = 71,712. -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2753) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 71712 71712 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2753 = sig ∧ RodataAt t ∧
      DataAt PairedDisk.pool diskBase t ∧
      ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  obtain ⟨hpc, hsp, hpk, hmsg, hsig, hro, hzero⟩ := verify_init msg pk sig
  let s := initialState vfSub .verify (msg, pk, sig)
  -- Split verifyCompactDisk at compactDiskBase = 0xfee450
  rw [verifyCompactDisk_eq] at hro
  unfold DpWaveBoot.verifyCompactDisk at hro
  rw [List.append_assoc, List.append_assoc] at hro
  obtain ⟨d_pool0, hro1⟩ := DpBoot.split_data (b := 0xff7100) hro
    (by rw [PairedDisk.pool_len]) (by rw [PairedDisk.pool_len])
  obtain ⟨d_tab0, hro2⟩ := DpBoot.split_data (b := 0xfff630) hro1
    (by rw [DpBoot.table_bytes]) (by rw [DpBoot.table_bytes])
  obtain ⟨d_fold0, d_rank0⟩ := DpBoot.split_data (b := 0xfffb20) hro2
    (by rw [FoldStream.src_len]) (by rw [FoldStream.src_len])
  -- 0. Entry jump at 0x1000 -> 0x34ec (1 step)
  have s0 : Steps verifyImage s 1 1 (s.setPC 0x34ec#64) := by
    have hf : fetch verifyImage s = some (.base (.JAL .x0 9452#21)) :=
      (CodeAt.fetch_at codeAt_entry 0 verifyEntryJal rfl s hpc).trans rfl
    exact Steps.step hf
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
          rw [show s.pc = 4096#64 from hpc]; rfl)
      (Steps.refl _)
  -- 1. verifyPreCall1 (6 steps) -> copy_pool (22,511 steps)
  let s1 := verifyPreCall1.res.toState (s.setPC 0x34ec#64)
  have st1 := symRun_sound verifyPreCall1 codeAt_vpre1 (s.setPC 0x34ec#64) rfl trivial
  obtain ⟨s2, st2, p2, s2_8, _, _, w_pool, m2⟩ :=
    copyHelper_run codeAt_copy 4502 (s := s1) (src := 0xfee450) (dst := 0xfe9cc0)
      rfl (by rw [show s1.getReg .x8 = (s.setPC 0x34ec#64).getReg .x2 from rfl,
        MachineState.getReg_setPC, hsp])
      rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d_pool2 : DataAt PairedDisk.pool 0xfe9cc0 s2 :=
    copy_data_words (by rw [PairedDisk.pool_len]) d_pool0 w_pool
  -- 2. verifyPreCall2 (5 steps) -> copy_tables (21,311 steps)
  let s3 := verifyPreCall2.res.toState s2
  have st3 := symRun_sound verifyPreCall2 codeAt_vpre2 s2 (by
    rw [p2, show s1.getReg .x1 = 0x3504#64 from rfl]; decide) trivial
  obtain ⟨s4, st4, p4, s4_8, _, _, w_tab, m4⟩ :=
    copyHelper_run codeAt_copy 4262 (s := s3) (src := 0xff7100) (dst := 0xff4a40)
      rfl s2_8 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d_tab3 : DataAt DpBoot.tables 0xff7100 s3 :=
    DpBoot.keep_data d_tab0 (fun a ha _ => m2 a (by simp; omega))
      (by rw [DpBoot.table_bytes]; decide)
  have d_tab4 : DataAt DpBoot.tables 0xff4a40 s4 :=
    copy_data_words (n := 4262) (by rw [DpBoot.table_bytes]) d_tab3 w_tab
  -- 3. verifyPreFold (3 steps) -> FoldStream.run (3,504 steps)
  let s5 := verifyPreFold.res.toState s4
  have st5 := symRun_sound verifyPreFold codeAt_vpreFold s4 (by
    rw [p4, show s3.getReg .x1 = 0x3518#64 from rfl]; decide) trivial
  have d_fold5 : DataAt FoldStream.src 0xfff630 s5 :=
    DpBoot.keep_data d_fold0 (fun a ha _ => (m4 a (by simp; omega)).trans (m2 a (by simp; omega)))
      (by rw [FoldStream.src_len]; decide)
  obtain ⟨s6, st6, p6, _, _, d_fold6, m6⟩ :=
    FoldStream.run (s := s5) codeAt_vfold rfl (show s5.getReg .x8 = W FoldStream.tape from s4_8) rfl
      (by change s4.getReg .x8 + 438#64 = _; rw [s4_8]; rfl) d_fold5
  -- 4. RankBoot.sg_install (24,367 steps)
  have d_rank6 : DataAt RankBoot.sgCompact 0xfffb20 s6 :=
    DpBoot.keep_data d_rank0
      (fun a ha _ => (m6 a (by simp; omega)).trans ((m4 a (by simp; omega)).trans (m2 a (by simp; omega))))
      (by rw [RankBoot.sgCompact_len]; decide)
  obtain ⟨s7, st7, p7, d_tail7, m7⟩ :=
    RankBoot.sg_install codeAt_vrank (by rw [p6]; rfl) d_rank6
  -- 5. verifyPost (4 steps) -> VF_PC_unpack_sig (0x2210)
  let t := verifyPostBlock.res.toState s7
  have st8 := symRun_sound verifyPostBlock codeAt_vpost s7 (by rw [p7]; rfl) trivial
  -- Combined memory frame outside [0xfe9cc0, 0x1000000)
  have frame : ∀ a : Word, a.toNat < 0xfe9cc0 → t.getMem a = s.getMem a := by
    intro a ha
    exact (m7 a (by simp; omega)).trans
      ((m6 a (by simp [FoldStream.start]; omega)).trans
        ((m4 a (by simp; omega)).trans (m2 a (by simp; omega))))
  have d_pool_t : DataAt PairedDisk.pool 0xfe9cc0 t :=
    DpBoot.keep_data d_pool2
      (fun a _ hb => by
        rw [PairedDisk.pool_len] at hb
        exact (m7 a (by simp; omega)).trans
          ((m6 a (by simp [FoldStream.start]; omega)).trans (m4 a (by simp; omega))))
      (by rw [PairedDisk.pool_len]; decide)
  have d_fold_t : DataAt FoldStream.dst 0xff3c90 t :=
    DpBoot.keep_data d_fold6
      (fun a _ hb => by rw [FoldStream.dst_len] at hb; exact m7 a (by simp; omega))
      (by rw [FoldStream.dst_len]; decide)
  have d_tab_t : DataAt DpBoot.tables 0xff4a40 t :=
    DpBoot.keep_data d_tab4
      (fun a _ hb => by
        rw [DpBoot.table_bytes] at hb
        exact (m7 a (by simp; omega)).trans (m6 a (by simp [FoldStream.start]; omega)))
      (by rw [DpBoot.table_bytes]; decide)
  have hro_t : RodataAt t := by
    change DataAt verifyData 0xff3c90 t
    rw [DpBoot.original]
    have hft := NttBoot.joinData d_fold_t d_tab_t (by rw [FoldStream.dst_len]) (by rw [FoldStream.dst_len])
    exact NttBoot.joinData hft d_tail7
      (by rw [List.length_append, show DpBoot.folds.length = 3504 from FoldStream.dst_len, DpBoot.table_bytes])
      (by rw [List.length_append, show DpBoot.folds.length = 3504 from FoldStream.dst_len, DpBoot.table_bytes])
  refine ⟨t, Steps.of_eq (((((((s0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6).trans (st7.trans st8))
    (by decide) (by decide), rfl, rfl, rfl, ?_, ?_, ?_, hro_t, d_pool_t, ?_⟩
  · exact ⟨(frame _ (by decide)).trans hpk.1, (frame _ (by decide)).trans hpk.2⟩
  · intro i hi
    exact (frame _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmsg i hi)
  · have hkeep : readBuffer t 80 2753 = readBuffer s 80 2753 := by
      unfold readBuffer
      apply congrArg (BitVec.ofNat (8 * 2753))
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hm : MemEqOutside [(0xfe9cc0, 2 ^ 64)] s t := fun a ha =>
        frame a (by
          have h := ha _ (List.mem_singleton_self ..)
          have hb := a.isLt
          omega)
      rw [hm.getByte (by decide)]
      intro rng hrng
      simp only [List.mem_singleton] at hrng; subst hrng
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact hkeep.trans hsig
  · intro a lo hi
    exact (frame a (by omega)).trans (hzero a lo (by unfold compactDiskBase; omega))

end Survive
end ShrincsGolfCandidate.S2769.Machine
