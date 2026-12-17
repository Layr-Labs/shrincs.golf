-- Restore the signer suffix via LZ0 + FoldGen + DP synthesizer + RankCwGen + in-place LZ0.
import ShrincsGolfCandidate.Match.Machine.DpJoin

/-! # Restore the signer suffix before installing the transform tables -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {s t : MachineState} {pre : List Byte}

def disk : List Byte :=
  Lz0Data.preBytes ++ (FoldGen.sgDesc ++ (RankBoot.masks ++ (RankBoot.CwGen.packet ++ Lz0Data.restBytes)))

theorem disk_len : disk.length = 2400 := by
  simp only [disk, List.length_append, Lz0Data.preBytes_len, FoldGen.sgDesc_length,
    RankBoot.masks_len, RankBoot.CwGen.packet_len, Lz0Data.restBytes_len]

abbrev synthSteps := 233639
abbrev synthCycles := 238769

/-- Both scratch and reconstructed data are below the unchanged tail.
The original last eight bytes of the padded NTT table remain zero. -/
theorem restore (h : Schedule im) (hp : s.pc = 0x7f7c) (hr : s.getReg .x2 = W 0xfff6a0)
    (empty : Blank s) (ld : DataAt disk 0xfff6a0 s)
    (hpre : pre = Lz0.evalOps [] Lz0Data.preOps) :
    ∃ t, Steps im s synthSteps synthCycles t ∧ t.pc = 0x7a44 ∧
      t.getReg .x2 = W 0xff2970 ∧ t.getMem (W (0xfe05f0 + 74616)) = 0#64 ∧
      DataAt (pre ++ folds ++ tables ++ fixedTail) 0xff2970 t ∧
      MemEqOutside [(0xfe05f0, 0x1000000)] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hpm := Lz0Data.pre_meta
  have hrm := Lz0Data.rest_meta
  have size : pre.length = 4896 := by rw [hpre, hpm.2.2.2.1]
  have len : (pre ++ folds).length = 8400 := by rw [List.length_append, size, folds_len]
  -- Split the 2400-byte disk image at 0xfff6a0
  rw [disk] at ld
  obtain ⟨dPre, ld1⟩ := split_data (b := 0xfffca0) ld (by rw [Lz0Data.preBytes_len]) (by rw [Lz0Data.preBytes_len])
  obtain ⟨dDesc, ld2⟩ := split_data (b := 0xfffcd0) ld1 (by rw [FoldGen.sgDesc_length]) (by rw [FoldGen.sgDesc_length])
  obtain ⟨dMask, ld3⟩ := split_data (b := 0xfffce0) ld2 (by rw [RankBoot.masks_len]) (by rw [RankBoot.masks_len])
  obtain ⟨dPkt, dRest⟩ := split_data (b := 0xfffe40) ld3 (by rw [RankBoot.CwGen.packet_len]) (by rw [RankBoot.CwGen.packet_len])
  -- 1. copy_prefix: LZ0 preBytes + FoldGen odd1/even + scratch 0 = 1
  obtain ⟨u, su, up, ur, ud, uz, pad, pref, um⟩ := copy_prefix h hp hr empty dPre dDesc
  rw [← hpre] at pref
  change DataAt (pre ++ folds) 0xff2970 u at pref
  -- 2. tables_run: DP tables at 0xff4a40..0xffcf70
  obtain ⟨v, uv, vp, vd, vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0, 0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch]; omega)).trans (um x (by simp [scratch]; omega))
  have padOk : v.getMem (W (0xfe05f0 + 74616)) = 0#64 := by
    refine (vm _ ?_).trans ((um _ ?_).trans (empty _ (by decide) (by decide))) <;>
      simp [scratch, W]
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  -- 3. rankHeadBlock (2 steps): x8 = 0xfffcd0
  have sv1 : Steps im v 2 2 (rankHeadBlock.res.toState v) := symRun_sound rankHeadBlock h.rankHead v vp trivial
  let v1 := rankHeadBlock.res.toState v
  have hv1_mem : ∀ q, v1.getMem q = v.getMem q := SymState.memEq_of_nil rfl v _
  have hv1_mask : DataAt RankBoot.masks 0xfffcd0 v1 :=
    keep_data dMask (fun x hx _ => (hv1_mem x).trans (together x (by simp; omega))) (by rw [RankBoot.masks_len]; decide)
  have hv1_pkt : DataAt RankBoot.CwGen.packet 0xfffce0 v1 :=
    keep_data dPkt (fun x hx _ => (hv1_mem x).trans (together x (by simp; omega))) (by rw [RankBoot.CwGen.packet_len]; decide)
  -- 4. RankBoot.CwGen.cw_install_core (23389 steps): masks + ranks at 0xffcf70..0xfff7b0
  obtain ⟨w1, sw1, hw1_pc, hw1_mask, hw1_ranks, hw1_fr, hw1_x8, hw1_x9⟩ :=
    RankBoot.CwGen.cw_install_core h.rankCore (src := 0xfffce0) rfl (by decide) (by decide) (by decide)
      rfl hv1_mask hv1_pkt
  change DataAt RankBoot.masks 0xffcf70 w1 at hw1_mask
  change DataAt RankBoot.ranks 0xffcf80 w1 at hw1_ranks
  have hw1_pc' : w1.pc = 0x7f60#64 := by rw [hw1_pc]; rfl
  -- 5. restCallBlock (4 steps): x1 = 0x7f70, x10 = 0xfffe46, x11 = 0xfff7b0, x12 = 0x1000000, pc = 0x7fd8
  have sw2 : Steps im w1 4 4 (restCallBlock.res.toState w1) := symRun_sound restCallBlock h.restCall w1 hw1_pc' trivial
  let w2 := restCallBlock.res.toState w1
  have hw2_mem : ∀ q, w2.getMem q = w1.getMem q := SymState.memEq_of_nil rfl w1 _
  have hw2_10 : w2.getReg .x10 = W 0xfffe46 := by
    change w1.getReg .x8 + 6#64 = W 0xfffe46; rw [hw1_x8]; rfl
  have hw2_11 : w2.getReg .x11 = W 0xfff7b0 := by
    change w1.getReg .x9 = W 0xfff7b0; exact hw1_x9
  have hw2_rest_disk : DataAt Lz0Data.restBytes 0xfffe40 w2 :=
    keep_data dRest (fun x hx _ => (hw2_mem x).trans ((hw1_fr x (by simp; omega)).trans ((hv1_mem x).trans (together x (by simp; omega)))))
      (by rw [Lz0Data.restBytes_len]; decide)
  have hw2_rest_all : Lz0.BytesAt w2 0xfffe40 Lz0Data.restBytes :=
    Lz0.dataAt_to_bytesAt hw2_rest_disk (by decide) (by rw [Lz0Data.restBytes_len]) (by rw [Lz0Data.restBytes_len]; decide)
  have hw2_rest_src : Lz0.BytesAt w2 0xfffe46 (Lz0.encOps Lz0Data.restOps) := fun i hi => by
    have h' := hw2_rest_all (6 + i) (by rw [Lz0Data.restBytes, List.length_append, List.length_replicate]; omega)
    rw [show 0xfffe40 + (6 + i) = 0xfffe46 + i by omega] at h'
    simpa [Lz0Data.restBytes, show (List.replicate 6 (0 : Byte)).length = 6 from rfl,
      Nat.add_comm 6 i] using h'
  -- 6. lz0_sub_run IN-PLACE on restOps: 0xfffe46 -> 0xfff7b0..0x1000000
  obtain ⟨w3, sw3, hw3_pc, hw3_bytes, hw3_fr, -, -, -⟩ :=
    lz0_sub_run h.lz0 Lz0Data.restOps 0xfffe46 0xfff7b0 hrm.1 hrm.2.1
      (by rw [hrm.2.2.1]; decide) (by rw [hrm.2.2.2.1]; decide) hw2_rest_src rfl hw2_10 hw2_11
      (by rw [hrm.2.2.2.1]; rfl)
  rw [hrm.2.2.2.2] at sw3
  rw [hrm.2.2.2.1] at hw3_fr
  have hw3_pc' : w3.pc = 0x7f70#64 := by rw [hw3_pc, show w2.getReg .x1 = 0x7f70#64 from rfl]; rfl
  have hw3_out : MemEqOutside [(0xfff7b0, 0x1000000)] w2 w3 := fun k hk => by
    simp only [List.mem_singleton, forall_eq] at hk
    exact hw3_fr.mem k (by omega)
  have hw3_rest : DataAt RankBoot.rest 0xfff7b0 w3 := by
    rw [RankBoot.rest, ← Lz0Data.rest_eq]
    exact Lz0.bytesAt_to_dataAt hw3_bytes (by decide) (by rw [hrm.2.2.2.1]) (by rw [hrm.2.2.2.1]; decide)
  -- 7. handoffBlock (3 steps): x2 = 0xff2970, pc = 0x7a44
  have sw4 : Steps im w3 3 3 (handoffBlock.res.toState w3) := symRun_sound handoffBlock h.handoff w3 hw3_pc' trivial
  let w4 := handoffBlock.res.toState w3
  have hw4_mem : ∀ q, w4.getMem q = w3.getMem q := SymState.memEq_of_nil rfl w3 _
  -- Combine frames v -> w3
  have hfr_vw3 : MemEqOutside [(0xffcf70, 0x1000000)] v w3 := fun k hk => by
    simp only [List.mem_singleton, forall_eq] at hk
    exact (hw3_out k (by simp; omega)).trans ((hw2_mem k).trans ((hw1_fr k (by simp; omega)).trans (hv1_mem k)))
  have frame : MemEqOutside [(0xfe05f0, 0x1000000)] s w4 := fun k hk => by
    simp only [List.mem_singleton, forall_eq] at hk
    exact (hw4_mem k).trans ((hfr_vw3 k (by simp; omega)).trans (together k (by simp; omega)))
  -- Combine DataAt at w4
  have saved : DataAt (pre ++ folds ++ tables) 0xff2970 w4 := by
    apply keep_data r _ (by rw [List.length_append, len, table_bytes]; decide)
    intro x _ hi
    rw [List.length_append, len, table_bytes] at hi
    exact (hw4_mem x).trans (hfr_vw3 x (by simp; omega))
  have w4_mask : DataAt RankBoot.masks 0xffcf70 w4 :=
    keep_data hw1_mask (fun x _ hi => by
      rw [RankBoot.masks_len] at hi
      exact (hw4_mem x).trans ((hw3_out x (by simp; omega)).trans (hw2_mem x))) (by rw [RankBoot.masks_len]; decide)
  have w4_ranks : DataAt RankBoot.ranks 0xffcf80 w4 :=
    keep_data hw1_ranks (fun x _ hi => by
      rw [RankBoot.ranks_len] at hi
      exact (hw4_mem x).trans ((hw3_out x (by simp; omega)).trans (hw2_mem x))) (by rw [RankBoot.ranks_len]; decide)
  have w4_rest : DataAt RankBoot.rest 0xfff7b0 w4 :=
    keep_data hw3_rest (fun x _ _ => hw4_mem x) (by rw [RankBoot.rest_len]; decide)
  have w4_tail : DataAt fixedTail 0xffcf70 w4 := by
    rw [RankBoot.orig]
    have r2 := joinData w4_ranks w4_rest (by rw [RankBoot.ranks_len]) (by rw [RankBoot.ranks_len])
    exact joinData w4_mask r2 (by rw [RankBoot.masks_len]) (by rw [RankBoot.masks_len])
  have all_data := joinData saved w4_tail (by rw [List.length_append, len, table_bytes])
    (by rw [List.length_append, len, table_bytes])
  exact ⟨w4, (((((su.trans uv).trans sv1).trans sw1).trans sw2).trans sw3).trans sw4,
    rfl, rfl, (hw4_mem _).trans ((hfr_vw3 _ (by simp [W])).trans padOk), all_data, frame⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
