import ShrincsGolfCandidate.Match.Machine.S54BootDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, wire loop): one 27-instruction loop stores the 133 chain slots of the verifier's unpacker; the code behind it moved down by 9,228 bytes.
-- Modified 2026-12-16 (Yukon, route loop): one table-driven loop (39 instructions, 576-byte table that boot moves below the fold tables) replaces the verifier's four path routes; the code behind it moved down by 13,292 bytes.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.

/-! # Verify Boot Synthesizer Proof (`S54BootVf`)

Proves `verify_start` and `verify_start_init` for the boot-synthesized `verifyImage`
(`35,500 B` = `4,891` code words + `15,936 B` `.data` at `0xffc1c0`; boot synthesis saved `192,136 B`, the shared scan `19,168 B`, the chain loop `9,228 B`, the route loop `13,272 B`, the relink `2,544 B`):
1. `entryCode` (`0x1000`) jumps to `VF_PC_boot` (`0x5ad8`) in `1` cycle (`ra = 0x1004`).
2. `vfCopyCode` (`17w`, one loop body used twice) first moves the route table (`576 B`) from
   `[0xfffdb0 .. 0xfffff0)` down to `[0xfccf80 .. 0xfcd1c0)`, then `fold_odd ++ fold_even` (`3,504 B`)
   from `[0xffc1c0 .. 0xffcf70)` down to `[0xfcd1c0 .. 0xfcdf70)`; both sources are zeroed (`3,074` cycles).
3. `vfDpCode` (`65w` = `BootDp.dpPreCode`) synthesizes all 4 palindromic DP tables (`192,512 B`)
   into `[0xfcdf70 .. 0xffcf70)` via `BootDp.dp_all_run` in `≤ 115,041` cycles.
4. `vfCleanupCode` (`19w`) restores `x1 = 0x1004`, `x2 = 0xfa0000`, zeroes all touched temporaries,
   and jumps to `VF_PC_unpack_sig` (`0x224c`) in `19` cycles (`≤ 118,135` cycles total).

Strictly kernel-typechecked (no `debug.skipKernelTC`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54BootVf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.BootNtt (W)
open ShrincsGolfCandidate.S2769.Machine.BootDp
open ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.S2795.Machine.Specs (PkInMem MsgInMem)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


private def entryCode : List (BitVec 32) := [0x2d9040ef#32]
private abbrev vfCopyInitCode : List (BitVec 32) := vfCopyCode.take 5
private abbrev vfCopyStepCode : List (BitVec 32) := (vfCopyCode.drop 5).take 6
private abbrev vfCopyTestCode : List (BitVec 32) := (vfCopyCode.drop 11).take 3
private abbrev vfCopyAgainCode : List (BitVec 32) := (vfCopyCode.drop 14).take 3

shrincs_block surviveEntry := symRun {} entryCode VF_PC_vf_start 1
shrincs_block vfCopyInitBlock := symRun {} vfCopyInitCode 0x5ad8#64 5
shrincs_block vfCopyTestBlock := symRun {} vfCopyTestCode 0x5b04#64 3
shrincs_block vfCopyAgainBlock := symRun {} vfCopyAgainCode 0x5b10#64 3
shrincs_block vfCleanupBlock := symRun {} vfCleanupCode 0x5c20#64 19

private theorem vfCopyStep_eq_sg : vfCopyStepCode = sgCopyStepCode := by decide

private theorem vfDp_eq_dpPre : vfDpCode = dpPreCode := by decide

/-- One pass of the copy loop: `BootDp.copy_zero_loop_run`, with the three registers after it. -/
private theorem copy_pass {im : Image} {loopPc : Word}
    (hcode : CodeAt im loopPc sgCopyStepCode)
    (src0 dst0 count : Nat)
    (hs8 : src0 % 8 = 0) (hd8 : dst0 % 8 = 0)
    (hshi : src0 + 8 * count ≤ MEMORY_BYTES)
    (hdlo : dst0 + 8 * count ≤ src0) :
    ∀ (rem i : Nat) (s : MachineState),
      1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x5 = W (src0 + 8 * i) →
      s.getReg .x6 = W (src0 + 8 * count) →
      s.getReg .x7 = W (dst0 + 8 * i) →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧
        t.pc = loopPc + 4 * 6 ∧
        t.getReg .x5 = W (src0 + 8 * count) ∧
        t.getReg .x6 = W (src0 + 8 * count) ∧
        t.getReg .x7 = W (dst0 + 8 * count) ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dst0 + 8 * j)) = s.getMem (W (src0 + 8 * j))) ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (src0 + 8 * j)) = 0#64) ∧
        MemEqOutside [(dst0 + 8 * i, dst0 + 8 * count), (src0 + 8 * i, src0 + 8 * count)] s t := by
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp ht0 ht1 ht2
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hoblig : sgCopyStepBlock.res.obligs s := by
      simp only [Result.obligs, sgCopyStepBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2]
      have ha1 : accessValid (W (src0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      have ha2 : accessValid (W (dst0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      simp [ha1, ha2]
    let u := sgCopyStepBlock.res.st.toState s (sgCopyStepBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 6 6 u := symRun_reloc sgCopyStepBlock (by decide) hcode s hp hoblig
    have hne_addr : W (src0 + 8 * i) ≠ W (dst0 + 8 * i) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at this; omega
    have hu_dst : u.getMem (W (dst0 + 8 * i)) = s.getMem (W (src0 + 8 * i)) := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_neg hne_addr.symm, if_pos rfl, ↓reduceIte]
    have hu_src : u.getMem (W (src0 + 8 * i)) = 0#64 := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_pos rfl]
      rfl
    have hu_out : MemEqOutside [(dst0 + 8 * i, dst0 + 8 * (i + 1)),
                                (src0 + 8 * i, src0 + 8 * (i + 1))] s u := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      simp only [sgCopyStepBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht0]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64)] at h2; omega
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht2]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at h1; omega
    have hu_t0 : u.getReg .x5 = W (src0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht0]
      rw [bv_ofNat_add]; apply congrArg W; omega
    have hu_t1 : u.getReg .x6 = W (src0 + 8 * count) := by
      simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, ht1]
    have hu_t2 : u.getReg .x7 = W (dst0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht2]
      rw [bv_ofNat_add]; apply congrArg W; omega
    cases rem' with
    | zero =>
      have hlast : src0 + 8 * i + 8 = src0 + 8 * count := by omega
      have hbr : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = false := by
        rw [bv_ofNat_add, hlast, bne_self_eq_false]
      have hupc : u.pc = loopPc + 4 * 6 := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hbr]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, ?_, hu_t1, ?_, ?_, ?_, ?_⟩
      · rw [hu_t0]; apply congrArg W; omega
      · rw [hu_t2]; apply congrArg W; omega
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_dst
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_src
      · intro a ha
        apply hu_out a
        intro rng hr
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega
    | succ rem'' =>
      have hne_loop : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true := by
        rw [bne_iff_ne, bv_ofNat_add]
        exact WDp.ofNat_ne (by omega) (by omega) (by omega)
      have hupc : u.pc = loopPc := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne_loop]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      obtain ⟨t, hrun_ih, htpc, ht5, ht6, ht7, htdst, htsrc, htout⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu_t0 hu_t1 hu_t2
      refine ⟨t, Steps.of_eq (hrun.trans hrun_ih) (by omega) (by omega), htpc, ht5, ht6, ht7, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (dst0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (dst0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_dst
        · have hs_src : u.getMem (W (src0 + 8 * j)) = s.getMem (W (src0 + 8 * j)) := by
            apply hu_out
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htdst j (by omega) hj2, hs_src]
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (src0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (src0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_src
        · exact htsrc j (by omega) hj2
      · intro a ha
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        have hout_u : u.getMem a = s.getMem a := by
          apply hu_out a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        have hout_t : t.getMem a = u.getMem a := by
          apply htout a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        exact hout_t.trans hout_u

/-- `vf_copy_run`: executes `vfCopyCode` at `0x5ad8`. The loop body runs twice: it first moves the route
table `[0xfffdb0..0xfffff0)` down to `[0xfccf80..0xfcd1c0)`, then the fold tables `[0xffc1c0..0xffcf70)`
down to `[0xfcd1c0..0xfcdf70)`; both sources are zeroed. -/
theorem vf_copy_run {s : MachineState} (hp : s.pc = VF_PC_boot) :
    ∃ t, Steps verifyImage s 3074 3074 t ∧ t.pc = 0x5b1c#64 ∧
      (∀ j < 72, t.getMem (W (0xfccf80 + 8 * j)) = s.getMem (W (0xfffdb0 + 8 * j))) ∧
      (∀ j < 72, t.getMem (W (0xfffdb0 + 8 * j)) = 0#64) ∧
      (∀ j < 438, t.getMem (W (0xfcd1c0 + 8 * j)) = s.getMem (W (0xffc1c0 + 8 * j))) ∧
      (∀ j < 438, t.getMem (W (0xffc1c0 + 8 * j)) = 0#64) ∧
      MemEqOutside [(0xfccf80, 0xfcdf70), (0xffc1c0, 0xffcf70), (0xfffdb0, 0xfffff0)] s t := by
  have hcCopy : CodeAt verifyImage VF_PC_boot vfCopyCode := by
    have hsub := CodeAt.sub codeAt_boot 0 17 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 0).take 17 = vfCopyCode := by
      rw [vfBootCode, List.drop_zero, List.append_assoc, List.take_left' vfCopyCode_length]
    have heq0 : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = VF_PC_boot := rfl
    rwa [heq0, htake] at hsub
  have hcInit : CodeAt verifyImage 0x5ad8#64 vfCopyInitCode :=
    CodeAt.sub hcCopy 0 5 (by rw [vfCopyCode_length]; decide)
  have hcStep : CodeAt verifyImage 0x5aec#64 sgCopyStepCode := by
    rw [← vfCopyStep_eq_sg]
    exact CodeAt.sub hcCopy 5 6 (by rw [vfCopyCode_length]; decide)
  have hcTest : CodeAt verifyImage 0x5b04#64 vfCopyTestCode :=
    CodeAt.sub hcCopy 11 3 (by rw [vfCopyCode_length]; decide)
  have hcAgain : CodeAt verifyImage 0x5b10#64 vfCopyAgainCode :=
    CodeAt.sub hcCopy 14 3 (by rw [vfCopyCode_length])
  -- the three pointers
  let u := vfCopyInitBlock.res.toState s
  have hrunI : Steps verifyImage s 5 5 u :=
    symRun_sound vfCopyInitBlock hcInit s hp (by simp [Result.obligs, vfCopyInitBlock.res, Oblig.all])
  have hu_mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  -- first pass: the route table
  obtain ⟨a1, hrun1, ha1pc, ha1x5, _, ha1x7, ha1dst, ha1src, ha1out⟩ :=
    copy_pass hcStep 0xfffdb0 0xfccf80 72 (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      72 0 u (by decide) rfl rfl rfl rfl rfl
  let b1 := vfCopyTestBlock.res.toState a1
  have hrunT1 : Steps verifyImage a1 3 3 b1 :=
    symRun_sound vfCopyTestBlock hcTest a1 (ha1pc.trans rfl) (by simp [Result.obligs, vfCopyTestBlock.res, Oblig.all])
  have hb1_mem : ∀ a, b1.getMem a = a1.getMem a := SymState.memEq_of_nil rfl a1 _
  have hb1pc : b1.pc = 0x5b10#64 := by
    show vfCopyTestBlock.res.pc.eval a1 = 0x5b10#64
    simp only [vfCopyTestBlock.res, E.eval, CmpOp.eval, ha1x5]
    decide
  let c1 := vfCopyAgainBlock.res.toState b1
  have hrunA : Steps verifyImage b1 3 3 c1 :=
    symRun_sound vfCopyAgainBlock hcAgain b1 hb1pc (by simp [Result.obligs, vfCopyAgainBlock.res, Oblig.all])
  have hc1_mem : ∀ a, c1.getMem a = b1.getMem a := SymState.memEq_of_nil rfl b1 _
  have hc1x7 : c1.getReg .x7 = W (0xfcd1c0 + 8 * 0) := (show c1.getReg .x7 = a1.getReg .x7 from rfl).trans (ha1x7.trans rfl)
  -- second pass: the fold tables
  obtain ⟨a2, hrun2, ha2pc, ha2x5, _, _, ha2dst, ha2src, ha2out⟩ :=
    copy_pass hcStep 0xffc1c0 0xfcd1c0 438 (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      438 0 c1 (by decide) rfl rfl rfl rfl hc1x7
  let b2 := vfCopyTestBlock.res.toState a2
  have hrunT2 : Steps verifyImage a2 3 3 b2 :=
    symRun_sound vfCopyTestBlock hcTest a2 (ha2pc.trans rfl) (by simp [Result.obligs, vfCopyTestBlock.res, Oblig.all])
  have hb2_mem : ∀ a, b2.getMem a = a2.getMem a := SymState.memEq_of_nil rfl a2 _
  have hb2pc : b2.pc = 0x5b1c#64 := by
    show vfCopyTestBlock.res.pc.eval a2 = 0x5b1c#64
    simp only [vfCopyTestBlock.res, E.eval, CmpOp.eval, ha2x5]
    decide
  have hmid : ∀ a, c1.getMem a = a1.getMem a := fun a => (hc1_mem a).trans (hb1_mem a)
  -- addresses the second pass leaves alone
  have hkeep2 : ∀ n : Nat, n < 2 ^ 24 → (n < 0xfcd1c0 ∨ 0xffcf70 ≤ n) → b2.getMem (W n) = a1.getMem (W n) := by
    intro n hn hr
    rw [hb2_mem, ha2out _ (fun rng hrng => by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega), hmid]
  have hkeep1 : ∀ n : Nat, n < 2 ^ 24 → (n < 0xfccf80 ∨ 0xfcd1c0 ≤ n) → (n < 0xfffdb0 ∨ 0xfffff0 ≤ n) →
      a1.getMem (W n) = s.getMem (W n) := by
    intro n hn hr hr'
    rw [ha1out _ (fun rng hrng => by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega), hu_mem]
  refine ⟨b2, Steps.of_eq (((((hrunI.trans hrun1).trans hrunT1).trans hrunA).trans hrun2).trans hrunT2)
      (by decide) (by decide), hb2pc, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hkeep2 _ (by omega) (by omega), ha1dst j (Nat.zero_le _) hj, hu_mem]
  · intro j hj
    rw [hkeep2 _ (by omega) (by omega)]
    exact ha1src j (Nat.zero_le _) hj
  · intro j hj
    rw [hb2_mem, ha2dst j (Nat.zero_le _) hj, hmid]
    exact hkeep1 _ (by omega) (by omega) (by omega)
  · intro j hj
    rw [hb2_mem]
    exact ha2src j (Nat.zero_le _) hj
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    rw [hb2_mem, ha2out a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega), hmid,
      ha1out a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega), hu_mem]

private theorem vf_fold_concat_len : ((dataSections.take 2).flatMap Prod.snd).length = 3504 := by
  have hlay : (dataSections.map (fun q => (q.1, q.2.length))).take 2 =
      [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
    rw [dataSections_layout]; rfl
  rw [List.length_flatMap]
  have h2 : (dataSections.take 2).map (fun a => a.2.length) = [1552, 1952] := by
    have h1 : (dataSections.take 2).map (fun q => (q.1, q.2.length)) =
        [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
      rw [← List.map_take] at hlay; exact hlay
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) h1
  rw [h2]; decide

private theorem dp_len0 : (dpBytes 43 0 11).length = 49152 := by
  rw [dpBytes, dpRows_bytes_length]; decide
private theorem dp_len1 : (dpBytes 43 2 11).length = 49152 := by
  rw [dpBytes, dpRows_bytes_length]; decide
private theorem dp_len2 : (dpBytes 54 0 10).length = 45056 := by
  rw [dpBytes, dpRows_bytes_length]; decide
private theorem dp_len3 : (dpBytes 54 1 11).length = 49152 := by
  rw [dpBytes, dpRows_bytes_length]; decide


/-- The loaded data: fold tables, the in-place sections up to their unused end, the route table, 16 zeros. -/
private theorem vfBootData_eq_sections :
    vfBootData = (dataSections.take 2).flatMap Prod.snd ++
      (((dataSections.drop 6).flatMap Prod.snd).take 11840 ++ (routeTableBytes ++ List.replicate 16 0)) := by
  unfold vfBootData
  generalize ((dataSections.drop 6).flatMap Prod.snd).take 11840 ++ (routeTableBytes ++ List.replicate 16 0) = rest
  simp only [dataSections, List.take_succ_cons, List.take_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem verifyData_eq_sections :
    verifyData = (dataSections.take 2).flatMap Prod.snd ++ dpBytes 43 0 11 ++
      dpBytes 43 2 11 ++ dpBytes 54 0 10 ++ dpBytes 54 1 11 ++
      (dataSections.drop 6).flatMap Prod.snd := by
  have hmid : ((dataSections.drop 2).take 4).flatMap Prod.snd =
      dpBytes 43 0 11 ++ dpBytes 43 2 11 ++ dpBytes 54 0 10 ++ dpBytes 54 1 11 := by
    simp only [dataSections, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hds_split : dataSections = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
    calc dataSections
        = dataSections.take 2 ++ dataSections.drop 2 := (List.take_append_drop 2 dataSections).symm
      _ = dataSections.take 2 ++ ((dataSections.drop 2).take 4 ++ (dataSections.drop 2).drop 4) := by
            rw [List.take_append_drop 4 (dataSections.drop 2)]
      _ = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
            rw [← List.append_assoc, List.drop_drop]
  unfold verifyData
  conv_lhs => rw [hds_split, List.flatMap_append, List.flatMap_append, hmid]
  simp only [List.append_assoc]

private theorem verifyData_fold_take :
    verifyData.take 3504 = (dataSections.take 2).flatMap Prod.snd := by
  rw [verifyData_eq_sections, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    ← vf_fold_concat_len, List.take_left]

private theorem verifyData_tail_drop :
    verifyData.drop 196016 = (dataSections.drop 6).flatMap Prod.snd := by
  have hpre : ((dataSections.take 2).flatMap Prod.snd ++ dpBytes 43 0 11 ++
      dpBytes 43 2 11 ++ dpBytes 54 0 10 ++ dpBytes 54 1 11).length = 196016 := by
    simp only [List.length_append, vf_fold_concat_len, dp_len0, dp_len1, dp_len2, dp_len3]
  rw [verifyData_eq_sections, ← hpre, List.drop_left]


private theorem vfBootData_fold_take :
    vfBootData.take 3504 = (dataSections.take 2).flatMap Prod.snd := by
  rw [vfBootData_eq_sections, ← vf_fold_concat_len, List.take_left]

private theorem vfBootData_tail_drop :
    vfBootData.drop 3504 =
      ((dataSections.drop 6).flatMap Prod.snd).take 11840 ++ (routeTableBytes ++ List.replicate 16 0) := by
  rw [vfBootData_eq_sections, ← vf_fold_concat_len, List.drop_left]

private theorem inPlace_take_length : (((dataSections.drop 6).flatMap Prod.snd).take 11840).length = 11840 := by
  rw [List.length_take, inPlace_length]; decide

/-- A word of the in-place sections below their unused end is loaded as it is. -/
private theorem vfBootData_inPlace (j : Nat) (hj : 8 * j + 8 ≤ 11840) :
    (vfBootData.drop (8 * (438 + j))).take 8 = (((dataSections.drop 6).flatMap Prod.snd).drop (8 * j)).take 8 := by
  rw [show 8 * (438 + j) = 3504 + 8 * j by omega, ← List.drop_drop, vfBootData_tail_drop,
    List.drop_append_of_le_length (by rw [inPlace_take_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, inPlace_take_length]; omega),
    List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- The route table sits at byte `15344` of the loaded data. -/
private theorem vfBootData_table (j : Nat) (hj : j < 72) :
    (vfBootData.drop (8 * (1918 + j))).take 8 = (routeTableBytes.drop (8 * j)).take 8 := by
  rw [show 8 * (1918 + j) = 3504 + (11840 + 8 * j) by omega, ← List.drop_drop, vfBootData_tail_drop,
    show 11840 + 8 * j = (((dataSections.drop 6).flatMap Prod.snd).take 11840).length + 8 * j by rw [inPlace_take_length],
    List.drop_length_add_append,
    List.drop_append_of_le_length (by rw [routeTableBytes_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, routeTableBytes_length]; omega)]

/-- The last two loaded words are zero. -/
private theorem vfBootData_end (j : Nat) (hj : j < 2) :
    (vfBootData.drop (8 * (1990 + j))).take 8 = List.replicate 8 0 := by
  rw [show 8 * (1990 + j) = 3504 + (11840 + (576 + 8 * j)) by omega, ← List.drop_drop, vfBootData_tail_drop,
    show 11840 + (576 + 8 * j) = (((dataSections.drop 6).flatMap Prod.snd).take 11840).length + (576 + 8 * j) by
      rw [inPlace_take_length],
    List.drop_length_add_append,
    show 576 + 8 * j = routeTableBytes.length + 8 * j by rw [routeTableBytes_length],
    List.drop_length_add_append, List.drop_replicate, List.take_replicate]
  exact congrArg (fun n => List.replicate n (0 : Byte)) (by omega)

/-- The unused end of the in-place sections is zero. -/
private theorem inPlace_end (j : Nat) (h1 : 11840 ≤ 8 * j) (h2 : 8 * j + 8 ≤ 12432) :
    (((dataSections.drop 6).flatMap Prod.snd).drop (8 * j)).take 8 = List.replicate 8 0 := by
  rw [show 8 * j = 11840 + (8 * j - 11840) by omega, ← List.drop_drop, inPlace_tail,
    List.drop_replicate, List.take_replicate]
  exact congrArg (fun n => List.replicate n (0 : Byte)) (by omega)

private theorem zero_word : bytesToWordLE (List.replicate 8 0) = 0#64 := by decide

/-- The boot synthesizer runs from `0x1000` to `VF_PC_unpack_sig` (`0x224c`),
installing `x1 = 0x1004`, `x2 = STACK_TOP`, moving the route table to `ROUTE_TAB` (`RouteTabAt`)
and reconstructing all 4 DP tables (`RodataAt`). -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t k cyc, k ≤ 118135 ∧ cyc ≤ 118135 ∧ Steps verifyImage s k cyc t ∧
      t.pc = Survive.VF_PC_unpack_sig ∧ t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ Survive.RodataAt t ∧ Survive.RouteTabAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < ROUTE_TAB → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc0, _, hpk0, hmsg0, hsig0, hdata0, hzero0⟩ := verify_init msg pk sig
  let u0 := surviveEntry.res.toState s
  have hrun0 : Steps verifyImage s 1 1 u0 :=
    symRun_sound surviveEntry codeAt_entry s hpc0 (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have hu0_pc : u0.pc = VF_PC_boot := rfl
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, hrunCopy, hu1_pc, hu1_tab, hu1_tsrc, hu1_dst, hu1_src, hu1_out⟩ := vf_copy_run hu0_pc
  have hcDp : CodeAt verifyImage 0x5b1c#64 dpPreCode := by
    rw [← vfDp_eq_dpPre]
    have hsub := CodeAt.sub codeAt_boot 17 65 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 17).take 65 = vfDpCode := by
      rw [vfBootCode, List.append_assoc, ← vfCopyCode_length, List.drop_left, List.take_left' vfDpCode_length]
    have heq : VF_PC_boot + BitVec.ofNat 64 (4 * 17) = 0x5b1c#64 := rfl
    rwa [heq, htake] at hsub
  have hcSlice : CodeSlice verifyImage 0x5aec#64 := by
    have hcs := CodeSlice.of_dpPre hcDp (by decide)
    rwa [show (0x5b1c#64 : Word) - 48#64 = 0x5aec#64 from rfl] at hcs
  -- words of `u1` that the copy left alone
  have hu1_keep : ∀ n : Nat, n < 2 ^ 24 → (n < 0xfccf80 ∨ 0xfcdf70 ≤ n) → (n < 0xffc1c0 ∨ 0xffcf70 ≤ n) →
      (n < 0xfffdb0 ∨ 0xfffff0 ≤ n) → u1.getMem (W n) = s.getMem (W n) := by
    intro n hn h1 h2 h3
    rw [hu1_out _ (fun rng hr => by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega), hu0_mem]
  have hzero_dp : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → u1.getMem (W (0xfcdf70 + 8 * j)) = 0#64 := by
    intro j hj
    by_cases hhi : 0xffc1c0 ≤ 0xfcdf70 + 8 * j
    · let q := (0xfcdf70 + 8 * j - 0xffc1c0) / 8
      have hq : q < 438 := by omega
      rw [show 0xfcdf70 + 8 * j = 0xffc1c0 + 8 * q by omega]
      exact hu1_src q hq
    · rw [hu1_keep _ (by omega) (by omega) (by omega) (by omega)]
      exact hzero0 _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; unfold VF_BOOT_DATA_BASE; omega)
  obtain ⟨u2, st_dp, cyc_dp, hst_dp, hcyc_dp, hrunDp, hu2_pc, hu2_dp0, hu2_dp1, hu2_dp2, hu2_dp3, hu2_out⟩ :=
    dp_all_run hcSlice (by decide) (by decide) hu1_pc hzero_dp
  have hcClean : CodeAt verifyImage 0x5c20#64 vfCleanupCode := by
    have hsub := CodeAt.sub codeAt_boot 82 19 (by rw [vfBootCode_length])
    have heqpc : VF_PC_boot + BitVec.ofNat 64 (4 * 82) = 0x5c20#64 := rfl
    have htake : (vfBootCode.drop 82).take 19 = vfCleanupCode := by
      have h82 : (vfCopyCode ++ vfDpCode).length = 82 := by
        rw [List.length_append, vfCopyCode_length, vfDpCode_length]
      rw [vfBootCode, ← h82, List.drop_left, ← vfCleanupCode_length, List.take_length]
    rwa [heqpc, htake] at hsub
  let t := vfCleanupBlock.res.toState u2
  have hrunC : Steps verifyImage u2 19 19 t :=
    symRun_sound vfCleanupBlock hcClean u2 (by rw [hu2_pc]; rfl)
      (by simp [Result.obligs, vfCleanupBlock.res, Oblig.all])
  have ht_pc : t.pc = Survive.VF_PC_unpack_sig := rfl
  have ht_x1 : t.getReg .x1 = 0x1004#64 := rfl
  have ht_x2 : t.getReg .x2 = BitVec.ofNat 64 STACK_TOP := rfl
  have ht_mem : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  -- words of `t` outside the DP tables
  have ht_u1 : ∀ n : Nat, n < 2 ^ 24 → (n < 0xfcdf70 ∨ 0xffcf70 ≤ n) → t.getMem (W n) = u1.getMem (W n) := by
    intro n hn h
    rw [ht_mem, hu2_out _ (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  have hu_mem_lo : ∀ a : Word, a.toNat < ROUTE_TAB → t.getMem a = s.getMem a := fun a ha => by
    have ha' : a.toNat < 0xfccf80 := ha
    rw [ht_mem,
      hu2_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega),
      hu1_out a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
      hu0_mem]
  have htab : Survive.RouteTabAt t := by
    intro i hi
    rw [routeTableBytes_length] at hi
    have hi72 : i < 72 := by omega
    rw [show ROUTE_TAB + 8 * i = 0xfccf80 + 8 * i from rfl, ht_u1 _ (by omega) (by omega), hu1_tab i hi72, hu0_mem,
      ← vfBootData_table i hi72,
      show (0xfffdb0 + 8 * i : Nat) = VF_BOOT_DATA_BASE + 8 * (1918 + i) by unfold VF_BOOT_DATA_BASE; omega]
    exact hdata0 (1918 + i) (by rw [vfBootData_length]; omega)
  have hro : Survive.RodataAt t := by
    intro i hi
    rw [verifyData_length] at hi
    by_cases h0 : i < 438
    · have hslice_boot : (vfBootData.drop (8 * i)).take 8 = (verifyData.drop (8 * i)).take 8 := by
        have hlt : (vfBootData.drop (8 * i)).take 8 = ((vfBootData.take 3504).drop (8 * i)).take 8 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        have hrt : (verifyData.drop (8 * i)).take 8 = ((verifyData.take 3504).drop (8 * i)).take 8 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        rw [hlt, hrt, vfBootData_fold_take, verifyData_fold_take]
      rw [← hslice_boot, show RO_FOLD_ODD + 8 * i = 0xfcd1c0 + 8 * i from rfl, ht_u1 _ (by omega) (by omega),
        hu1_dst i h0, hu0_mem,
        show (0xffc1c0 + 8 * i : Nat) = VF_BOOT_DATA_BASE + 8 * i from rfl]
      exact hdata0 i (by rw [vfBootData_length]; omega)
    · by_cases h1 : i < 6582
      · let j := i - 438
        have hj : j < 6144 := by omega
        have hslice : (verifyData.drop (8 * i)).take 8 = ((dpBytes 43 0 11).drop (8 * j)).take 8 := by
          rw [verifyData_eq_sections, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            show 8 * i = ((dataSections.take 2).flatMap Prod.snd).length + 8 * j by rw [vf_fold_concat_len]; omega,
            List.drop_length_add_append,
            List.drop_append_of_le_length (by rw [dp_len0]; omega),
            List.take_append_of_le_length (by rw [List.length_drop, dp_len0]; omega)]
        rw [hslice, ht_mem, show RO_FOLD_ODD + 8 * i = 0xfcdf70 + 8 * j by unfold RO_FOLD_ODD; omega]
        exact hu2_dp0 j (by rw [dp_len0]; omega)
      · by_cases h2 : i < 12726
        · let j := i - 6582
          have hj : j < 6144 := by omega
          have hslice : (verifyData.drop (8 * i)).take 8 = ((dpBytes 43 2 11).drop (8 * j)).take 8 := by
            rw [verifyData_eq_sections,
              show 8 * i = ((dataSections.take 2).flatMap Prod.snd).length + (49152 + 8 * j) by
                rw [vf_fold_concat_len]; omega,
              List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
              List.drop_length_add_append,
              show 49152 + 8 * j = (dpBytes 43 0 11).length + 8 * j by rw [dp_len0],
              List.drop_length_add_append,
              List.drop_append_of_le_length (by rw [dp_len1]; omega),
              List.take_append_of_le_length (by rw [List.length_drop, dp_len1]; omega)]
          rw [hslice, ht_mem, show RO_FOLD_ODD + 8 * i = 0xfd9f70 + 8 * j by unfold RO_FOLD_ODD; omega]
          exact hu2_dp1 j (by rw [dp_len1]; omega)
        · by_cases h3 : i < 18358
          · let j := i - 12726
            have hj : j < 5632 := by omega
            have hslice : (verifyData.drop (8 * i)).take 8 = ((dpBytes 54 0 10).drop (8 * j)).take 8 := by
              rw [verifyData_eq_sections,
                show 8 * i = ((dataSections.take 2).flatMap Prod.snd).length + (98304 + 8 * j) by
                  rw [vf_fold_concat_len]; omega,
                List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
                List.drop_length_add_append,
                show 98304 + 8 * j = (dpBytes 43 0 11).length + (49152 + 8 * j) by rw [dp_len0]; omega,
                List.drop_length_add_append,
                show 49152 + 8 * j = (dpBytes 43 2 11).length + 8 * j by rw [dp_len1],
                List.drop_length_add_append,
                List.drop_append_of_le_length (by rw [dp_len2]; omega),
                List.take_append_of_le_length (by rw [List.length_drop, dp_len2]; omega)]
            rw [hslice, ht_mem, show RO_FOLD_ODD + 8 * i = 0xfe5f70 + 8 * j by unfold RO_FOLD_ODD; omega]
            exact hu2_dp2 j (by rw [dp_len2]; omega)
          · by_cases h4 : i < 24502
            · let j := i - 18358
              have hj : j < 6144 := by omega
              have hslice : (verifyData.drop (8 * i)).take 8 = ((dpBytes 54 1 11).drop (8 * j)).take 8 := by
                rw [verifyData_eq_sections,
                  show 8 * i = ((dataSections.take 2).flatMap Prod.snd).length + (143360 + 8 * j) by
                    rw [vf_fold_concat_len]; omega,
                  List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
                  List.drop_length_add_append,
                  show 143360 + 8 * j = (dpBytes 43 0 11).length + (94208 + 8 * j) by rw [dp_len0]; omega,
                  List.drop_length_add_append,
                  show 94208 + 8 * j = (dpBytes 43 2 11).length + (45056 + 8 * j) by rw [dp_len1]; omega,
                  List.drop_length_add_append,
                  show 45056 + 8 * j = (dpBytes 54 0 10).length + 8 * j by rw [dp_len2],
                  List.drop_length_add_append,
                  List.drop_append_of_le_length (by rw [dp_len3]; omega),
                  List.take_append_of_le_length (by rw [List.length_drop, dp_len3]; omega)]
              rw [hslice, ht_mem, show RO_FOLD_ODD + 8 * i = 0xff0f70 + 8 * j by unfold RO_FOLD_ODD; omega]
              exact hu2_dp3 j (by rw [dp_len3]; omega)
            · obtain ⟨j, hij⟩ : ∃ j, i = 24502 + j := ⟨i - 24502, by omega⟩
              have hj : j < 1554 := by omega
              have hslice : (verifyData.drop (8 * i)).take 8 =
                  (((dataSections.drop 6).flatMap Prod.snd).drop (8 * j)).take 8 := by
                rw [show 8 * i = 196016 + 8 * j by omega, ← List.drop_drop, verifyData_tail_drop]
              rw [hslice, show RO_FOLD_ODD + 8 * i = 0xffcf70 + 8 * j by unfold RO_FOLD_ODD; omega,
                ht_u1 _ (by omega) (by omega)]
              by_cases h5 : j < 1480
              · -- sections that stay in place
                rw [hu1_keep _ (by omega) (by omega) (by omega) (by omega), ← vfBootData_inPlace j (by omega),
                  show (0xffcf70 + 8 * j : Nat) = VF_BOOT_DATA_BASE + 8 * (438 + j) by unfold VF_BOOT_DATA_BASE; omega]
                exact hdata0 (438 + j) (by rw [vfBootData_length]; omega)
              · rw [inPlace_end j (by omega) (by omega), zero_word]
                by_cases h6 : j < 1552
                · -- where the route table was loaded: zeroed by the copy
                  obtain ⟨q, hq⟩ : ∃ q, j = 1480 + q := ⟨j - 1480, by omega⟩
                  rw [show 0xffcf70 + 8 * j = 0xfffdb0 + 8 * q by omega]
                  exact hu1_tsrc q (by omega)
                · -- the last two words: zero in the image
                  obtain ⟨q, hq⟩ : ∃ q, j = 1552 + q := ⟨j - 1552, by omega⟩
                  rw [hu1_keep _ (by omega) (by omega) (by omega) (by omega), ← zero_word,
                    ← vfBootData_end q (by omega),
                    show (0xffcf70 + 8 * j : Nat) = VF_BOOT_DATA_BASE + 8 * (1990 + q) by unfold VF_BOOT_DATA_BASE; omega]
                  exact hdata0 (1990 + q) (by rw [vfBootData_length]; omega)
  refine ⟨t, 1 + 3074 + st_dp + 19, 1 + 3074 + cyc_dp + 19, by omega, by omega,
    ((hrun0.trans hrunCopy).trans hrunDp).trans hrunC, ht_pc, ht_x1, ht_x2, ?_, ?_, ?_, hro, htab, ?_⟩
  · exact ⟨(hu_mem_lo _ (by decide)).trans hpk0.1, (hu_mem_lo _ (by decide)).trans hpk0.2⟩
  · intro i hi
    exact (hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold ROUTE_TAB; omega)).trans (hmsg0 i hi)
  · rw [← hsig0]
    unfold readBuffer
    apply congrArg (BitVec.ofNat (8 * 2754))
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have ha_lt : (alignToDword (BitVec.ofNat 64 (80 + j))).toNat < ROUTE_TAB := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      unfold ROUTE_TAB; omega
    simp only [MachineState.getByte, hu_mem_lo _ ha_lt]; rfl
  · intro a ha hb
    rw [hu_mem_lo a hb]
    exact hzero0 a ha (by unfold VF_BOOT_DATA_BASE; unfold ROUTE_TAB at hb; omega)

end ShrincsGolfCandidate.S2769.Machine.S54BootVf
