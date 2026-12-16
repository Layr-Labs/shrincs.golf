-- Modified 2026-12-16 (Yukon, link D): verify change from Sikloon-btc PR 981 (6e7b0312) stacked with Yukon links A1 and A2; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.

/-! # Verify Boot Synthesizer Proof (`S54BootVf`)

Proves `verify_start` and `verify_start_init` for the boot-synthesized `verifyImage`
(`79,712 B` = `15,944` code words + `15,936 B` `.data` at `0xffc1c0`, saving `-192,136 B`):
1. `entryCode` (`0x1000`) jumps to `VF_PC_boot` (`0xb2d0`) in `1` cycle (`ra = 0x1004`).
2. `vfCopyCode` (`12w`) copies `fold_odd ++ fold_even` (`3,504 B`) from `[0xffc1c0 .. 0xffcf70)`
   down to `[0xfcd1c0 .. 0xfcdf70)` and zeroes `[0xffc1c0 .. 0xffcf70)` in `2,634` cycles.
3. `vfDpCode` (`65w` = `BootDp.dpPreCode`) synthesizes all 4 palindromic DP tables (`192,512 B`)
   into `[0xfcdf70 .. 0xffcf70)` via `BootDp.dp_all_run` in `≤ 114,998` cycles.
4. `vfCleanupCode` (`4w`) restores `x1 = 0x1004`, `x2 = 0xfa0000` (no other register is stated, so none is reset)
   and jumps to `VF_PC_unpack_sig` (`0x224c`) in `4` cycles (`≤ 117,652` cycles total).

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

private def entryCode : List (BitVec 32) := [0x2d00a0ef#32]
private abbrev vfCopyInitCode : List (BitVec 32) := vfCopyCode.take 6
private abbrev vfSeg2Code : List (BitVec 32) := (vfCopyCode.drop 12).take 3
private abbrev vfSeg3Code : List (BitVec 32) := (vfCopyCode.drop 21).take 2

shrincs_block surviveEntry := symRun {} entryCode VF_PC_vf_start 1
shrincs_block vfCopyInitBlock := symRun {} vfCopyInitCode 0x1000#64 6
shrincs_block vfSeg2Block := symRun {} vfSeg2Code 0x1000#64 3
shrincs_block vfSeg3Block := symRun {} vfSeg3Code 0x1000#64 2
shrincs_block vfCleanupBlock := symRun {} vfCleanupCode 0xb448#64 4

private theorem vfStep1_eq : (vfCopyCode.drop 6).take 6 = sgCopyStepCode := by decide
private theorem vfStep2_eq : (vfCopyCode.drop 15).take 6 = sgCopyStepCode := by decide
private theorem vfStep3_eq : (vfCopyCode.drop 23).take 6 = sgCopyStepCode := by decide

private theorem vfDp_eq_dpPre : vfDpCode = dpPreCode := by decide

/-- `vf_copy_run`: executes `vfCopyCode` at `0xb2d0`, copying the three fold-table pieces
`[0xffc490..0xffcf70)`, `[0xfffcb8..0xfffd38)` and `[0xfffdb0..2^24)` down to the contiguous
`[0xfcd1c0..0xfcdf70)` and zeroing the sources. -/
theorem vf_copy_run {s : MachineState} (hp : s.pc = VF_PC_boot) :
    ∃ t, Steps verifyImage s 2639 2639 t ∧ t.pc = 0xb344#64 ∧
      (∀ j < 348, t.getMem (W (0xfcd1c0 + 8 * j)) = s.getMem (W (0xffc490 + 8 * j))) ∧
      (∀ j < 16, t.getMem (W (0xfcdca0 + 8 * j)) = s.getMem (W (0xfffcb8 + 8 * j))) ∧
      (∀ j < 74, t.getMem (W (0xfcdd20 + 8 * j)) = s.getMem (W (0xfffdb0 + 8 * j))) ∧
      (∀ j < 348, t.getMem (W (0xffc490 + 8 * j)) = 0#64) ∧
      (∀ j < 16, t.getMem (W (0xfffcb8 + 8 * j)) = 0#64) ∧
      (∀ j < 74, t.getMem (W (0xfffdb0 + 8 * j)) = 0#64) ∧
      MemEqOutside [(0xfcd1c0, 0xfcdf70), (0xffc490, 0xffcf70), (0xfffcb8, 0xfffd38),
        (0xfffdb0, 0x1000000)] s t := by
  have hcCopy : CodeAt verifyImage VF_PC_boot vfCopyCode := by
    have hsub := CodeAt.sub codeAt_boot 0 29 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 0).take 29 = vfCopyCode := by
      rw [vfBootCode, List.drop_zero, List.append_assoc, List.take_left' vfCopyCode_length]
    have heq0 : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = VF_PC_boot := rfl
    rwa [heq0, htake] at hsub
  have hcInit : CodeAt verifyImage VF_PC_boot vfCopyInitCode := by
    have hsub := CodeAt.sub hcCopy 0 6 (by rw [vfCopyCode_length]; try decide)
    have htake : (vfCopyCode.drop 0).take 6 = vfCopyInitCode := rfl
    have heq0 : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = VF_PC_boot := rfl
    rwa [heq0, htake] at hsub
  have hcStep1 : CodeAt verifyImage 0xb2e8#64 sgCopyStepCode := by
    rw [← vfStep1_eq]; exact CodeAt.sub hcCopy 6 6 (by rw [vfCopyCode_length]; try decide)
  have hcSeg2 : CodeAt verifyImage 0xb300#64 vfSeg2Code := CodeAt.sub hcCopy 12 3 (by rw [vfCopyCode_length]; try decide)
  have hcStep2 : CodeAt verifyImage 0xb30c#64 sgCopyStepCode := by
    rw [← vfStep2_eq]; exact CodeAt.sub hcCopy 15 6 (by rw [vfCopyCode_length]; try decide)
  have hcSeg3 : CodeAt verifyImage 0xb324#64 vfSeg3Code := CodeAt.sub hcCopy 21 2 (by rw [vfCopyCode_length]; try decide)
  have hcStep3 : CodeAt verifyImage 0xb32c#64 sgCopyStepCode := by
    rw [← vfStep3_eq]; exact CodeAt.sub hcCopy 23 6 (by rw [vfCopyCode_length]; try decide)
  -- Segment 1: `[0xffc490, 0xffcf70)` to `0xfcd1c0`.
  let u := vfCopyInitBlock.res.st.toState s (vfCopyInitBlock.res.pc.eval s + (VF_PC_boot - 0x1000#64))
  have hrunI : Steps verifyImage s 6 6 u :=
    symRun_reloc vfCopyInitBlock (by decide) hcInit s hp (by simp [Result.obligs, vfCopyInitBlock.res, Oblig.all])
  have hupc : u.pc = 0xb2e8#64 := by
    have h : u.pc = VF_PC_boot + 4 * 6 := by
      simp only [u, SymState.toState_pc, vfCopyInitBlock.res, E.eval]
      exact bv_reloc_eq VF_PC_boot _ _ rfl
    rw [h]; rfl
  have hu5 : u.getReg .x5 = W (0xffc490 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = W (0xffc490 + 8 * 348) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  have hu7 : u.getReg .x7 = W (0xfcd1c0 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  have hu_mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨t1, hr1, ht1pc, ht1x5, ht1x7, ht1dst, ht1src, ht1out⟩ :=
    move_zero_loop_run hcStep1 0xffc490 0xfcd1c0 348
      (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      348 0 u (by decide) rfl hupc hu5 hu6 hu7
  -- Segment 2: `[0xfffcb8, 0xfffd38)` to `0xfcdca0`.
  have ht1pc' : t1.pc = 0xb300#64 := by rw [ht1pc]; rfl
  let u2 := vfSeg2Block.res.st.toState t1 (vfSeg2Block.res.pc.eval t1 + (0xb300#64 - 0x1000#64))
  have hrun2 : Steps verifyImage t1 3 3 u2 :=
    symRun_reloc vfSeg2Block (by decide) hcSeg2 t1 ht1pc' (by simp [Result.obligs, vfSeg2Block.res, Oblig.all])
  have hu2pc : u2.pc = 0xb30c#64 := by
    have h : u2.pc = 0xb300#64 + 4 * 3 := by
      simp only [u2, SymState.toState_pc, vfSeg2Block.res, E.eval]
      exact bv_reloc_eq 0xb300#64 _ _ rfl
    rw [h]; rfl
  have hu2x5 : u2.getReg .x5 = W (0xfffcb8 + 8 * 0) := by
    simp only [u2, SymState.toState_getReg, vfSeg2Block.res, RegFile.get, E.eval]
  have hu2x6 : u2.getReg .x6 = W (0xfffcb8 + 8 * 16) := by
    simp only [u2, SymState.toState_getReg, vfSeg2Block.res, RegFile.get, E.eval]
  have hu2x7 : u2.getReg .x7 = W (0xfcdca0 + 8 * 0) := by
    simp only [u2, SymState.toState_getReg, vfSeg2Block.res, RegFile.get, E.eval]
    rw [ht1x7]
  have hu2_mem : ∀ a, u2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  obtain ⟨t2, hr2, ht2pc, ht2x5, ht2x7, ht2dst, ht2src, ht2out⟩ :=
    move_zero_loop_run hcStep2 0xfffcb8 0xfcdca0 16
      (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      16 0 u2 (by decide) rfl hu2pc hu2x5 hu2x6 hu2x7
  -- Segment 3: `[0xfffdb0, 2^24)` to `0xfcdd20`.
  have ht2pc' : t2.pc = 0xb324#64 := by rw [ht2pc]; rfl
  let u3 := vfSeg3Block.res.st.toState t2 (vfSeg3Block.res.pc.eval t2 + (0xb324#64 - 0x1000#64))
  have hrun3 : Steps verifyImage t2 2 2 u3 :=
    symRun_reloc vfSeg3Block (by decide) hcSeg3 t2 ht2pc' (by simp [Result.obligs, vfSeg3Block.res, Oblig.all])
  have hu3pc : u3.pc = 0xb32c#64 := by
    have h : u3.pc = 0xb324#64 + 4 * 2 := by
      simp only [u3, SymState.toState_pc, vfSeg3Block.res, E.eval]
      exact bv_reloc_eq 0xb324#64 _ _ rfl
    rw [h]; rfl
  have hu3x5 : u3.getReg .x5 = W (0xfffdb0 + 8 * 0) := by
    simp only [u3, SymState.toState_getReg, vfSeg3Block.res, RegFile.get, E.eval, BinOp.eval]
    rw [ht2x5]; rfl
  have hu3x6 : u3.getReg .x6 = W (0xfffdb0 + 8 * 74) := by
    simp only [u3, SymState.toState_getReg, vfSeg3Block.res, RegFile.get, E.eval]
  have hu3x7 : u3.getReg .x7 = W (0xfcdd20 + 8 * 0) := by
    simp only [u3, SymState.toState_getReg, vfSeg3Block.res, RegFile.get, E.eval]
    rw [ht2x7]
  have hu3_mem : ∀ a, u3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  obtain ⟨t3, hr3, ht3pc, _, _, ht3dst, ht3src, ht3out⟩ :=
    move_zero_loop_run hcStep3 0xfffdb0 0xfcdd20 74
      (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      74 0 u3 (by decide) rfl hu3pc hu3x5 hu3x6 hu3x7
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have o3 : ∀ a : Word, (a.toNat < 0xfcdd20 ∨ 0xfcdf70 ≤ a.toNat) → (a.toNat < 0xfffdb0) →
      t3.getMem a = u3.getMem a := fun a h1 h2 => ht3out a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega)
  have o2 : ∀ a : Word, (a.toNat < 0xfcdca0 ∨ 0xfcdd20 ≤ a.toNat) →
      (a.toNat < 0xfffcb8 ∨ 0xfffd38 ≤ a.toNat) → t2.getMem a = u2.getMem a := fun a h1 h2 => ht2out a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega)
  have o1 : ∀ a : Word, (a.toNat < 0xfcd1c0 ∨ 0xfcdca0 ≤ a.toNat) →
      (a.toNat < 0xffc490 ∨ 0xffcf70 ≤ a.toNat) → t1.getMem a = u.getMem a := fun a h1 h2 => ht1out a (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega)
  refine ⟨t3, Steps.of_eq ((((hrunI.trans hr1).trans hrun2).trans hr2).trans hrun3 |>.trans hr3)
    (by decide) (by decide), by rw [ht3pc]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have ha : (W (0xfcd1c0 + 8 * j)).toNat = 0xfcd1c0 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [o3 _ (by omega) (by omega), hu3_mem, o2 _ (by omega) (by omega), hu2_mem,
      ht1dst j (Nat.zero_le _) hj, hu_mem]
  · intro j hj
    have ha : (W (0xfcdca0 + 8 * j)).toNat = 0xfcdca0 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    have hb : (W (0xfffcb8 + 8 * j)).toNat = 0xfffcb8 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [o3 _ (by omega) (by omega), hu3_mem, ht2dst j (Nat.zero_le _) hj, hu2_mem,
      o1 _ (by omega) (by omega), hu_mem]
  · intro j hj
    have hb : (W (0xfffdb0 + 8 * j)).toNat = 0xfffdb0 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [ht3dst j (Nat.zero_le _) hj, hu3_mem, o2 _ (by omega) (by omega), hu2_mem,
      o1 _ (by omega) (by omega), hu_mem]
  · intro j hj
    have hb : (W (0xffc490 + 8 * j)).toNat = 0xffc490 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [o3 _ (by omega) (by omega), hu3_mem, o2 _ (by omega) (by omega), hu2_mem]
    exact ht1src j (Nat.zero_le _) hj (by omega)
  · intro j hj
    have hb : (W (0xfffcb8 + 8 * j)).toNat = 0xfffcb8 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
    rw [o3 _ (by omega) (by omega), hu3_mem]
    exact ht2src j (Nat.zero_le _) hj (by omega)
  · intro j hj
    exact ht3src j (Nat.zero_le _) hj (by omega)
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
    simp only at h1 h2 h3 h4
    have hlt := a.isLt
    rw [ht3out a (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega), hu3_mem,
      o2 a (by omega) (by omega), hu2_mem, o1 a (by omega) (by omega), hu_mem]

private theorem sl_left {A B : List Byte} {n : Nat} (h : n + 8 ≤ A.length) :
    ((A ++ B).drop n).take 8 = (A.drop n).take 8 := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem sl_right {A B : List Byte} {n : Nat} (h : A.length ≤ n) :
    ((A ++ B).drop n).take 8 = (B.drop (n - A.length)).take 8 := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem sl_take {A : List Byte} {m n : Nat} (h : n + 8 ≤ m) :
    ((A.take m).drop n).take 8 = (A.drop n).take 8 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem sl_drop {A : List Byte} {m n : Nat} :
    ((A.drop m).drop n).take 8 = (A.drop (m + n)).take 8 := by
  rw [List.drop_drop]

private theorem L1 : (vfFold.take 2784).length = 2784 := by simp [vfFold_length]
private theorem L2 : (vfFold.take 2784 ++ vfTail.take 11592).length = 14376 := by simp [vfFold_length, vfTail_length]
private theorem L3 : (vfFold.take 2784 ++ vfTail.take 11592 ++ (vfFold.drop 2784).take 128).length = 14504 := by
  simp [vfFold_length, vfTail_length]
private theorem L4 : (vfFold.take 2784 ++ vfTail.take 11592 ++ (vfFold.drop 2784).take 128 ++
    (vfTail.drop 11720).take 120).length = 14624 := by
  simp [vfFold_length, vfTail_length]

attribute [local irreducible] vfFold vfTail

private theorem bd_A (i : Nat) (hi : i < 348) :
    (vfBootData.drop (8 * i)).take 8 = (vfFold.drop (8 * i)).take 8 := by
  unfold vfBootData
  rw [sl_left (by rw [L4]; omega), sl_left (by rw [L3]; omega), sl_left (by rw [L2]; omega),
    sl_left (by rw [L1]; omega), sl_take (by omega)]

private theorem bd_B (k : Nat) (hk : k < 16) :
    (vfBootData.drop (8 * (1797 + k))).take 8 = (vfFold.drop (2784 + 8 * k)).take 8 := by
  unfold vfBootData
  rw [sl_left (by rw [L4]; omega), sl_left (by rw [L3]; omega), sl_right (by rw [L2]; omega), L2,
    show 8 * (1797 + k) - 14376 = 8 * k by omega, sl_take (by omega), sl_drop]

private theorem bd_C (k : Nat) (hk : k < 74) :
    (vfBootData.drop (8 * (1828 + k))).take 8 = (vfFold.drop (2912 + 8 * k)).take 8 := by
  unfold vfBootData
  rw [sl_right (by rw [L4]; omega), L4, show 8 * (1828 + k) - 14624 = 8 * k by omega, sl_drop]

private theorem bd_D (j : Nat) (hj : 8 * j + 8 ≤ 11592) :
    (vfBootData.drop (8 * (348 + j))).take 8 = (vfTail.drop (8 * j)).take 8 := by
  unfold vfBootData
  rw [sl_left (by rw [L4]; omega), sl_left (by rw [L3]; omega), sl_left (by rw [L2]; omega),
    sl_right (by rw [L1]; omega), L1, show 8 * (348 + j) - 2784 = 8 * j by omega, sl_take (by omega)]

private theorem bd_E (j : Nat) (hj1 : 11720 ≤ 8 * j) (hj2 : 8 * j + 8 ≤ 11840) :
    (vfBootData.drop (8 * (348 + j))).take 8 = (vfTail.drop (8 * j)).take 8 := by
  unfold vfBootData
  rw [sl_left (by rw [L4]; omega), sl_right (by rw [L3]; omega), L3,
    show 8 * (348 + j) - 14504 = 8 * j - 11720 by omega, sl_take (by omega), sl_drop,
    show 11720 + (8 * j - 11720) = 8 * j by omega]

private theorem tail_zero (j : Nat) (hj : (11592 ≤ 8 * j ∧ 8 * j + 8 ≤ 11720) ∨
    (11840 ≤ 8 * j ∧ 8 * j + 8 ≤ 12432)) :
    (vfTail.drop (8 * j)).take 8 = List.replicate 8 0 := by
  obtain ⟨X, R, hX, hR, hT⟩ := vfTail_split
  rw [hT]
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hl : (X ++ List.replicate 136 (0 : Byte)).length = 11720 := by simp [hX]
    rw [List.append_assoc (X ++ _), sl_left (by rw [hl]; omega), sl_right (by rw [hX]; omega), hX,
      List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  · have hl : (X ++ List.replicate 136 (0 : Byte) ++ R).length = 11840 := by simp [hX, hR]
    rw [sl_right (by rw [hl]; omega), hl, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]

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

/-- The boot synthesizer runs from `0x1000` to `VF_PC_unpack_sig` (`0x224c`),
installing `x1 = 0x1004`, `x2 = STACK_TOP`, and reconstructing all 4 DP tables (`RodataAt`). -/
theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t k cyc, k ≤ 117700 ∧ cyc ≤ 117700 ∧ Steps verifyImage s k cyc t ∧
      t.pc = Survive.VF_PC_unpack_sig ∧ t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ Survive.RodataAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < RO_FOLD_ODD → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc0, _, hpk0, hmsg0, hsig0, hdata0, hzero0⟩ := verify_init msg pk sig
  let u0 := surviveEntry.res.toState s
  have hrun0 : Steps verifyImage s 1 1 u0 :=
    symRun_sound surviveEntry codeAt_entry s hpc0 (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have hu0_pc : u0.pc = VF_PC_boot := rfl
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, hrunCopy, hu1_pc, hu1_d1, hu1_d2, hu1_d3, hu1_z1, hu1_z2, hu1_z3, hu1_out⟩ :=
    vf_copy_run hu0_pc
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have o1 : ∀ a : Word, (a.toNat < 0xfcd1c0 ∨ 0xfcdf70 ≤ a.toNat) → (a.toNat < 0xffc490 ∨ 0xffcf70 ≤ a.toNat) →
      (a.toNat < 0xfffcb8 ∨ 0xfffd38 ≤ a.toNat) → a.toNat < 0xfffdb0 → u1.getMem a = u0.getMem a :=
    fun a h1 h2 h3 h4 => hu1_out a (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega)
  have hcDp : CodeAt verifyImage 0xb344#64 dpPreCode := by
    rw [← vfDp_eq_dpPre]
    have hsub := CodeAt.sub codeAt_boot 29 65 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 29).take 65 = vfDpCode := by
      rw [vfBootCode, List.append_assoc, ← vfCopyCode_length, List.drop_left, List.take_left' vfDpCode_length]
    have heq : VF_PC_boot + BitVec.ofNat 64 (4 * 29) = 0xb344#64 := rfl
    rwa [heq, htake] at hsub
  have hcSlice : CodeSlice verifyImage 0xb314#64 := by
    have hcs := CodeSlice.of_dpPre hcDp (by decide)
    rwa [show (0xb344#64 : Word) - 48#64 = 0xb314#64 from rfl] at hcs
  have hzero_dp : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → u1.getMem (W (0xfcdf70 + 8 * j)) = 0#64 := by
    intro j hj
    by_cases hhi : 0xffc490 ≤ 0xfcdf70 + 8 * j
    · let q := (0xfcdf70 + 8 * j - 0xffc490) / 8
      have hq : q < 348 := by omega
      rw [show 0xfcdf70 + 8 * j = 0xffc490 + 8 * q by omega]
      exact hu1_z1 q hq
    · have ha : (W (0xfcdf70 + 8 * j)).toNat = 0xfcdf70 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
      rw [o1 _ (by omega) (by omega) (by omega) (by omega), hu0_mem]
      exact hzero0 _ (by omega) (by unfold VF_BOOT_DATA_BASE; omega)
  obtain ⟨u2, st_dp, cyc_dp, hst_dp, hcyc_dp, hrunDp, hu2_pc, hu2_dp0, hu2_dp1, hu2_dp2, hu2_dp3, hu2_out⟩ :=
    dp_all_run hcSlice (by decide) (by decide) (by rw [hu1_pc]; rfl) hzero_dp
  have hcClean : CodeAt verifyImage 0xb448#64 vfCleanupCode := by
    have hsub := CodeAt.sub codeAt_boot 94 4 (by rw [vfBootCode_length])
    have heqpc : VF_PC_boot + BitVec.ofNat 64 (4 * 94) = 0xb448#64 := rfl
    have htake : (vfBootCode.drop 94).take 4 = vfCleanupCode := by
      have h94 : (vfCopyCode ++ vfDpCode).length = 94 := by
        rw [List.length_append, vfCopyCode_length, vfDpCode_length]
      rw [vfBootCode, ← h94, List.drop_left, ← vfCleanupCode_length, List.take_length]
    rwa [heqpc, htake] at hsub
  let t := vfCleanupBlock.res.toState u2
  have hrunC : Steps verifyImage u2 4 4 t :=
    symRun_sound vfCleanupBlock hcClean u2 (by rw [hu2_pc]; rfl)
      (by simp [Result.obligs, vfCleanupBlock.res, Oblig.all])
  have ht_pc : t.pc = Survive.VF_PC_unpack_sig := rfl
  have ht_x1 : t.getReg .x1 = 0x1004#64 := rfl
  have ht_x2 : t.getReg .x2 = BitVec.ofNat 64 STACK_TOP := rfl
  have ht_mem : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have o2 : ∀ a : Word, (a.toNat < 0xfcdf70 ∨ 0xffcf70 ≤ a.toNat) → t.getMem a = u1.getMem a :=
    fun a h => by
      rw [ht_mem, hu2_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)]
  have hu_mem_lo : ∀ a : Word, a.toNat < RO_FOLD_ODD → t.getMem a = s.getMem a := fun a ha => by
    unfold RO_FOLD_ODD at ha
    rw [o2 a (by omega), o1 a (by omega) (by omega) (by omega) (by omega), hu0_mem]
  have hro : Survive.RodataAt t := by
    intro i hi
    rw [verifyData_length] at hi
    by_cases h0 : i < 438
    · have hfold : (verifyData.drop (8 * i)).take 8 = (vfFold.drop (8 * i)).take 8 := by
        have hrt : (verifyData.drop (8 * i)).take 8 = ((verifyData.take 3504).drop (8 * i)).take 8 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        rw [hrt, verifyData_fold_take, dataSections_fold]
      rw [hfold]
      have ha : (BitVec.ofNat 64 (RO_FOLD_ODD + 8 * i)).toNat = 0xfcd1c0 + 8 * i := by
        rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
      rw [o2 _ (by omega)]
      by_cases hA : i < 348
      · rw [show RO_FOLD_ODD + 8 * i = 0xfcd1c0 + 8 * i from rfl, hu1_d1 i hA, hu0_mem,
          show (0xffc490 + 8 * i : Nat) = VF_BOOT_DATA_BASE + 8 * i from rfl, hdata0 i (by rw [vfBootData_length]; omega),
          bd_A i hA]
      · by_cases hB : i < 364
        · obtain ⟨k, rfl⟩ : ∃ k, i = 348 + k := ⟨i - 348, by omega⟩
          have hk : k < 16 := by omega
          rw [show RO_FOLD_ODD + 8 * (348 + k) = 0xfcdca0 + 8 * k by unfold RO_FOLD_ODD; omega, hu1_d2 k hk, hu0_mem,
            show (0xfffcb8 + 8 * k : Nat) = VF_BOOT_DATA_BASE + 8 * (1797 + k) by unfold VF_BOOT_DATA_BASE; omega,
            hdata0 (1797 + k) (by rw [vfBootData_length]; omega), bd_B k hk,
            show 2784 + 8 * k = 8 * (348 + k) by omega]
        · obtain ⟨k, rfl⟩ : ∃ k, i = 364 + k := ⟨i - 364, by omega⟩
          have hk : k < 74 := by omega
          rw [show RO_FOLD_ODD + 8 * (364 + k) = 0xfcdd20 + 8 * k by unfold RO_FOLD_ODD; omega, hu1_d3 k hk, hu0_mem,
            show (0xfffdb0 + 8 * k : Nat) = VF_BOOT_DATA_BASE + 8 * (1828 + k) by unfold VF_BOOT_DATA_BASE; omega,
            hdata0 (1828 + k) (by rw [vfBootData_length]; omega), bd_C k hk,
            show 2912 + 8 * k = 8 * (364 + k) by omega]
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
            · obtain ⟨j, rfl⟩ : ∃ j, i = 24502 + j := ⟨i - 24502, by omega⟩
              have hj : j < 1554 := by omega
              have hslice : (verifyData.drop (8 * (24502 + j))).take 8 = (vfTail.drop (8 * j)).take 8 := by
                rw [show 8 * (24502 + j) = 196016 + 8 * j by omega, ← List.drop_drop, verifyData_tail_drop]
                unfold vfTail; rfl
              rw [hslice, show RO_FOLD_ODD + 8 * (24502 + j) = 0xffcf70 + 8 * j by unfold RO_FOLD_ODD; omega]
              have ha : (BitVec.ofNat 64 (0xffcf70 + 8 * j)).toNat = 0xffcf70 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
              rw [o2 _ (by omega)]
              by_cases hD : 8 * j + 8 ≤ 11592
              · rw [o1 _ (by omega) (by omega) (by omega) (by omega), hu0_mem,
                  show (0xffcf70 + 8 * j : Nat) = VF_BOOT_DATA_BASE + 8 * (348 + j) by unfold VF_BOOT_DATA_BASE; omega,
                  hdata0 (348 + j) (by rw [vfBootData_length]; omega), bd_D j hD]
              · by_cases hG : 8 * j + 8 ≤ 11720
                · obtain ⟨q, rfl⟩ : ∃ q, j = 1449 + q := ⟨j - 1449, by omega⟩
                  have hq : q < 16 := by omega
                  rw [tail_zero (1449 + q) (.inl ⟨by omega, hG⟩),
                    show 0xffcf70 + 8 * (1449 + q) = 0xfffcb8 + 8 * q by omega, hu1_z2 q hq]
                  rfl
                · by_cases hE : 8 * j + 8 ≤ 11840
                  · rw [o1 _ (by omega) (by omega) (by omega) (by omega), hu0_mem,
                      show (0xffcf70 + 8 * j : Nat) = VF_BOOT_DATA_BASE + 8 * (348 + j) by unfold VF_BOOT_DATA_BASE; omega,
                      hdata0 (348 + j) (by rw [vfBootData_length]; omega), bd_E j (by omega) hE]
                  · obtain ⟨q, rfl⟩ : ∃ q, j = 1480 + q := ⟨j - 1480, by omega⟩
                    have hq : q < 74 := by omega
                    rw [tail_zero (1480 + q) (.inr ⟨by omega, by omega⟩),
                      show 0xffcf70 + 8 * (1480 + q) = 0xfffdb0 + 8 * q by omega, hu1_z3 q hq]
                    rfl
  refine ⟨t, 1 + 2639 + st_dp + 4, 1 + 2639 + cyc_dp + 4, by omega, by omega,
    ((hrun0.trans hrunCopy).trans hrunDp).trans hrunC, ht_pc, ht_x1, ht_x2, ?_, ?_, ?_, hro, ?_⟩
  · exact ⟨(hu_mem_lo _ (by decide)).trans hpk0.1, (hu_mem_lo _ (by decide)).trans hpk0.2⟩
  · intro i hi
    exact (hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_FOLD_ODD; omega)).trans (hmsg0 i hi)
  · rw [← hsig0]
    unfold readBuffer
    apply congrArg (BitVec.ofNat (8 * 2754))
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have ha_lt : (alignToDword (BitVec.ofNat 64 (80 + j))).toNat < RO_FOLD_ODD := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      unfold RO_FOLD_ODD; omega
    simp only [MachineState.getByte, hu_mem_lo _ ha_lt]; rfl
  · intro a ha hb
    rw [hu_mem_lo a hb]
    exact hzero0 a ha (by unfold VF_BOOT_DATA_BASE RO_FOLD_ODD at *; omega)

end ShrincsGolfCandidate.S2769.Machine.S54BootVf
