-- Modified 2026-12-16 (Yukon, link D): verify change from Sikloon-btc PR 981 (6e7b0312) stacked with Yukon links A1 and A2; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.

/-! # Verify Boot Synthesizer Proof (`S54BootVf`)

Proves `verify_start` and `verify_start_init` for the boot-synthesized `verifyImage`
(`60,544 B` = `11,152` code words + `15,936 B` `.data` at `0xffc1c0`; boot synthesis saved `192,136 B`, the shared scan `19,168 B`):
1. `entryCode` (`0x1000`) jumps to `VF_PC_boot` (`0xb2d0`) in `1` cycle (`ra = 0x1004`).
2. `vfCopyCode` (`12w`) copies `fold_odd ++ fold_even` (`3,504 B`) from `[0xffc1c0 .. 0xffcf70)`
   down to `[0xfcd1c0 .. 0xfcdf70)` and zeroes `[0xffc1c0 .. 0xffcf70)` in `2,634` cycles.
3. `vfDpCode` (`65w` = `BootDp.dpPreCode`) synthesizes all 4 palindromic DP tables (`192,512 B`)
   into `[0xfcdf70 .. 0xffcf70)` via `BootDp.dp_all_run` in `≤ 114,998` cycles.
4. `vfCleanupCode` (`19w`) restores `x1 = 0x1004`, `x2 = 0xfa0000`, zeroes all touched temporaries,
   and jumps to `VF_PC_unpack_sig` (`0x224c`) in `19` cycles (`≤ 117,652` cycles total).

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
private abbrev vfCopyStepCode : List (BitVec 32) := (vfCopyCode.drop 6).take 6

shrincs_block surviveEntry := symRun {} entryCode VF_PC_vf_start 1
shrincs_block vfCopyInitBlock := symRun {} vfCopyInitCode 0x1000#64 6
shrincs_block vfCleanupBlock := symRun {} vfCleanupCode 0xb404#64 19

private theorem vfCopyStep_eq_sg : vfCopyStepCode = sgCopyStepCode := by decide

private theorem vfDp_eq_dpPre : vfDpCode = dpPreCode := by decide

/-- `vf_copy_run`: executes `vfCopyCode` at `0xb2d0`, copying `[0xffc1c0..0xffcf70)` down to
`[0xfcd1c0..0xfcdf70)` and zeroing `[0xffc1c0..0xffcf70)`. -/
theorem vf_copy_run {s : MachineState} (hp : s.pc = VF_PC_boot) :
    ∃ t, Steps verifyImage s 2634 2634 t ∧ t.pc = 0xb300#64 ∧
      (∀ j < 438, t.getMem (W (0xfcd1c0 + 8 * j)) = s.getMem (W (0xffc1c0 + 8 * j))) ∧
      (∀ j < 438, t.getMem (W (0xffc1c0 + 8 * j)) = 0#64) ∧
      MemEqOutside [(0xfcd1c0, 0xfcdf70), (0xffc1c0, 0xffcf70)] s t := by
  have hcCopy : CodeAt verifyImage VF_PC_boot vfCopyCode := by
    have hsub := CodeAt.sub codeAt_boot 0 12 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 0).take 12 = vfCopyCode := by
      rw [vfBootCode, List.drop_zero, List.append_assoc, List.take_left' vfCopyCode_length]
    have heq0 : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = VF_PC_boot := rfl
    rwa [heq0, htake] at hsub
  have hcInit : CodeAt verifyImage VF_PC_boot vfCopyInitCode := by
    have hsub := CodeAt.sub hcCopy 0 6 (by rw [vfCopyCode_length]; decide)
    have htake : (vfCopyCode.drop 0).take 6 = vfCopyInitCode := rfl
    have heq0 : VF_PC_boot + BitVec.ofNat 64 (4 * 0) = VF_PC_boot := rfl
    rwa [heq0, htake] at hsub
  have hcStep : CodeAt verifyImage (VF_PC_boot + 4 * 6) sgCopyStepCode := by
    rw [← vfCopyStep_eq_sg]
    exact CodeAt.sub hcCopy 6 6 (by rw [vfCopyCode_length])
  let u := vfCopyInitBlock.res.st.toState s (vfCopyInitBlock.res.pc.eval s + (VF_PC_boot - 0x1000#64))
  have hrunI : Steps verifyImage s 6 6 u :=
    symRun_reloc vfCopyInitBlock (by decide) hcInit s hp (by simp [Result.obligs, vfCopyInitBlock.res, Oblig.all])
  have hupc : u.pc = VF_PC_boot + 4 * 6 := by
    simp only [u, SymState.toState_pc, vfCopyInitBlock.res, E.eval]
    exact bv_reloc_eq VF_PC_boot _ _ rfl
  have hu5 : u.getReg .x5 = W (0xffc1c0 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = W (0xffc1c0 + 8 * 438) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  have hu7 : u.getReg .x7 = W (0xfcd1c0 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, vfCopyInitBlock.res, RegFile.get, E.eval]
  obtain ⟨t, hrunL, htpc, htdst, htsrc, htout⟩ :=
    copy_zero_loop_run hcStep 0xffc1c0 0xfcd1c0 438
      (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
      438 0 u (by decide) rfl hupc hu5 hu6 hu7
  have htpc' : t.pc = 0xb300#64 := by rw [htpc]; decide
  refine ⟨t, Steps.of_eq (hrunI.trans hrunL) (by decide) (by decide), htpc',
    fun j hj => by rw [htdst j (Nat.zero_le _) hj, SymState.memEq_of_nil rfl s _],
    fun j hj => htsrc j (Nat.zero_le _) hj,
    fun a ha => (htout a (by simpa using ha)).trans (SymState.memEq_of_nil rfl s _ a)⟩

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

private theorem vfBootData_eq_sections :
    vfBootData = (dataSections.take 2).flatMap Prod.snd ++ (dataSections.drop 6).flatMap Prod.snd := by
  unfold vfBootData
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

private theorem vfBootData_fold_take :
    vfBootData.take 3504 = (dataSections.take 2).flatMap Prod.snd := by
  rw [vfBootData_eq_sections, ← vf_fold_concat_len, List.take_left]

private theorem vfBootData_tail_drop :
    vfBootData.drop 3504 = (dataSections.drop 6).flatMap Prod.snd := by
  rw [vfBootData_eq_sections, ← vf_fold_concat_len, List.drop_left]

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
    ∃ t k cyc, k ≤ 117695 ∧ cyc ≤ 117695 ∧ Steps verifyImage s k cyc t ∧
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
  obtain ⟨u1, hrunCopy, hu1_pc, hu1_dst, hu1_src, hu1_out⟩ := vf_copy_run hu0_pc
  have hcDp : CodeAt verifyImage 0xb300#64 dpPreCode := by
    rw [← vfDp_eq_dpPre]
    have hsub := CodeAt.sub codeAt_boot 12 65 (by rw [vfBootCode_length]; decide)
    have htake : (vfBootCode.drop 12).take 65 = vfDpCode := by
      rw [vfBootCode, List.append_assoc, ← vfCopyCode_length, List.drop_left, List.take_left' vfDpCode_length]
    have heq : VF_PC_boot + BitVec.ofNat 64 (4 * 12) = 0xb300#64 := rfl
    rwa [heq, htake] at hsub
  have hcSlice : CodeSlice verifyImage VF_PC_boot := by
    have hcs := CodeSlice.of_dpPre hcDp (by decide)
    rwa [show (0xb300#64 : Word) - 48#64 = VF_PC_boot from rfl] at hcs
  have hzero_dp : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → u1.getMem (W (0xfcdf70 + 8 * j)) = 0#64 := by
    intro j hj
    by_cases hhi : 0xffc1c0 ≤ 0xfcdf70 + 8 * j
    · let q := (0xfcdf70 + 8 * j - 0xffc1c0) / 8
      have hq : q < 438 := by omega
      rw [show 0xfcdf70 + 8 * j = 0xffc1c0 + 8 * q by omega]
      exact hu1_src q hq
    · rw [hu1_out _ (fun rng hr => by
        rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega), hu0_mem]
      exact hzero0 _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; unfold VF_BOOT_DATA_BASE; omega)
  obtain ⟨u2, st_dp, cyc_dp, hst_dp, hcyc_dp, hrunDp, hu2_pc, hu2_dp0, hu2_dp1, hu2_dp2, hu2_dp3, hu2_out⟩ :=
    dp_all_run hcSlice (by decide) (by decide) hu1_pc hzero_dp
  have hcClean : CodeAt verifyImage 0xb404#64 vfCleanupCode := by
    have hsub := CodeAt.sub codeAt_boot 77 19 (by rw [vfBootCode_length])
    have heqpc : VF_PC_boot + BitVec.ofNat 64 (4 * 77) = 0xb404#64 := rfl
    have htake : (vfBootCode.drop 77).take 19 = vfCleanupCode := by
      have h77 : (vfCopyCode ++ vfDpCode).length = 77 := by
        rw [List.length_append, vfCopyCode_length, vfDpCode_length]
      rw [vfBootCode, ← h77, List.drop_left, ← vfCleanupCode_length, List.take_length]
    rwa [heqpc, htake] at hsub
  let t := vfCleanupBlock.res.toState u2
  have hrunC : Steps verifyImage u2 19 19 t :=
    symRun_sound vfCleanupBlock hcClean u2 (by rw [hu2_pc]; rfl)
      (by simp [Result.obligs, vfCleanupBlock.res, Oblig.all])
  have ht_pc : t.pc = Survive.VF_PC_unpack_sig := rfl
  have ht_x1 : t.getReg .x1 = 0x1004#64 := rfl
  have ht_x2 : t.getReg .x2 = BitVec.ofNat 64 STACK_TOP := rfl
  have ht_mem : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu_mem_lo : ∀ a : Word, a.toNat < RO_FOLD_ODD → t.getMem a = s.getMem a := fun a ha => by
    rw [ht_mem,
      hu2_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; unfold RO_FOLD_ODD at ha; omega),
      hu1_out a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; unfold RO_FOLD_ODD at ha; rcases hr with rfl | rfl <;> omega),
      hu0_mem]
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
      rw [← hslice_boot, ht_mem,
        hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]; unfold RO_FOLD_ODD; omega),
        show RO_FOLD_ODD + 8 * i = 0xfcd1c0 + 8 * i from rfl,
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
            · let j := i - 24502
              have hj : j < 1554 := by omega
              have hslice : (verifyData.drop (8 * i)).take 8 = (vfBootData.drop (8 * (438 + j))).take 8 := by
                rw [show 8 * i = 196016 + 8 * j by omega, ← List.drop_drop, verifyData_tail_drop,
                  show 8 * (438 + j) = 3504 + 8 * j by omega, ← List.drop_drop, vfBootData_tail_drop]
              rw [hslice, ht_mem,
                hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]; unfold RO_FOLD_ODD; omega),
                hu1_out _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]; unfold RO_FOLD_ODD at *; rcases hr with rfl | rfl <;> omega),
                hu0_mem, show RO_FOLD_ODD + 8 * i = VF_BOOT_DATA_BASE + 8 * (438 + j) by unfold RO_FOLD_ODD VF_BOOT_DATA_BASE; omega]
              exact hdata0 (438 + j) (by rw [vfBootData_length]; omega)
  refine ⟨t, 1 + 2634 + st_dp + 19, 1 + 2634 + cyc_dp + 19, by omega, by omega,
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
